module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30658 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30658_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30658Pattern row30658Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box30658_4_start : Option (Grid 12) := box30658_4_startRows.map Grid.ofRows
private theorem box30658_4_start_eq : (some (angleStart row30658Pattern row30658Cuts (207482242207841, 208221114021707))) = box30658_4_start := by decide +kernel

private def box30658_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_4_start.bind (run row30658Orientation.signs 32 0xa08690a260a2a0726072a0618061a287826560a27082a061a051a2875287826560525061528791b681a576856385a1856185a475a175817553b876a875a853a882b7b2a692a682a6b986a986b38686b581b586a5a96575b2))).map Grid.toRows)
private def box30658_4_gram0_run0 : Option (Grid 12) := box30658_4_gram0_run0Rows.map Grid.ofRows
private theorem box30658_4_gram0_run0_eq : (box30658_4_start.bind (run row30658Orientation.signs 32 0xa08690a260a2a0726072a0618061a287826560a27082a061a051a2875287826560525061528791b681a576856385a1856185a475a175817553b876a875a853a882b7b2a692a682a6b986a986b38686b581b586a5a96575b2)) = box30658_4_gram0_run0 := by decide +kernel

private def box30658_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_4_gram0_run0.bind (run row30658Orientation.signs 12 0xa08690a260a2a0726072a0618061a287826560a27082a061))).map Grid.toRows)
private def box30658_4_gram0_run32 : Option (Grid 12) := box30658_4_gram0_run32Rows.map Grid.ofRows
private theorem box30658_4_gram0_run32_eq : (box30658_4_gram0_run0.bind (run row30658Orientation.signs 12 0xa08690a260a2a0726072a0618061a287826560a27082a061)) = box30658_4_gram0_run32 := by decide +kernel

private theorem box30658_4_gram0_run : box30658_4_start.bind (run row30658Orientation.signs 44 0xa08690a260a2a0726072a0618061a287826560a27082a061a051a2875287826560525061528791b681a576856385a1856185a475a175817553b876a875a853a882b7b2a692a682a6b986a986b38686b581b586a5a96575b2) = box30658_4_gram0_run32 :=
  run_from_eq row30658Orientation.signs 32 12 0xa08690a260a2a0726072a0618061a287826560a27082a061a051a2875287826560525061528791b681a576856385a1856185a475a175817553b876a875a853a882b7b2a692a682a6b986a986b38686b581b586a5a96575b2 box30658_4_gram0_run0_eq (box30658_4_gram0_run32_eq)

private def box30658_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_4_gram0_run32 0 0 0 4 (99381291834793) false).map Grid.toRows)
private def box30658_4_gram0_left : Option (Grid 12) := box30658_4_gram0_leftRows.map Grid.ofRows
private theorem box30658_4_gram0_left_eq : splitChild? row30658Orientation.signs box30658_4_gram0_run32 0 0 0 4 (99381291834793) false = box30658_4_gram0_left := by decide +kernel

private def box30658_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_4_gram0_run32 0 0 0 4 (99381291834793) true).map Grid.toRows)
private def box30658_4_gram0_right : Option (Grid 12) := box30658_4_gram0_rightRows.map Grid.ofRows
private theorem box30658_4_gram0_right_eq : splitChild? row30658Orientation.signs box30658_4_gram0_run32 0 0 0 4 (99381291834793) true = box30658_4_gram0_right := by decide +kernel

private def box30658_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_4_gram0_left.bind (run row30658Orientation.signs 32 0x32b7318673855386b3a263a2806132a032b7a06160a2a06160a2a06121a660a2a061a287b2a67385826560a2a06152a660a2a061a287826560a2a06152a65386))).map Grid.toRows)
private def box30658_4_gram1_run0 : Option (Grid 12) := box30658_4_gram1_run0Rows.map Grid.ofRows
private theorem box30658_4_gram1_run0_eq : (box30658_4_gram0_left.bind (run row30658Orientation.signs 32 0x32b7318673855386b3a263a2806132a032b7a06160a2a06160a2a06121a660a2a061a287b2a67385826560a2a06152a660a2a061a287826560a2a06152a65386)) = box30658_4_gram1_run0 := by decide +kernel

private theorem box30658_4_gram1_run : box30658_4_gram0_left.bind (run row30658Orientation.signs 32 0x32b7318673855386b3a263a2806132a032b7a06160a2a06160a2a06121a660a2a061a287b2a67385826560a2a06152a660a2a061a287826560a2a06152a65386) = box30658_4_gram1_run0 :=
  box30658_4_gram1_run0_eq

private def box30658_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_4_gram1_run0 0 0 1 3 (139909183514293) false).map Grid.toRows)
private def box30658_4_gram1_left : Option (Grid 12) := box30658_4_gram1_leftRows.map Grid.ofRows
private theorem box30658_4_gram1_left_eq : splitChild? row30658Orientation.signs box30658_4_gram1_run0 0 0 1 3 (139909183514293) false = box30658_4_gram1_left := by decide +kernel

private def box30658_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_4_gram1_run0 0 0 1 3 (139909183514293) true).map Grid.toRows)
private def box30658_4_gram1_right : Option (Grid 12) := box30658_4_gram1_rightRows.map Grid.ofRows
private theorem box30658_4_gram1_right_eq : splitChild? row30658Orientation.signs box30658_4_gram1_run0 0 0 1 3 (139909183514293) true = box30658_4_gram1_right := by decide +kernel

private def box30658_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_4_gram1_left.bind (run row30658Orientation.signs 31 0x91849853815353815371813095869186618581753175719498539753715391b69586538673856185b1758163985363818130538631866185638180618130))).map Grid.toRows)
private def box30658_4_gram2_run0 : Option (Grid 12) := box30658_4_gram2_run0Rows.map Grid.ofRows
private theorem box30658_4_gram2_run0_eq : (box30658_4_gram1_left.bind (run row30658Orientation.signs 31 0x91849853815353815371813095869186618581753175719498539753715391b69586538673856185b1758163985363818130538631866185638180618130)) = box30658_4_gram2_run0 := by decide +kernel

private theorem box30658_4_gram2_run : box30658_4_gram1_left.bind (run row30658Orientation.signs 31 0x91849853815353815371813095869186618581753175719498539753715391b69586538673856185b1758163985363818130538631866185638180618130) = box30658_4_gram2_run0 :=
  box30658_4_gram2_run0_eq

def box30658_4_gram2 : Tree 12 := .close 31 0x91849853815353815371813095869186618581753175719498539753715391b69586538673856185b1758163985363818130538631866185638180618130
private theorem box30658_4_gram2_checked : box30658_4_gram2.checkToFrom row30658Orientation.signs (fun _ => false) box30658_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30658_4_gram2_run (by decide +kernel)

private def box30658_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_4_gram1_right.bind (run row30658Orientation.signs 32 0x9174975371622130312032b721a69586538691867385a18561858175719498539753b372637271622130321032b791b621a6b38673865386a1856185b17581756372716221303210))).map Grid.toRows)
private def box30658_4_gram3_run0 : Option (Grid 12) := box30658_4_gram3_run0Rows.map Grid.ofRows
private theorem box30658_4_gram3_run0_eq : (box30658_4_gram1_right.bind (run row30658Orientation.signs 32 0x9174975371622130312032b721a69586538691867385a18561858175719498539753b372637271622130321032b791b621a6b38673865386a1856185b17581756372716221303210)) = box30658_4_gram3_run0 := by decide +kernel

private def box30658_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_4_gram3_run0.bind (run row30658Orientation.signs 4 0x9174975371622130))).map Grid.toRows)
private def box30658_4_gram3_run32 : Option (Grid 12) := box30658_4_gram3_run32Rows.map Grid.ofRows
private theorem box30658_4_gram3_run32_eq : (box30658_4_gram3_run0.bind (run row30658Orientation.signs 4 0x9174975371622130)) = box30658_4_gram3_run32 := by decide +kernel

private theorem box30658_4_gram3_run : box30658_4_gram1_right.bind (run row30658Orientation.signs 36 0x9174975371622130312032b721a69586538691867385a18561858175719498539753b372637271622130321032b791b621a6b38673865386a1856185b17581756372716221303210) = box30658_4_gram3_run32 :=
  run_from_eq row30658Orientation.signs 32 4 0x9174975371622130312032b721a69586538691867385a18561858175719498539753b372637271622130321032b791b621a6b38673865386a1856185b17581756372716221303210 box30658_4_gram3_run0_eq (box30658_4_gram3_run32_eq)

def box30658_4_gram3 : Tree 12 := .close 36 0x9174975371622130312032b721a69586538691867385a18561858175719498539753b372637271622130321032b791b621a6b38673865386a1856185b17581756372716221303210
private theorem box30658_4_gram3_checked : box30658_4_gram3.checkToFrom row30658Orientation.signs (fun _ => false) box30658_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30658_4_gram3_run (by decide +kernel)

def box30658_4_gram1 : Tree 12 := .split 32 0x32b7318673855386b3a263a2806132a032b7a06160a2a06160a2a06121a660a2a061a287b2a67385826560a2a06152a660a2a061a287826560a2a06152a65386 1 3 (139909183514293) box30658_4_gram2 box30658_4_gram3
private theorem box30658_4_gram1_checked : box30658_4_gram1.checkToFrom row30658Orientation.signs (fun _ => false) box30658_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30658_4_gram1_run box30658_4_gram1_left_eq box30658_4_gram1_right_eq box30658_4_gram2_checked box30658_4_gram3_checked

private def box30658_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_4_gram0_right.bind (run row30658Orientation.signs 17 0x60a2a061a28750a631867385826590a360a2a06152a65386a09360a2a06180619041))).map Grid.toRows)
private def box30658_4_gram4_run0 : Option (Grid 12) := box30658_4_gram4_run0Rows.map Grid.ofRows
private theorem box30658_4_gram4_run0_eq : (box30658_4_gram0_right.bind (run row30658Orientation.signs 17 0x60a2a061a28750a631867385826590a360a2a06152a65386a09360a2a06180619041)) = box30658_4_gram4_run0 := by decide +kernel

private theorem box30658_4_gram4_run : box30658_4_gram0_right.bind (run row30658Orientation.signs 17 0x60a2a061a28750a631867385826590a360a2a06152a65386a09360a2a06180619041) = box30658_4_gram4_run0 :=
  box30658_4_gram4_run0_eq

private def box30658_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_4_gram4_run0 0 0 1 3 (137021017429243) false).map Grid.toRows)
private def box30658_4_gram4_left : Option (Grid 12) := box30658_4_gram4_leftRows.map Grid.ofRows
private theorem box30658_4_gram4_left_eq : splitChild? row30658Orientation.signs box30658_4_gram4_run0 0 0 1 3 (137021017429243) false = box30658_4_gram4_left := by decide +kernel

private def box30658_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_4_gram4_run0 0 0 1 3 (137021017429243) true).map Grid.toRows)
private def box30658_4_gram4_right : Option (Grid 12) := box30658_4_gram4_rightRows.map Grid.ofRows
private theorem box30658_4_gram4_right_eq : splitChild? row30658Orientation.signs box30658_4_gram4_run0 0 0 1 3 (137021017429243) true = box30658_4_gram4_right := by decide +kernel

private def box30658_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_4_gram4_left.bind (run row30658Orientation.signs 22 0x90414031913043a7319490a34093a0619041431091b63186a1856185b1758163715360a26381a06181305310))).map Grid.toRows)
private def box30658_4_gram5_run0 : Option (Grid 12) := box30658_4_gram5_run0Rows.map Grid.ofRows
private theorem box30658_4_gram5_run0_eq : (box30658_4_gram4_left.bind (run row30658Orientation.signs 22 0x90414031913043a7319490a34093a0619041431091b63186a1856185b1758163715360a26381a06181305310)) = box30658_4_gram5_run0 := by decide +kernel

private theorem box30658_4_gram5_run : box30658_4_gram4_left.bind (run row30658Orientation.signs 22 0x90414031913043a7319490a34093a0619041431091b63186a1856185b1758163715360a26381a06181305310) = box30658_4_gram5_run0 :=
  box30658_4_gram5_run0_eq

def box30658_4_gram5 : Tree 12 := .close 22 0x90414031913043a7319490a34093a0619041431091b63186a1856185b1758163715360a26381a06181305310
private theorem box30658_4_gram5_checked : box30658_4_gram5.checkToFrom row30658Orientation.signs (fun _ => false) box30658_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box30658_4_gram5_run (by decide +kernel)

private def box30658_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_4_gram4_right.bind (run row30658Orientation.signs 2 0x90419130))).map Grid.toRows)
private def box30658_4_gram6_run0 : Option (Grid 12) := box30658_4_gram6_run0Rows.map Grid.ofRows
private theorem box30658_4_gram6_run0_eq : (box30658_4_gram4_right.bind (run row30658Orientation.signs 2 0x90419130)) = box30658_4_gram6_run0 := by decide +kernel

private theorem box30658_4_gram6_run : box30658_4_gram4_right.bind (run row30658Orientation.signs 2 0x90419130) = box30658_4_gram6_run0 :=
  box30658_4_gram6_run0_eq

def box30658_4_gram6 : Tree 12 := .close 2 0x90419130
private theorem box30658_4_gram6_checked : box30658_4_gram6.checkToFrom row30658Orientation.signs (fun _ => false) box30658_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box30658_4_gram6_run (by decide +kernel)

def box30658_4_gram4 : Tree 12 := .split 17 0x60a2a061a28750a631867385826590a360a2a06152a65386a09360a2a06180619041 1 3 (137021017429243) box30658_4_gram5 box30658_4_gram6
private theorem box30658_4_gram4_checked : box30658_4_gram4.checkToFrom row30658Orientation.signs (fun _ => false) box30658_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30658_4_gram4_run box30658_4_gram4_left_eq box30658_4_gram4_right_eq box30658_4_gram5_checked box30658_4_gram6_checked

def box30658_4_gram0 : Tree 12 := .split 44 0xa08690a260a2a0726072a0618061a287826560a27082a061a051a2875287826560525061528791b681a576856385a1856185a475a175817553b876a875a853a882b7b2a692a682a6b986a986b38686b581b586a5a96575b2 0 4 (99381291834793) box30658_4_gram1 box30658_4_gram4
private theorem box30658_4_gram0_checked : box30658_4_gram0.checkToFrom row30658Orientation.signs (fun _ => false) box30658_4_start = true :=
  Tree.checkToFrom_split_eq box30658_4_gram0_run box30658_4_gram0_left_eq box30658_4_gram0_right_eq box30658_4_gram1_checked box30658_4_gram4_checked

def box30658_4 : CoherenceTree 12 := .box box30658_4_gram0

theorem box30658_4_checked : box30658_4.withAngles row30658Pattern row30658Orientation.signs row30658Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30658Pattern) (s := row30658Orientation.signs) (cuts := row30658Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box30658_4_gram0)
    box30658_4_start_eq box30658_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
