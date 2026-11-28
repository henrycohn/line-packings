module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box8410_8_start : Option (Grid 12) := box8410_8_startRows.map Grid.ofRows
private theorem box8410_8_start_eq : (some (angleStart row8410Pattern row8410Cuts (206743370393976, 207112806300908))) = box8410_8_start := by decide +kernel

private def box8410_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_8_start.bind (run row8410Orientation.signs 32 0x32102130321021303210b5a8b685b285b475a8652130321065a8b5a682a6b685a285a865a26565a8b5a682a6b685a285a8654371403121303210a4b965a8a475a865b19495747143658243712130))).map Grid.toRows)
private def box8410_8_gram0_run0 : Option (Grid 12) := box8410_8_gram0_run0Rows.map Grid.ofRows
private theorem box8410_8_gram0_run0_eq : (box8410_8_start.bind (run row8410Orientation.signs 32 0x32102130321021303210b5a8b685b285b475a8652130321065a8b5a682a6b685a285a865a26565a8b5a682a6b685a285a8654371403121303210a4b965a8a475a865b19495747143658243712130)) = box8410_8_gram0_run0 := by decide +kernel

private def box8410_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_8_gram0_run0.bind (run row8410Orientation.signs 7 0x32102130321021303210b5a8b685))).map Grid.toRows)
private def box8410_8_gram0_run32 : Option (Grid 12) := box8410_8_gram0_run32Rows.map Grid.ofRows
private theorem box8410_8_gram0_run32_eq : (box8410_8_gram0_run0.bind (run row8410Orientation.signs 7 0x32102130321021303210b5a8b685)) = box8410_8_gram0_run32 := by decide +kernel

private theorem box8410_8_gram0_run : box8410_8_start.bind (run row8410Orientation.signs 39 0x32102130321021303210b5a8b685b285b475a8652130321065a8b5a682a6b685a285a865a26565a8b5a682a6b685a285a8654371403121303210a4b965a8a475a865b19495747143658243712130) = box8410_8_gram0_run32 :=
  run_from_eq row8410Orientation.signs 32 7 0x32102130321021303210b5a8b685b285b475a8652130321065a8b5a682a6b685a285a865a26565a8b5a682a6b685a285a8654371403121303210a4b965a8a475a865b19495747143658243712130 box8410_8_gram0_run0_eq (box8410_8_gram0_run32_eq)

private def box8410_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_8_gram0_run32 0 0 1 11 (72613154653861) false).map Grid.toRows)
private def box8410_8_gram0_left : Option (Grid 12) := box8410_8_gram0_leftRows.map Grid.ofRows
private theorem box8410_8_gram0_left_eq : splitChild? row8410Orientation.signs box8410_8_gram0_run32 0 0 1 11 (72613154653861) false = box8410_8_gram0_left := by decide +kernel

private def box8410_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_8_gram0_run32 0 0 1 11 (72613154653861) true).map Grid.toRows)
private def box8410_8_gram0_right : Option (Grid 12) := box8410_8_gram0_rightRows.map Grid.ofRows
private theorem box8410_8_gram0_right_eq : splitChild? row8410Orientation.signs box8410_8_gram0_run32 0 0 1 11 (72613154653861) true = box8410_8_gram0_right := by decide +kernel

private def box8410_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_8_gram0_left.bind (run row8410Orientation.signs 8 0x7143a052437150747031b174715451b9))).map Grid.toRows)
private def box8410_8_gram1_run0 : Option (Grid 12) := box8410_8_gram1_run0Rows.map Grid.ofRows
private theorem box8410_8_gram1_run0_eq : (box8410_8_gram0_left.bind (run row8410Orientation.signs 8 0x7143a052437150747031b174715451b9)) = box8410_8_gram1_run0 := by decide +kernel

private theorem box8410_8_gram1_run : box8410_8_gram0_left.bind (run row8410Orientation.signs 8 0x7143a052437150747031b174715451b9) = box8410_8_gram1_run0 :=
  box8410_8_gram1_run0_eq

private def box8410_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_8_gram1_run0 0 0 1 11 (9914156047771) false).map Grid.toRows)
private def box8410_8_gram1_left : Option (Grid 12) := box8410_8_gram1_leftRows.map Grid.ofRows
private theorem box8410_8_gram1_left_eq : splitChild? row8410Orientation.signs box8410_8_gram1_run0 0 0 1 11 (9914156047771) false = box8410_8_gram1_left := by decide +kernel

private def box8410_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_8_gram1_run0 0 0 1 11 (9914156047771) true).map Grid.toRows)
private def box8410_8_gram1_right : Option (Grid 12) := box8410_8_gram1_rightRows.map Grid.ofRows
private theorem box8410_8_gram1_right_eq : splitChild? row8410Orientation.signs box8410_8_gram1_run0 0 0 1 11 (9914156047771) true = box8410_8_gram1_right := by decide +kernel

private def box8410_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_8_gram1_left.bind (run row8410Orientation.signs 7 0xa154a4b9a1b9a4b7a1b771b4b491))).map Grid.toRows)
private def box8410_8_gram2_run0 : Option (Grid 12) := box8410_8_gram2_run0Rows.map Grid.ofRows
private theorem box8410_8_gram2_run0_eq : (box8410_8_gram1_left.bind (run row8410Orientation.signs 7 0xa154a4b9a1b9a4b7a1b771b4b491)) = box8410_8_gram2_run0 := by decide +kernel

private theorem box8410_8_gram2_run : box8410_8_gram1_left.bind (run row8410Orientation.signs 7 0xa154a4b9a1b9a4b7a1b771b4b491) = box8410_8_gram2_run0 :=
  box8410_8_gram2_run0_eq

def box8410_8_gram2 : Tree 12 := .close 7 0xa154a4b9a1b9a4b7a1b771b4b491
private theorem box8410_8_gram2_checked : box8410_8_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box8410_8_gram2_run (by decide +kernel)

private def box8410_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_8_gram1_right.bind (run row8410Orientation.signs 32 0xa052a241a03121a0214042a54075a154a243a432a0317031517051404320421032104075a15471547143a043a491703151402140432040755074a1547154a0737031403151b771547143a491437151b7a1547154a1b9a1b751b7))).map Grid.toRows)
private def box8410_8_gram3_run0 : Option (Grid 12) := box8410_8_gram3_run0Rows.map Grid.ofRows
private theorem box8410_8_gram3_run0_eq : (box8410_8_gram1_right.bind (run row8410Orientation.signs 32 0xa052a241a03121a0214042a54075a154a243a432a0317031517051404320421032104075a15471547143a043a491703151402140432040755074a1547154a0737031403151b771547143a491437151b7a1547154a1b9a1b751b7)) = box8410_8_gram3_run0 := by decide +kernel

private def box8410_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_8_gram3_run0.bind (run row8410Orientation.signs 13 0xa052a241a03121a0214042a54075a154a243a432a03170315170))).map Grid.toRows)
private def box8410_8_gram3_run32 : Option (Grid 12) := box8410_8_gram3_run32Rows.map Grid.ofRows
private theorem box8410_8_gram3_run32_eq : (box8410_8_gram3_run0.bind (run row8410Orientation.signs 13 0xa052a241a03121a0214042a54075a154a243a432a03170315170)) = box8410_8_gram3_run32 := by decide +kernel

private theorem box8410_8_gram3_run : box8410_8_gram1_right.bind (run row8410Orientation.signs 45 0xa052a241a03121a0214042a54075a154a243a432a0317031517051404320421032104075a15471547143a043a491703151402140432040755074a1547154a0737031403151b771547143a491437151b7a1547154a1b9a1b751b7) = box8410_8_gram3_run32 :=
  run_from_eq row8410Orientation.signs 32 13 0xa052a241a03121a0214042a54075a154a243a432a0317031517051404320421032104075a15471547143a043a491703151402140432040755074a1547154a0737031403151b771547143a491437151b7a1547154a1b9a1b751b7 box8410_8_gram3_run0_eq (box8410_8_gram3_run32_eq)

def box8410_8_gram3 : Tree 12 := .close 45 0xa052a241a03121a0214042a54075a154a243a432a0317031517051404320421032104075a15471547143a043a491703151402140432040755074a1547154a0737031403151b771547143a491437151b7a1547154a1b9a1b751b7
private theorem box8410_8_gram3_checked : box8410_8_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box8410_8_gram3_run (by decide +kernel)

def box8410_8_gram1 : Tree 12 := .split 8 0x7143a052437150747031b174715451b9 1 11 (9914156047771) box8410_8_gram2 box8410_8_gram3
private theorem box8410_8_gram1_checked : box8410_8_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box8410_8_gram1_run box8410_8_gram1_left_eq box8410_8_gram1_right_eq box8410_8_gram2_checked box8410_8_gram3_checked

private theorem box8410_8_gram4_run : box8410_8_gram0_right.bind (run row8410Orientation.signs 0 0x0) = box8410_8_gram0_right :=
  run_from_zero row8410Orientation.signs 0 box8410_8_gram0_right

private def box8410_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_8_gram0_right 0 0 1 11 (139862980477384) false).map Grid.toRows)
private def box8410_8_gram4_left : Option (Grid 12) := box8410_8_gram4_leftRows.map Grid.ofRows
private theorem box8410_8_gram4_left_eq : splitChild? row8410Orientation.signs box8410_8_gram0_right 0 0 1 11 (139862980477384) false = box8410_8_gram4_left := by decide +kernel

private def box8410_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_8_gram0_right 0 0 1 11 (139862980477384) true).map Grid.toRows)
private def box8410_8_gram4_right : Option (Grid 12) := box8410_8_gram4_rightRows.map Grid.ofRows
private theorem box8410_8_gram4_right_eq : splitChild? row8410Orientation.signs box8410_8_gram0_right 0 0 1 11 (139862980477384) true = box8410_8_gram4_right := by decide +kernel

private def box8410_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_8_gram4_left.bind (run row8410Orientation.signs 23 0x742072ba74a9b2a642a54075a243a4327031723043204210321040757154703151402140407550747143703171b9))).map Grid.toRows)
private def box8410_8_gram5_run0 : Option (Grid 12) := box8410_8_gram5_run0Rows.map Grid.ofRows
private theorem box8410_8_gram5_run0_eq : (box8410_8_gram4_left.bind (run row8410Orientation.signs 23 0x742072ba74a9b2a642a54075a243a4327031723043204210321040757154703151402140407550747143703171b9)) = box8410_8_gram5_run0 := by decide +kernel

private theorem box8410_8_gram5_run : box8410_8_gram4_left.bind (run row8410Orientation.signs 23 0x742072ba74a9b2a642a54075a243a4327031723043204210321040757154703151402140407550747143703171b9) = box8410_8_gram5_run0 :=
  box8410_8_gram5_run0_eq

def box8410_8_gram5 : Tree 12 := .close 23 0x742072ba74a9b2a642a54075a243a4327031723043204210321040757154703151402140407550747143703171b9
private theorem box8410_8_gram5_checked : box8410_8_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box8410_8_gram5_run (by decide +kernel)

private def box8410_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_8_gram4_right.bind (run row8410Orientation.signs 2 0x93bab341))).map Grid.toRows)
private def box8410_8_gram6_run0 : Option (Grid 12) := box8410_8_gram6_run0Rows.map Grid.ofRows
private theorem box8410_8_gram6_run0_eq : (box8410_8_gram4_right.bind (run row8410Orientation.signs 2 0x93bab341)) = box8410_8_gram6_run0 := by decide +kernel

private theorem box8410_8_gram6_run : box8410_8_gram4_right.bind (run row8410Orientation.signs 2 0x93bab341) = box8410_8_gram6_run0 :=
  box8410_8_gram6_run0_eq

private def box8410_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_8_gram6_run0 0 0 4 11 (77177120164654) false).map Grid.toRows)
private def box8410_8_gram6_left : Option (Grid 12) := box8410_8_gram6_leftRows.map Grid.ofRows
private theorem box8410_8_gram6_left_eq : splitChild? row8410Orientation.signs box8410_8_gram6_run0 0 0 4 11 (77177120164654) false = box8410_8_gram6_left := by decide +kernel

private def box8410_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_8_gram6_run0 0 0 4 11 (77177120164654) true).map Grid.toRows)
private def box8410_8_gram6_right : Option (Grid 12) := box8410_8_gram6_rightRows.map Grid.ofRows
private theorem box8410_8_gram6_right_eq : splitChild? row8410Orientation.signs box8410_8_gram6_run0 0 0 4 11 (77177120164654) true = box8410_8_gram6_right := by decide +kernel

private def box8410_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_8_gram6_left.bind (run row8410Orientation.signs 11 0xb174b193714343b1b341b43174b943a9a4b793b7b341))).map Grid.toRows)
private def box8410_8_gram7_run0 : Option (Grid 12) := box8410_8_gram7_run0Rows.map Grid.ofRows
private theorem box8410_8_gram7_run0_eq : (box8410_8_gram6_left.bind (run row8410Orientation.signs 11 0xb174b193714343b1b341b43174b943a9a4b793b7b341)) = box8410_8_gram7_run0 := by decide +kernel

private theorem box8410_8_gram7_run : box8410_8_gram6_left.bind (run row8410Orientation.signs 11 0xb174b193714343b1b341b43174b943a9a4b793b7b341) = box8410_8_gram7_run0 :=
  box8410_8_gram7_run0_eq

def box8410_8_gram7 : Tree 12 := .close 11 0xb174b193714343b1b341b43174b943a9a4b793b7b341
private theorem box8410_8_gram7_checked : box8410_8_gram7.checkToFrom row8410Orientation.signs (fun _ => false) box8410_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box8410_8_gram7_run (by decide +kernel)

private def box8410_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_8_gram6_right.bind (run row8410Orientation.signs 14 0x42a3a24343a2a43232412130432042a5426532a443a2a4b964b942b9))).map Grid.toRows)
private def box8410_8_gram8_run0 : Option (Grid 12) := box8410_8_gram8_run0Rows.map Grid.ofRows
private theorem box8410_8_gram8_run0_eq : (box8410_8_gram6_right.bind (run row8410Orientation.signs 14 0x42a3a24343a2a43232412130432042a5426532a443a2a4b964b942b9)) = box8410_8_gram8_run0 := by decide +kernel

private theorem box8410_8_gram8_run : box8410_8_gram6_right.bind (run row8410Orientation.signs 14 0x42a3a24343a2a43232412130432042a5426532a443a2a4b964b942b9) = box8410_8_gram8_run0 :=
  box8410_8_gram8_run0_eq

def box8410_8_gram8 : Tree 12 := .close 14 0x42a3a24343a2a43232412130432042a5426532a443a2a4b964b942b9
private theorem box8410_8_gram8_checked : box8410_8_gram8.checkToFrom row8410Orientation.signs (fun _ => false) box8410_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box8410_8_gram8_run (by decide +kernel)

def box8410_8_gram6 : Tree 12 := .split 2 0x93bab341 4 11 (77177120164654) box8410_8_gram7 box8410_8_gram8
private theorem box8410_8_gram6_checked : box8410_8_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box8410_8_gram6_run box8410_8_gram6_left_eq box8410_8_gram6_right_eq box8410_8_gram7_checked box8410_8_gram8_checked

def box8410_8_gram4 : Tree 12 := .split 0 0x0 1 11 (139862980477384) box8410_8_gram5 box8410_8_gram6
private theorem box8410_8_gram4_checked : box8410_8_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_8_gram4_run box8410_8_gram4_left_eq box8410_8_gram4_right_eq box8410_8_gram5_checked box8410_8_gram6_checked

def box8410_8_gram0 : Tree 12 := .split 39 0x32102130321021303210b5a8b685b285b475a8652130321065a8b5a682a6b685a285a865a26565a8b5a682a6b685a285a8654371403121303210a4b965a8a475a865b19495747143658243712130 1 11 (72613154653861) box8410_8_gram1 box8410_8_gram4
private theorem box8410_8_gram0_checked : box8410_8_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_8_start = true :=
  Tree.checkToFrom_split_eq box8410_8_gram0_run box8410_8_gram0_left_eq box8410_8_gram0_right_eq box8410_8_gram1_checked box8410_8_gram4_checked

def box8410_8 : CoherenceTree 12 := .box box8410_8_gram0

theorem box8410_8_checked : box8410_8.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box8410_8_gram0)
    box8410_8_start_eq box8410_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
