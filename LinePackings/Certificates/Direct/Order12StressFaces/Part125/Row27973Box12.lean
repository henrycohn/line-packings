module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27973_12_start : Option (Grid 12) := box27973_12_startRows.map Grid.ofRows
private theorem box27973_12_start_eq : (some (angleStart row27973Pattern row27973Cuts (208590549928640, 208959985835573))) = box27973_12_start := by decide +kernel

private def box27973_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_start.bind (run row27973Orientation.signs 3 0x326452636042))).map Grid.toRows)
private def box27973_12_gram0_run0 : Option (Grid 12) := box27973_12_gram0_run0Rows.map Grid.ofRows
private theorem box27973_12_gram0_run0_eq : (box27973_12_start.bind (run row27973Orientation.signs 3 0x326452636042)) = box27973_12_gram0_run0 := by decide +kernel

private theorem box27973_12_gram0_run : box27973_12_start.bind (run row27973Orientation.signs 3 0x326452636042) = box27973_12_gram0_run0 :=
  box27973_12_gram0_run0_eq

private def box27973_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram0_run0 0 0 1 9 (115808682528918) false).map Grid.toRows)
private def box27973_12_gram0_left : Option (Grid 12) := box27973_12_gram0_leftRows.map Grid.ofRows
private theorem box27973_12_gram0_left_eq : splitChild? row27973Orientation.signs box27973_12_gram0_run0 0 0 1 9 (115808682528918) false = box27973_12_gram0_left := by decide +kernel

private def box27973_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram0_run0 0 0 1 9 (115808682528918) true).map Grid.toRows)
private def box27973_12_gram0_right : Option (Grid 12) := box27973_12_gram0_rightRows.map Grid.ofRows
private theorem box27973_12_gram0_right_eq : splitChild? row27973Orientation.signs box27973_12_gram0_run0 0 0 1 9 (115808682528918) true = box27973_12_gram0_right := by decide +kernel

private theorem box27973_12_gram1_run : box27973_12_gram0_left.bind (run row27973Orientation.signs 0 0x0) = box27973_12_gram0_left :=
  run_from_zero row27973Orientation.signs 0 box27973_12_gram0_left

private def box27973_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram0_left 0 0 5 9 (-100170316123944) false).map Grid.toRows)
private def box27973_12_gram1_left : Option (Grid 12) := box27973_12_gram1_leftRows.map Grid.ofRows
private theorem box27973_12_gram1_left_eq : splitChild? row27973Orientation.signs box27973_12_gram0_left 0 0 5 9 (-100170316123944) false = box27973_12_gram1_left := by decide +kernel

private def box27973_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram0_left 0 0 5 9 (-100170316123944) true).map Grid.toRows)
private def box27973_12_gram1_right : Option (Grid 12) := box27973_12_gram1_rightRows.map Grid.ofRows
private theorem box27973_12_gram1_right_eq : splitChild? row27973Orientation.signs box27973_12_gram0_left 0 0 5 9 (-100170316123944) true = box27973_12_gram1_right := by decide +kernel

private theorem box27973_12_gram2_run : box27973_12_gram1_left.bind (run row27973Orientation.signs 0 0x0) = box27973_12_gram1_left :=
  run_from_zero row27973Orientation.signs 0 box27973_12_gram1_left

private def box27973_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram1_left 0 0 1 9 (73746222335493) false).map Grid.toRows)
private def box27973_12_gram2_left : Option (Grid 12) := box27973_12_gram2_leftRows.map Grid.ofRows
private theorem box27973_12_gram2_left_eq : splitChild? row27973Orientation.signs box27973_12_gram1_left 0 0 1 9 (73746222335493) false = box27973_12_gram2_left := by decide +kernel

private def box27973_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram1_left 0 0 1 9 (73746222335493) true).map Grid.toRows)
private def box27973_12_gram2_right : Option (Grid 12) := box27973_12_gram2_rightRows.map Grid.ofRows
private theorem box27973_12_gram2_right_eq : splitChild? row27973Orientation.signs box27973_12_gram1_left 0 0 1 9 (73746222335493) true = box27973_12_gram2_right := by decide +kernel

private def box27973_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram2_left.bind (run row27973Orientation.signs 32 0x8250824052408230321085b95096825421548493908350624352604250914091945184519831213085b960b95296954192403240b695918390834391b0914091b081945195419831903180318193918398b18091))).map Grid.toRows)
private def box27973_12_gram3_run0 : Option (Grid 12) := box27973_12_gram3_run0Rows.map Grid.ofRows
private theorem box27973_12_gram3_run0_eq : (box27973_12_gram2_left.bind (run row27973Orientation.signs 32 0x8250824052408230321085b95096825421548493908350624352604250914091945184519831213085b960b95296954192403240b695918390834391b0914091b081945195419831903180318193918398b18091)) = box27973_12_gram3_run0 := by decide +kernel

private def box27973_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram3_run0.bind (run row27973Orientation.signs 10 0x8250824052408230321085b95096825421548493))).map Grid.toRows)
private def box27973_12_gram3_run32 : Option (Grid 12) := box27973_12_gram3_run32Rows.map Grid.ofRows
private theorem box27973_12_gram3_run32_eq : (box27973_12_gram3_run0.bind (run row27973Orientation.signs 10 0x8250824052408230321085b95096825421548493)) = box27973_12_gram3_run32 := by decide +kernel

private theorem box27973_12_gram3_run : box27973_12_gram2_left.bind (run row27973Orientation.signs 42 0x8250824052408230321085b95096825421548493908350624352604250914091945184519831213085b960b95296954192403240b695918390834391b0914091b081945195419831903180318193918398b18091) = box27973_12_gram3_run32 :=
  run_from_eq row27973Orientation.signs 32 10 0x8250824052408230321085b95096825421548493908350624352604250914091945184519831213085b960b95296954192403240b695918390834391b0914091b081945195419831903180318193918398b18091 box27973_12_gram3_run0_eq (box27973_12_gram3_run32_eq)

def box27973_12_gram3 : Tree 12 := .close 42 0x8250824052408230321085b95096825421548493908350624352604250914091945184519831213085b960b95296954192403240b695918390834391b0914091b081945195419831903180318193918398b18091
private theorem box27973_12_gram3_checked : box27973_12_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27973_12_gram3_run (by decide +kernel)

private def box27973_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram2_right.bind (run row27973Orientation.signs 9 0x321021303210215452969240409194519031))).map Grid.toRows)
private def box27973_12_gram4_run0 : Option (Grid 12) := box27973_12_gram4_run0Rows.map Grid.ofRows
private theorem box27973_12_gram4_run0_eq : (box27973_12_gram2_right.bind (run row27973Orientation.signs 9 0x321021303210215452969240409194519031)) = box27973_12_gram4_run0 := by decide +kernel

private theorem box27973_12_gram4_run : box27973_12_gram2_right.bind (run row27973Orientation.signs 9 0x321021303210215452969240409194519031) = box27973_12_gram4_run0 :=
  box27973_12_gram4_run0_eq

private def box27973_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram4_run0 0 0 1 9 (94777452432205) false).map Grid.toRows)
private def box27973_12_gram4_left : Option (Grid 12) := box27973_12_gram4_leftRows.map Grid.ofRows
private theorem box27973_12_gram4_left_eq : splitChild? row27973Orientation.signs box27973_12_gram4_run0 0 0 1 9 (94777452432205) false = box27973_12_gram4_left := by decide +kernel

private def box27973_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram4_run0 0 0 1 9 (94777452432205) true).map Grid.toRows)
private def box27973_12_gram4_right : Option (Grid 12) := box27973_12_gram4_rightRows.map Grid.ofRows
private theorem box27973_12_gram4_right_eq : splitChild? row27973Orientation.signs box27973_12_gram4_run0 0 0 1 9 (94777452432205) true = box27973_12_gram4_right := by decide +kernel

private def box27973_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram4_left.bind (run row27973Orientation.signs 14 0x40525042425121305296524350419240324043915091409194519031))).map Grid.toRows)
private def box27973_12_gram5_run0 : Option (Grid 12) := box27973_12_gram5_run0Rows.map Grid.ofRows
private theorem box27973_12_gram5_run0_eq : (box27973_12_gram4_left.bind (run row27973Orientation.signs 14 0x40525042425121305296524350419240324043915091409194519031)) = box27973_12_gram5_run0 := by decide +kernel

private theorem box27973_12_gram5_run : box27973_12_gram4_left.bind (run row27973Orientation.signs 14 0x40525042425121305296524350419240324043915091409194519031) = box27973_12_gram5_run0 :=
  box27973_12_gram5_run0_eq

def box27973_12_gram5 : Tree 12 := .close 14 0x40525042425121305296524350419240324043915091409194519031
private theorem box27973_12_gram5_checked : box27973_12_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27973_12_gram5_run (by decide +kernel)

private def box27973_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram4_right.bind (run row27973Orientation.signs 8 0x31203254215442535243534243919451))).map Grid.toRows)
private def box27973_12_gram6_run0 : Option (Grid 12) := box27973_12_gram6_run0Rows.map Grid.ofRows
private theorem box27973_12_gram6_run0_eq : (box27973_12_gram4_right.bind (run row27973Orientation.signs 8 0x31203254215442535243534243919451)) = box27973_12_gram6_run0 := by decide +kernel

private theorem box27973_12_gram6_run : box27973_12_gram4_right.bind (run row27973Orientation.signs 8 0x31203254215442535243534243919451) = box27973_12_gram6_run0 :=
  box27973_12_gram6_run0_eq

def box27973_12_gram6 : Tree 12 := .close 8 0x31203254215442535243534243919451
private theorem box27973_12_gram6_checked : box27973_12_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27973_12_gram6_run (by decide +kernel)

def box27973_12_gram4 : Tree 12 := .split 9 0x321021303210215452969240409194519031 1 9 (94777452432205) box27973_12_gram5 box27973_12_gram6
private theorem box27973_12_gram4_checked : box27973_12_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27973_12_gram4_run box27973_12_gram4_left_eq box27973_12_gram4_right_eq box27973_12_gram5_checked box27973_12_gram6_checked

def box27973_12_gram2 : Tree 12 := .split 0 0x0 1 9 (73746222335493) box27973_12_gram3 box27973_12_gram4
private theorem box27973_12_gram2_checked : box27973_12_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27973_12_gram2_run box27973_12_gram2_left_eq box27973_12_gram2_right_eq box27973_12_gram3_checked box27973_12_gram4_checked

private theorem box27973_12_gram7_run : box27973_12_gram1_right.bind (run row27973Orientation.signs 0 0x0) = box27973_12_gram1_right :=
  run_from_zero row27973Orientation.signs 0 box27973_12_gram1_right

private def box27973_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram1_right 0 0 1 9 (73746222335493) false).map Grid.toRows)
private def box27973_12_gram7_left : Option (Grid 12) := box27973_12_gram7_leftRows.map Grid.ofRows
private theorem box27973_12_gram7_left_eq : splitChild? row27973Orientation.signs box27973_12_gram1_right 0 0 1 9 (73746222335493) false = box27973_12_gram7_left := by decide +kernel

private def box27973_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram1_right 0 0 1 9 (73746222335493) true).map Grid.toRows)
private def box27973_12_gram7_right : Option (Grid 12) := box27973_12_gram7_rightRows.map Grid.ofRows
private theorem box27973_12_gram7_right_eq : splitChild? row27973Orientation.signs box27973_12_gram1_right 0 0 1 9 (73746222335493) true = box27973_12_gram7_right := by decide +kernel

private def box27973_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram7_left.bind (run row27973Orientation.signs 12 0x95868591958685919586859186b9b69598318193918398b1))).map Grid.toRows)
private def box27973_12_gram8_run0 : Option (Grid 12) := box27973_12_gram8_run0Rows.map Grid.ofRows
private theorem box27973_12_gram8_run0_eq : (box27973_12_gram7_left.bind (run row27973Orientation.signs 12 0x95868591958685919586859186b9b69598318193918398b1)) = box27973_12_gram8_run0 := by decide +kernel

private theorem box27973_12_gram8_run : box27973_12_gram7_left.bind (run row27973Orientation.signs 12 0x95868591958685919586859186b9b69598318193918398b1) = box27973_12_gram8_run0 :=
  box27973_12_gram8_run0_eq

private def box27973_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram8_run0 0 0 5 9 (-67442603405449) false).map Grid.toRows)
private def box27973_12_gram8_left : Option (Grid 12) := box27973_12_gram8_leftRows.map Grid.ofRows
private theorem box27973_12_gram8_left_eq : splitChild? row27973Orientation.signs box27973_12_gram8_run0 0 0 5 9 (-67442603405449) false = box27973_12_gram8_left := by decide +kernel

private def box27973_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram8_run0 0 0 5 9 (-67442603405449) true).map Grid.toRows)
private def box27973_12_gram8_right : Option (Grid 12) := box27973_12_gram8_rightRows.map Grid.ofRows
private theorem box27973_12_gram8_right_eq : splitChild? row27973Orientation.signs box27973_12_gram8_run0 0 0 5 9 (-67442603405449) true = box27973_12_gram8_right := by decide +kernel

private def box27973_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram8_left.bind (run row27973Orientation.signs 1 0x85b9))).map Grid.toRows)
private def box27973_12_gram9_run0 : Option (Grid 12) := box27973_12_gram9_run0Rows.map Grid.ofRows
private theorem box27973_12_gram9_run0_eq : (box27973_12_gram8_left.bind (run row27973Orientation.signs 1 0x85b9)) = box27973_12_gram9_run0 := by decide +kernel

private theorem box27973_12_gram9_run : box27973_12_gram8_left.bind (run row27973Orientation.signs 1 0x85b9) = box27973_12_gram9_run0 :=
  box27973_12_gram9_run0_eq

private def box27973_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram9_run0 0 0 5 9 (-83806459764697) false).map Grid.toRows)
private def box27973_12_gram9_left : Option (Grid 12) := box27973_12_gram9_leftRows.map Grid.ofRows
private theorem box27973_12_gram9_left_eq : splitChild? row27973Orientation.signs box27973_12_gram9_run0 0 0 5 9 (-83806459764697) false = box27973_12_gram9_left := by decide +kernel

private def box27973_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram9_run0 0 0 5 9 (-83806459764697) true).map Grid.toRows)
private def box27973_12_gram9_right : Option (Grid 12) := box27973_12_gram9_rightRows.map Grid.ofRows
private theorem box27973_12_gram9_right_eq : splitChild? row27973Orientation.signs box27973_12_gram9_run0 0 0 5 9 (-83806459764697) true = box27973_12_gram9_right := by decide +kernel

private def box27973_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram9_left.bind (run row27973Orientation.signs 3 0x9183985185b9))).map Grid.toRows)
private def box27973_12_gram10_run0 : Option (Grid 12) := box27973_12_gram10_run0Rows.map Grid.ofRows
private theorem box27973_12_gram10_run0_eq : (box27973_12_gram9_left.bind (run row27973Orientation.signs 3 0x9183985185b9)) = box27973_12_gram10_run0 := by decide +kernel

private theorem box27973_12_gram10_run : box27973_12_gram9_left.bind (run row27973Orientation.signs 3 0x9183985185b9) = box27973_12_gram10_run0 :=
  box27973_12_gram10_run0_eq

def box27973_12_gram10 : Tree 12 := .close 3 0x9183985185b9
private theorem box27973_12_gram10_checked : box27973_12_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box27973_12_gram10_run (by decide +kernel)

private def box27973_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram9_right.bind (run row27973Orientation.signs 5 0x9183985185b998b58591))).map Grid.toRows)
private def box27973_12_gram11_run0 : Option (Grid 12) := box27973_12_gram11_run0Rows.map Grid.ofRows
private theorem box27973_12_gram11_run0_eq : (box27973_12_gram9_right.bind (run row27973Orientation.signs 5 0x9183985185b998b58591)) = box27973_12_gram11_run0 := by decide +kernel

private theorem box27973_12_gram11_run : box27973_12_gram9_right.bind (run row27973Orientation.signs 5 0x9183985185b998b58591) = box27973_12_gram11_run0 :=
  box27973_12_gram11_run0_eq

def box27973_12_gram11 : Tree 12 := .close 5 0x9183985185b998b58591
private theorem box27973_12_gram11_checked : box27973_12_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box27973_12_gram11_run (by decide +kernel)

def box27973_12_gram9 : Tree 12 := .split 1 0x85b9 5 9 (-83806459764697) box27973_12_gram10 box27973_12_gram11
private theorem box27973_12_gram9_checked : box27973_12_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box27973_12_gram9_run box27973_12_gram9_left_eq box27973_12_gram9_right_eq box27973_12_gram10_checked box27973_12_gram11_checked

private def box27973_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram8_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_12_gram12_run0 : Option (Grid 12) := box27973_12_gram12_run0Rows.map Grid.ofRows
private theorem box27973_12_gram12_run0_eq : (box27973_12_gram8_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_12_gram12_run0 := by decide +kernel

private theorem box27973_12_gram12_run : box27973_12_gram8_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_12_gram12_run0 :=
  box27973_12_gram12_run0_eq

def box27973_12_gram12 : Tree 12 := .close 1 0xb695
private theorem box27973_12_gram12_checked : box27973_12_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27973_12_gram12_run (by decide +kernel)

def box27973_12_gram8 : Tree 12 := .split 12 0x95868591958685919586859186b9b69598318193918398b1 5 9 (-67442603405449) box27973_12_gram9 box27973_12_gram12
private theorem box27973_12_gram8_checked : box27973_12_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27973_12_gram8_run box27973_12_gram8_left_eq box27973_12_gram8_right_eq box27973_12_gram9_checked box27973_12_gram12_checked

private theorem box27973_12_gram13_run : box27973_12_gram7_right.bind (run row27973Orientation.signs 0 0x0) = box27973_12_gram7_right :=
  run_from_zero row27973Orientation.signs 0 box27973_12_gram7_right

private def box27973_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram7_right 0 0 5 9 (-63926304113136) false).map Grid.toRows)
private def box27973_12_gram13_left : Option (Grid 12) := box27973_12_gram13_leftRows.map Grid.ofRows
private theorem box27973_12_gram13_left_eq : splitChild? row27973Orientation.signs box27973_12_gram7_right 0 0 5 9 (-63926304113136) false = box27973_12_gram13_left := by decide +kernel

private def box27973_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram7_right 0 0 5 9 (-63926304113136) true).map Grid.toRows)
private def box27973_12_gram13_right : Option (Grid 12) := box27973_12_gram13_rightRows.map Grid.ofRows
private theorem box27973_12_gram13_right_eq : splitChild? row27973Orientation.signs box27973_12_gram7_right 0 0 5 9 (-63926304113136) true = box27973_12_gram13_right := by decide +kernel

private theorem box27973_12_gram14_run : box27973_12_gram13_left.bind (run row27973Orientation.signs 0 0x0) = box27973_12_gram13_left :=
  run_from_zero row27973Orientation.signs 0 box27973_12_gram13_left

private def box27973_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram13_left 0 0 1 9 (94777452432205) false).map Grid.toRows)
private def box27973_12_gram14_left : Option (Grid 12) := box27973_12_gram14_leftRows.map Grid.ofRows
private theorem box27973_12_gram14_left_eq : splitChild? row27973Orientation.signs box27973_12_gram13_left 0 0 1 9 (94777452432205) false = box27973_12_gram14_left := by decide +kernel

private def box27973_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram13_left 0 0 1 9 (94777452432205) true).map Grid.toRows)
private def box27973_12_gram14_right : Option (Grid 12) := box27973_12_gram14_rightRows.map Grid.ofRows
private theorem box27973_12_gram14_right_eq : splitChild? row27973Orientation.signs box27973_12_gram13_left 0 0 1 9 (94777452432205) true = box27973_12_gram14_right := by decide +kernel

private def box27973_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram14_left.bind (run row27973Orientation.signs 6 0xa07470914091945197319031))).map Grid.toRows)
private def box27973_12_gram15_run0 : Option (Grid 12) := box27973_12_gram15_run0Rows.map Grid.ofRows
private theorem box27973_12_gram15_run0_eq : (box27973_12_gram14_left.bind (run row27973Orientation.signs 6 0xa07470914091945197319031)) = box27973_12_gram15_run0 := by decide +kernel

private theorem box27973_12_gram15_run : box27973_12_gram14_left.bind (run row27973Orientation.signs 6 0xa07470914091945197319031) = box27973_12_gram15_run0 :=
  box27973_12_gram15_run0_eq

private def box27973_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram15_run0 0 0 5 9 (-82048310118540) false).map Grid.toRows)
private def box27973_12_gram15_left : Option (Grid 12) := box27973_12_gram15_leftRows.map Grid.ofRows
private theorem box27973_12_gram15_left_eq : splitChild? row27973Orientation.signs box27973_12_gram15_run0 0 0 5 9 (-82048310118540) false = box27973_12_gram15_left := by decide +kernel

private def box27973_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram15_run0 0 0 5 9 (-82048310118540) true).map Grid.toRows)
private def box27973_12_gram15_right : Option (Grid 12) := box27973_12_gram15_rightRows.map Grid.ofRows
private theorem box27973_12_gram15_right_eq : splitChild? row27973Orientation.signs box27973_12_gram15_run0 0 0 5 9 (-82048310118540) true = box27973_12_gram15_right := by decide +kernel

private def box27973_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram15_left.bind (run row27973Orientation.signs 2 0x5041b695))).map Grid.toRows)
private def box27973_12_gram16_run0 : Option (Grid 12) := box27973_12_gram16_run0Rows.map Grid.ofRows
private theorem box27973_12_gram16_run0_eq : (box27973_12_gram15_left.bind (run row27973Orientation.signs 2 0x5041b695)) = box27973_12_gram16_run0 := by decide +kernel

private theorem box27973_12_gram16_run : box27973_12_gram15_left.bind (run row27973Orientation.signs 2 0x5041b695) = box27973_12_gram16_run0 :=
  box27973_12_gram16_run0_eq

private def box27973_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram16_run0 0 0 1 9 (84261837383849) false).map Grid.toRows)
private def box27973_12_gram16_left : Option (Grid 12) := box27973_12_gram16_leftRows.map Grid.ofRows
private theorem box27973_12_gram16_left_eq : splitChild? row27973Orientation.signs box27973_12_gram16_run0 0 0 1 9 (84261837383849) false = box27973_12_gram16_left := by decide +kernel

private def box27973_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram16_run0 0 0 1 9 (84261837383849) true).map Grid.toRows)
private def box27973_12_gram16_right : Option (Grid 12) := box27973_12_gram16_rightRows.map Grid.ofRows
private theorem box27973_12_gram16_right_eq : splitChild? row27973Orientation.signs box27973_12_gram16_run0 0 0 1 9 (84261837383849) true = box27973_12_gram16_right := by decide +kernel

private def box27973_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram16_left.bind (run row27973Orientation.signs 13 0x605460426450642060b95096b0656042b0915091409194519031))).map Grid.toRows)
private def box27973_12_gram17_run0 : Option (Grid 12) := box27973_12_gram17_run0Rows.map Grid.ofRows
private theorem box27973_12_gram17_run0_eq : (box27973_12_gram16_left.bind (run row27973Orientation.signs 13 0x605460426450642060b95096b0656042b0915091409194519031)) = box27973_12_gram17_run0 := by decide +kernel

private theorem box27973_12_gram17_run : box27973_12_gram16_left.bind (run row27973Orientation.signs 13 0x605460426450642060b95096b0656042b0915091409194519031) = box27973_12_gram17_run0 :=
  box27973_12_gram17_run0_eq

def box27973_12_gram17 : Tree 12 := .close 13 0x605460426450642060b95096b0656042b0915091409194519031
private theorem box27973_12_gram17_checked : box27973_12_gram17.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box27973_12_gram17_run (by decide +kernel)

private def box27973_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram16_right.bind (run row27973Orientation.signs 13 0x50424051526060b950966095b0656042b0915091409194519031))).map Grid.toRows)
private def box27973_12_gram18_run0 : Option (Grid 12) := box27973_12_gram18_run0Rows.map Grid.ofRows
private theorem box27973_12_gram18_run0_eq : (box27973_12_gram16_right.bind (run row27973Orientation.signs 13 0x50424051526060b950966095b0656042b0915091409194519031)) = box27973_12_gram18_run0 := by decide +kernel

private theorem box27973_12_gram18_run : box27973_12_gram16_right.bind (run row27973Orientation.signs 13 0x50424051526060b950966095b0656042b0915091409194519031) = box27973_12_gram18_run0 :=
  box27973_12_gram18_run0_eq

def box27973_12_gram18 : Tree 12 := .close 13 0x50424051526060b950966095b0656042b0915091409194519031
private theorem box27973_12_gram18_checked : box27973_12_gram18.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box27973_12_gram18_run (by decide +kernel)

def box27973_12_gram16 : Tree 12 := .split 2 0x5041b695 1 9 (84261837383849) box27973_12_gram17 box27973_12_gram18
private theorem box27973_12_gram16_checked : box27973_12_gram16.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box27973_12_gram16_run box27973_12_gram16_left_eq box27973_12_gram16_right_eq box27973_12_gram17_checked box27973_12_gram18_checked

private def box27973_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram15_right.bind (run row27973Orientation.signs 32 0x21a797a4a1947194a07270914091a27194a0a24032402130429797a4a1947194a094a07243917091409194a0a2409240324021a7429797a4a1947194a094a07243917091409194a097a47194a0727091409194a097a47194a253a0727091409194a0a19032509240529697a47194a253a0727091409194a032509240529697a47194a0727091409194a0924097a4409194a0a072a2533250529670919240b695a395a09597a45391509140919451))).map Grid.toRows)
private def box27973_12_gram19_run0 : Option (Grid 12) := box27973_12_gram19_run0Rows.map Grid.ofRows
private theorem box27973_12_gram19_run0_eq : (box27973_12_gram15_right.bind (run row27973Orientation.signs 32 0x21a797a4a1947194a07270914091a27194a0a24032402130429797a4a1947194a094a07243917091409194a0a2409240324021a7429797a4a1947194a094a07243917091409194a097a47194a0727091409194a097a47194a253a0727091409194a0a19032509240529697a47194a253a0727091409194a032509240529697a47194a0727091409194a0924097a4409194a0a072a2533250529670919240b695a395a09597a45391509140919451)) = box27973_12_gram19_run0 := by decide +kernel

private def box27973_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram19_run0.bind (run row27973Orientation.signs 32 0x21a797a4a1947194a07270914091a27194a0a24032402130429797a4a1947194a094a07243917091409194a0a2409240324021a7429797a4a1947194a094a07243917091409194a097a47194a0727091409194a097a47194a253a0727091409194a0a19032509240529697a47194))).map Grid.toRows)
private def box27973_12_gram19_run32 : Option (Grid 12) := box27973_12_gram19_run32Rows.map Grid.ofRows
private theorem box27973_12_gram19_run32_eq : (box27973_12_gram19_run0.bind (run row27973Orientation.signs 32 0x21a797a4a1947194a07270914091a27194a0a24032402130429797a4a1947194a094a07243917091409194a0a2409240324021a7429797a4a1947194a094a07243917091409194a097a47194a0727091409194a097a47194a253a0727091409194a0a19032509240529697a47194)) = box27973_12_gram19_run32 := by decide +kernel

private def box27973_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram19_run32.bind (run row27973Orientation.signs 23 0x21a797a4a1947194a07270914091a27194a0a24032402130429797a4a1947194a094a07243917091409194a0a240))).map Grid.toRows)
private def box27973_12_gram19_run64 : Option (Grid 12) := box27973_12_gram19_run64Rows.map Grid.ofRows
private theorem box27973_12_gram19_run64_eq : (box27973_12_gram19_run32.bind (run row27973Orientation.signs 23 0x21a797a4a1947194a07270914091a27194a0a24032402130429797a4a1947194a094a07243917091409194a0a240)) = box27973_12_gram19_run64 := by decide +kernel

private theorem box27973_12_gram19_run : box27973_12_gram15_right.bind (run row27973Orientation.signs 87 0x21a797a4a1947194a07270914091a27194a0a24032402130429797a4a1947194a094a07243917091409194a0a2409240324021a7429797a4a1947194a094a07243917091409194a097a47194a0727091409194a097a47194a253a0727091409194a0a19032509240529697a47194a253a0727091409194a032509240529697a47194a0727091409194a0924097a4409194a0a072a2533250529670919240b695a395a09597a45391509140919451) = box27973_12_gram19_run64 :=
  run_from_eq row27973Orientation.signs 32 55 0x21a797a4a1947194a07270914091a27194a0a24032402130429797a4a1947194a094a07243917091409194a0a2409240324021a7429797a4a1947194a094a07243917091409194a097a47194a0727091409194a097a47194a253a0727091409194a0a19032509240529697a47194a253a0727091409194a032509240529697a47194a0727091409194a0924097a4409194a0a072a2533250529670919240b695a395a09597a45391509140919451 box27973_12_gram19_run0_eq (run_from_eq row27973Orientation.signs 32 23 0x21a797a4a1947194a07270914091a27194a0a24032402130429797a4a1947194a094a07243917091409194a0a2409240324021a7429797a4a1947194a094a07243917091409194a097a47194a0727091409194a097a47194a253a0727091409194a0a19032509240529697a47194 box27973_12_gram19_run32_eq (box27973_12_gram19_run64_eq))

private def box27973_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram19_run64 0 0 1 9 (84261837383849) false).map Grid.toRows)
private def box27973_12_gram19_left : Option (Grid 12) := box27973_12_gram19_leftRows.map Grid.ofRows
private theorem box27973_12_gram19_left_eq : splitChild? row27973Orientation.signs box27973_12_gram19_run64 0 0 1 9 (84261837383849) false = box27973_12_gram19_left := by decide +kernel

private def box27973_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram19_run64 0 0 1 9 (84261837383849) true).map Grid.toRows)
private def box27973_12_gram19_right : Option (Grid 12) := box27973_12_gram19_rightRows.map Grid.ofRows
private theorem box27973_12_gram19_right_eq : splitChild? row27973Orientation.signs box27973_12_gram19_run64 0 0 1 9 (84261837383849) true = box27973_12_gram19_right := by decide +kernel

private def box27973_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram19_left.bind (run row27973Orientation.signs 10 0x40a990a4a07270914091a2719451903194a02130))).map Grid.toRows)
private def box27973_12_gram20_run0 : Option (Grid 12) := box27973_12_gram20_run0Rows.map Grid.ofRows
private theorem box27973_12_gram20_run0_eq : (box27973_12_gram19_left.bind (run row27973Orientation.signs 10 0x40a990a4a07270914091a2719451903194a02130)) = box27973_12_gram20_run0 := by decide +kernel

private theorem box27973_12_gram20_run : box27973_12_gram19_left.bind (run row27973Orientation.signs 10 0x40a990a4a07270914091a2719451903194a02130) = box27973_12_gram20_run0 :=
  box27973_12_gram20_run0_eq

def box27973_12_gram20 : Tree 12 := .close 10 0x40a990a4a07270914091a2719451903194a02130
private theorem box27973_12_gram20_checked : box27973_12_gram20.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27973_12_gram20_run (by decide +kernel)

private def box27973_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram19_right.bind (run row27973Orientation.signs 9 0x60546042642060b9b065b091509140919031))).map Grid.toRows)
private def box27973_12_gram21_run0 : Option (Grid 12) := box27973_12_gram21_run0Rows.map Grid.ofRows
private theorem box27973_12_gram21_run0_eq : (box27973_12_gram19_right.bind (run row27973Orientation.signs 9 0x60546042642060b9b065b091509140919031)) = box27973_12_gram21_run0 := by decide +kernel

private theorem box27973_12_gram21_run : box27973_12_gram19_right.bind (run row27973Orientation.signs 9 0x60546042642060b9b065b091509140919031) = box27973_12_gram21_run0 :=
  box27973_12_gram21_run0_eq

def box27973_12_gram21 : Tree 12 := .close 9 0x60546042642060b9b065b091509140919031
private theorem box27973_12_gram21_checked : box27973_12_gram21.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box27973_12_gram21_run (by decide +kernel)

def box27973_12_gram19 : Tree 12 := .split 87 0x21a797a4a1947194a07270914091a27194a0a24032402130429797a4a1947194a094a07243917091409194a0a2409240324021a7429797a4a1947194a094a07243917091409194a097a47194a0727091409194a097a47194a253a0727091409194a0a19032509240529697a47194a253a0727091409194a032509240529697a47194a0727091409194a0924097a4409194a0a072a2533250529670919240b695a395a09597a45391509140919451 1 9 (84261837383849) box27973_12_gram20 box27973_12_gram21
private theorem box27973_12_gram19_checked : box27973_12_gram19.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box27973_12_gram19_run box27973_12_gram19_left_eq box27973_12_gram19_right_eq box27973_12_gram20_checked box27973_12_gram21_checked

def box27973_12_gram15 : Tree 12 := .split 6 0xa07470914091945197319031 5 9 (-82048310118540) box27973_12_gram16 box27973_12_gram19
private theorem box27973_12_gram15_checked : box27973_12_gram15.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box27973_12_gram15_run box27973_12_gram15_left_eq box27973_12_gram15_right_eq box27973_12_gram16_checked box27973_12_gram19_checked

private def box27973_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram14_right.bind (run row27973Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27973_12_gram22_run0 : Option (Grid 12) := box27973_12_gram22_run0Rows.map Grid.ofRows
private theorem box27973_12_gram22_run0_eq : (box27973_12_gram14_right.bind (run row27973Orientation.signs 1 0x9031)) = box27973_12_gram22_run0 := by decide +kernel

private theorem box27973_12_gram22_run : box27973_12_gram14_right.bind (run row27973Orientation.signs 1 0x9031) = box27973_12_gram22_run0 :=
  box27973_12_gram22_run0_eq

private def box27973_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram22_run0 0 0 5 9 (-82048310118540) false).map Grid.toRows)
private def box27973_12_gram22_left : Option (Grid 12) := box27973_12_gram22_leftRows.map Grid.ofRows
private theorem box27973_12_gram22_left_eq : splitChild? row27973Orientation.signs box27973_12_gram22_run0 0 0 5 9 (-82048310118540) false = box27973_12_gram22_left := by decide +kernel

private def box27973_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram22_run0 0 0 5 9 (-82048310118540) true).map Grid.toRows)
private def box27973_12_gram22_right : Option (Grid 12) := box27973_12_gram22_rightRows.map Grid.ofRows
private theorem box27973_12_gram22_right_eq : splitChild? row27973Orientation.signs box27973_12_gram22_run0 0 0 5 9 (-82048310118540) true = box27973_12_gram22_right := by decide +kernel

private def box27973_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram22_left.bind (run row27973Orientation.signs 27 0x514221909210529692652154425352434352534243919431924021303210215442535243435253422130529692403240439140919451))).map Grid.toRows)
private def box27973_12_gram23_run0 : Option (Grid 12) := box27973_12_gram23_run0Rows.map Grid.ofRows
private theorem box27973_12_gram23_run0_eq : (box27973_12_gram22_left.bind (run row27973Orientation.signs 27 0x514221909210529692652154425352434352534243919431924021303210215442535243435253422130529692403240439140919451)) = box27973_12_gram23_run0 := by decide +kernel

private theorem box27973_12_gram23_run : box27973_12_gram22_left.bind (run row27973Orientation.signs 27 0x514221909210529692652154425352434352534243919431924021303210215442535243435253422130529692403240439140919451) = box27973_12_gram23_run0 :=
  box27973_12_gram23_run0_eq

def box27973_12_gram23 : Tree 12 := .close 27 0x514221909210529692652154425352434352534243919431924021303210215442535243435253422130529692403240439140919451
private theorem box27973_12_gram23_checked : box27973_12_gram23.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box27973_12_gram23_run (by decide +kernel)

private def box27973_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram22_right.bind (run row27973Orientation.signs 4 0x5041b69540919451))).map Grid.toRows)
private def box27973_12_gram24_run0 : Option (Grid 12) := box27973_12_gram24_run0Rows.map Grid.ofRows
private theorem box27973_12_gram24_run0_eq : (box27973_12_gram22_right.bind (run row27973Orientation.signs 4 0x5041b69540919451)) = box27973_12_gram24_run0 := by decide +kernel

private theorem box27973_12_gram24_run : box27973_12_gram22_right.bind (run row27973Orientation.signs 4 0x5041b69540919451) = box27973_12_gram24_run0 :=
  box27973_12_gram24_run0_eq

private def box27973_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram24_run0 0 0 1 9 (105293067480561) false).map Grid.toRows)
private def box27973_12_gram24_left : Option (Grid 12) := box27973_12_gram24_leftRows.map Grid.ofRows
private theorem box27973_12_gram24_left_eq : splitChild? row27973Orientation.signs box27973_12_gram24_run0 0 0 1 9 (105293067480561) false = box27973_12_gram24_left := by decide +kernel

private def box27973_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram24_run0 0 0 1 9 (105293067480561) true).map Grid.toRows)
private def box27973_12_gram24_right : Option (Grid 12) := box27973_12_gram24_rightRows.map Grid.ofRows
private theorem box27973_12_gram24_right_eq : splitChild? row27973Orientation.signs box27973_12_gram24_run0 0 0 1 9 (105293067480561) true = box27973_12_gram24_right := by decide +kernel

private def box27973_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram24_left.bind (run row27973Orientation.signs 10 0x6054642060b9b0656042b0915091409194519031))).map Grid.toRows)
private def box27973_12_gram25_run0 : Option (Grid 12) := box27973_12_gram25_run0Rows.map Grid.ofRows
private theorem box27973_12_gram25_run0_eq : (box27973_12_gram24_left.bind (run row27973Orientation.signs 10 0x6054642060b9b0656042b0915091409194519031)) = box27973_12_gram25_run0 := by decide +kernel

private theorem box27973_12_gram25_run : box27973_12_gram24_left.bind (run row27973Orientation.signs 10 0x6054642060b9b0656042b0915091409194519031) = box27973_12_gram25_run0 :=
  box27973_12_gram25_run0_eq

def box27973_12_gram25 : Tree 12 := .close 10 0x6054642060b9b0656042b0915091409194519031
private theorem box27973_12_gram25_checked : box27973_12_gram25.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box27973_12_gram25_run (by decide +kernel)

private def box27973_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram24_right.bind (run row27973Orientation.signs 14 0x41656190642060b9b096b065604360424391b0915091409194519031))).map Grid.toRows)
private def box27973_12_gram26_run0 : Option (Grid 12) := box27973_12_gram26_run0Rows.map Grid.ofRows
private theorem box27973_12_gram26_run0_eq : (box27973_12_gram24_right.bind (run row27973Orientation.signs 14 0x41656190642060b9b096b065604360424391b0915091409194519031)) = box27973_12_gram26_run0 := by decide +kernel

private theorem box27973_12_gram26_run : box27973_12_gram24_right.bind (run row27973Orientation.signs 14 0x41656190642060b9b096b065604360424391b0915091409194519031) = box27973_12_gram26_run0 :=
  box27973_12_gram26_run0_eq

def box27973_12_gram26 : Tree 12 := .close 14 0x41656190642060b9b096b065604360424391b0915091409194519031
private theorem box27973_12_gram26_checked : box27973_12_gram26.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box27973_12_gram26_run (by decide +kernel)

def box27973_12_gram24 : Tree 12 := .split 4 0x5041b69540919451 1 9 (105293067480561) box27973_12_gram25 box27973_12_gram26
private theorem box27973_12_gram24_checked : box27973_12_gram24.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box27973_12_gram24_run box27973_12_gram24_left_eq box27973_12_gram24_right_eq box27973_12_gram25_checked box27973_12_gram26_checked

def box27973_12_gram22 : Tree 12 := .split 1 0x9031 5 9 (-82048310118540) box27973_12_gram23 box27973_12_gram24
private theorem box27973_12_gram22_checked : box27973_12_gram22.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box27973_12_gram22_run box27973_12_gram22_left_eq box27973_12_gram22_right_eq box27973_12_gram23_checked box27973_12_gram24_checked

def box27973_12_gram14 : Tree 12 := .split 0 0x0 1 9 (94777452432205) box27973_12_gram15 box27973_12_gram22
private theorem box27973_12_gram14_checked : box27973_12_gram14.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27973_12_gram14_run box27973_12_gram14_left_eq box27973_12_gram14_right_eq box27973_12_gram15_checked box27973_12_gram22_checked

private def box27973_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram13_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_12_gram27_run0 : Option (Grid 12) := box27973_12_gram27_run0Rows.map Grid.ofRows
private theorem box27973_12_gram27_run0_eq : (box27973_12_gram13_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_12_gram27_run0 := by decide +kernel

private theorem box27973_12_gram27_run : box27973_12_gram13_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_12_gram27_run0 :=
  box27973_12_gram27_run0_eq

def box27973_12_gram27 : Tree 12 := .close 1 0xb695
private theorem box27973_12_gram27_checked : box27973_12_gram27.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box27973_12_gram27_run (by decide +kernel)

def box27973_12_gram13 : Tree 12 := .split 0 0x0 5 9 (-63926304113136) box27973_12_gram14 box27973_12_gram27
private theorem box27973_12_gram13_checked : box27973_12_gram13.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box27973_12_gram13_run box27973_12_gram13_left_eq box27973_12_gram13_right_eq box27973_12_gram14_checked box27973_12_gram27_checked

def box27973_12_gram7 : Tree 12 := .split 0 0x0 1 9 (73746222335493) box27973_12_gram8 box27973_12_gram13
private theorem box27973_12_gram7_checked : box27973_12_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_12_gram7_run box27973_12_gram7_left_eq box27973_12_gram7_right_eq box27973_12_gram8_checked box27973_12_gram13_checked

def box27973_12_gram1 : Tree 12 := .split 0 0x0 5 9 (-100170316123944) box27973_12_gram2 box27973_12_gram7
private theorem box27973_12_gram1_checked : box27973_12_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_12_gram1_run box27973_12_gram1_left_eq box27973_12_gram1_right_eq box27973_12_gram2_checked box27973_12_gram7_checked

private theorem box27973_12_gram28_run : box27973_12_gram0_right.bind (run row27973Orientation.signs 0 0x0) = box27973_12_gram0_right :=
  run_from_zero row27973Orientation.signs 0 box27973_12_gram0_right

private def box27973_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram0_right 0 0 1 9 (157871142722343) false).map Grid.toRows)
private def box27973_12_gram28_left : Option (Grid 12) := box27973_12_gram28_leftRows.map Grid.ofRows
private theorem box27973_12_gram28_left_eq : splitChild? row27973Orientation.signs box27973_12_gram0_right 0 0 1 9 (157871142722343) false = box27973_12_gram28_left := by decide +kernel

private def box27973_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram0_right 0 0 1 9 (157871142722343) true).map Grid.toRows)
private def box27973_12_gram28_right : Option (Grid 12) := box27973_12_gram28_rightRows.map Grid.ofRows
private theorem box27973_12_gram28_right_eq : splitChild? row27973Orientation.signs box27973_12_gram0_right 0 0 1 9 (157871142722343) true = box27973_12_gram28_right := by decide +kernel

private theorem box27973_12_gram29_run : box27973_12_gram28_left.bind (run row27973Orientation.signs 0 0x0) = box27973_12_gram28_left :=
  run_from_zero row27973Orientation.signs 0 box27973_12_gram28_left

private def box27973_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram28_left 0 0 5 9 (-68643842528063) false).map Grid.toRows)
private def box27973_12_gram29_left : Option (Grid 12) := box27973_12_gram29_leftRows.map Grid.ofRows
private theorem box27973_12_gram29_left_eq : splitChild? row27973Orientation.signs box27973_12_gram28_left 0 0 5 9 (-68643842528063) false = box27973_12_gram29_left := by decide +kernel

private def box27973_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram28_left 0 0 5 9 (-68643842528063) true).map Grid.toRows)
private def box27973_12_gram29_right : Option (Grid 12) := box27973_12_gram29_rightRows.map Grid.ofRows
private theorem box27973_12_gram29_right_eq : splitChild? row27973Orientation.signs box27973_12_gram28_left 0 0 5 9 (-68643842528063) true = box27973_12_gram29_right := by decide +kernel

private theorem box27973_12_gram30_run : box27973_12_gram29_left.bind (run row27973Orientation.signs 0 0x0) = box27973_12_gram29_left :=
  run_from_zero row27973Orientation.signs 0 box27973_12_gram29_left

private def box27973_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram29_left 0 0 1 9 (136839912625630) false).map Grid.toRows)
private def box27973_12_gram30_left : Option (Grid 12) := box27973_12_gram30_leftRows.map Grid.ofRows
private theorem box27973_12_gram30_left_eq : splitChild? row27973Orientation.signs box27973_12_gram29_left 0 0 1 9 (136839912625630) false = box27973_12_gram30_left := by decide +kernel

private def box27973_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram29_left 0 0 1 9 (136839912625630) true).map Grid.toRows)
private def box27973_12_gram30_right : Option (Grid 12) := box27973_12_gram30_rightRows.map Grid.ofRows
private theorem box27973_12_gram30_right_eq : splitChild? row27973Orientation.signs box27973_12_gram29_left 0 0 1 9 (136839912625630) true = box27973_12_gram30_right := by decide +kernel

private def box27973_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram30_left.bind (run row27973Orientation.signs 9 0x52969240b695604343915091945195419031))).map Grid.toRows)
private def box27973_12_gram31_run0 : Option (Grid 12) := box27973_12_gram31_run0Rows.map Grid.ofRows
private theorem box27973_12_gram31_run0_eq : (box27973_12_gram30_left.bind (run row27973Orientation.signs 9 0x52969240b695604343915091945195419031)) = box27973_12_gram31_run0 := by decide +kernel

private theorem box27973_12_gram31_run : box27973_12_gram30_left.bind (run row27973Orientation.signs 9 0x52969240b695604343915091945195419031) = box27973_12_gram31_run0 :=
  box27973_12_gram31_run0_eq

private def box27973_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram31_run0 0 0 5 9 (-85764623091627) false).map Grid.toRows)
private def box27973_12_gram31_left : Option (Grid 12) := box27973_12_gram31_leftRows.map Grid.ofRows
private theorem box27973_12_gram31_left_eq : splitChild? row27973Orientation.signs box27973_12_gram31_run0 0 0 5 9 (-85764623091627) false = box27973_12_gram31_left := by decide +kernel

private def box27973_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram31_run0 0 0 5 9 (-85764623091627) true).map Grid.toRows)
private def box27973_12_gram31_right : Option (Grid 12) := box27973_12_gram31_rightRows.map Grid.ofRows
private theorem box27973_12_gram31_right_eq : splitChild? row27973Orientation.signs box27973_12_gram31_run0 0 0 5 9 (-85764623091627) true = box27973_12_gram31_right := by decide +kernel

private def box27973_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram31_left.bind (run row27973Orientation.signs 1 0x4195))).map Grid.toRows)
private def box27973_12_gram32_run0 : Option (Grid 12) := box27973_12_gram32_run0Rows.map Grid.ofRows
private theorem box27973_12_gram32_run0_eq : (box27973_12_gram31_left.bind (run row27973Orientation.signs 1 0x4195)) = box27973_12_gram32_run0 := by decide +kernel

private theorem box27973_12_gram32_run : box27973_12_gram31_left.bind (run row27973Orientation.signs 1 0x4195) = box27973_12_gram32_run0 :=
  box27973_12_gram32_run0_eq

def box27973_12_gram32 : Tree 12 := .close 1 0x4195
private theorem box27973_12_gram32_checked : box27973_12_gram32.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box27973_12_gram32_run (by decide +kernel)

private def box27973_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram31_right.bind (run row27973Orientation.signs 8 0x64b5b46164b5b461b695b4956195b065))).map Grid.toRows)
private def box27973_12_gram33_run0 : Option (Grid 12) := box27973_12_gram33_run0Rows.map Grid.ofRows
private theorem box27973_12_gram33_run0_eq : (box27973_12_gram31_right.bind (run row27973Orientation.signs 8 0x64b5b46164b5b461b695b4956195b065)) = box27973_12_gram33_run0 := by decide +kernel

private theorem box27973_12_gram33_run : box27973_12_gram31_right.bind (run row27973Orientation.signs 8 0x64b5b46164b5b461b695b4956195b065) = box27973_12_gram33_run0 :=
  box27973_12_gram33_run0_eq

private def box27973_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram33_run0 0 0 1 9 (126324297577274) false).map Grid.toRows)
private def box27973_12_gram33_left : Option (Grid 12) := box27973_12_gram33_leftRows.map Grid.ofRows
private theorem box27973_12_gram33_left_eq : splitChild? row27973Orientation.signs box27973_12_gram33_run0 0 0 1 9 (126324297577274) false = box27973_12_gram33_left := by decide +kernel

private def box27973_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_12_gram33_run0 0 0 1 9 (126324297577274) true).map Grid.toRows)
private def box27973_12_gram33_right : Option (Grid 12) := box27973_12_gram33_rightRows.map Grid.ofRows
private theorem box27973_12_gram33_right_eq : splitChild? row27973Orientation.signs box27973_12_gram33_run0 0 0 1 9 (126324297577274) true = box27973_12_gram33_right := by decide +kernel

private def box27973_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram33_left.bind (run row27973Orientation.signs 32 0x6520521060b9b096509621545243435260424251405150415321502121b03210b296529664b592652154524340624251b421532121b09240321060b9529664b521544062b0424251b42121b0924060b9b2965296926521545243b042425121b092403240b296529692655243b06140519240324060b960424391b0915091409194519031))).map Grid.toRows)
private def box27973_12_gram34_run0 : Option (Grid 12) := box27973_12_gram34_run0Rows.map Grid.ofRows
private theorem box27973_12_gram34_run0_eq : (box27973_12_gram33_left.bind (run row27973Orientation.signs 32 0x6520521060b9b096509621545243435260424251405150415321502121b03210b296529664b592652154524340624251b421532121b09240321060b9529664b521544062b0424251b42121b0924060b9b2965296926521545243b042425121b092403240b296529692655243b06140519240324060b960424391b0915091409194519031)) = box27973_12_gram34_run0 := by decide +kernel

private def box27973_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram34_run0.bind (run row27973Orientation.signs 32 0x6520521060b9b096509621545243435260424251405150415321502121b03210b296529664b592652154524340624251b421532121b09240321060b9529664b521544062))).map Grid.toRows)
private def box27973_12_gram34_run32 : Option (Grid 12) := box27973_12_gram34_run32Rows.map Grid.ofRows
private theorem box27973_12_gram34_run32_eq : (box27973_12_gram34_run0.bind (run row27973Orientation.signs 32 0x6520521060b9b096509621545243435260424251405150415321502121b03210b296529664b592652154524340624251b421532121b09240321060b9529664b521544062)) = box27973_12_gram34_run32 := by decide +kernel

private def box27973_12_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram34_run32.bind (run row27973Orientation.signs 2 0x65205210))).map Grid.toRows)
private def box27973_12_gram34_run64 : Option (Grid 12) := box27973_12_gram34_run64Rows.map Grid.ofRows
private theorem box27973_12_gram34_run64_eq : (box27973_12_gram34_run32.bind (run row27973Orientation.signs 2 0x65205210)) = box27973_12_gram34_run64 := by decide +kernel

private theorem box27973_12_gram34_run : box27973_12_gram33_left.bind (run row27973Orientation.signs 66 0x6520521060b9b096509621545243435260424251405150415321502121b03210b296529664b592652154524340624251b421532121b09240321060b9529664b521544062b0424251b42121b0924060b9b2965296926521545243b042425121b092403240b296529692655243b06140519240324060b960424391b0915091409194519031) = box27973_12_gram34_run64 :=
  run_from_eq row27973Orientation.signs 32 34 0x6520521060b9b096509621545243435260424251405150415321502121b03210b296529664b592652154524340624251b421532121b09240321060b9529664b521544062b0424251b42121b0924060b9b2965296926521545243b042425121b092403240b296529692655243b06140519240324060b960424391b0915091409194519031 box27973_12_gram34_run0_eq (run_from_eq row27973Orientation.signs 32 2 0x6520521060b9b096509621545243435260424251405150415321502121b03210b296529664b592652154524340624251b421532121b09240321060b9529664b521544062 box27973_12_gram34_run32_eq (box27973_12_gram34_run64_eq))

def box27973_12_gram34 : Tree 12 := .close 66 0x6520521060b9b096509621545243435260424251405150415321502121b03210b296529664b592652154524340624251b421532121b09240321060b9529664b521544062b0424251b42121b0924060b9b2965296926521545243b042425121b092403240b296529692655243b06140519240324060b960424391b0915091409194519031
private theorem box27973_12_gram34_checked : box27973_12_gram34.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box27973_12_gram34_run (by decide +kernel)

private def box27973_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram33_right.bind (run row27973Orientation.signs 32 0x642121b0b190612060b9b296b09664b59264215452435342b04260424251b42121b0b69060b9b296529664b592643264b0426042b461b24092403240b29664b5b4956195b06592644391b0915091409194519031))).map Grid.toRows)
private def box27973_12_gram35_run0 : Option (Grid 12) := box27973_12_gram35_run0Rows.map Grid.ofRows
private theorem box27973_12_gram35_run0_eq : (box27973_12_gram33_right.bind (run row27973Orientation.signs 32 0x642121b0b190612060b9b296b09664b59264215452435342b04260424251b42121b0b69060b9b296529664b592643264b0426042b461b24092403240b29664b5b4956195b06592644391b0915091409194519031)) = box27973_12_gram35_run0 := by decide +kernel

private def box27973_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram35_run0.bind (run row27973Orientation.signs 10 0x642121b0b190612060b9b296b09664b592642154))).map Grid.toRows)
private def box27973_12_gram35_run32 : Option (Grid 12) := box27973_12_gram35_run32Rows.map Grid.ofRows
private theorem box27973_12_gram35_run32_eq : (box27973_12_gram35_run0.bind (run row27973Orientation.signs 10 0x642121b0b190612060b9b296b09664b592642154)) = box27973_12_gram35_run32 := by decide +kernel

private theorem box27973_12_gram35_run : box27973_12_gram33_right.bind (run row27973Orientation.signs 42 0x642121b0b190612060b9b296b09664b59264215452435342b04260424251b42121b0b69060b9b296529664b592643264b0426042b461b24092403240b29664b5b4956195b06592644391b0915091409194519031) = box27973_12_gram35_run32 :=
  run_from_eq row27973Orientation.signs 32 10 0x642121b0b190612060b9b296b09664b59264215452435342b04260424251b42121b0b69060b9b296529664b592643264b0426042b461b24092403240b29664b5b4956195b06592644391b0915091409194519031 box27973_12_gram35_run0_eq (box27973_12_gram35_run32_eq)

def box27973_12_gram35 : Tree 12 := .close 42 0x642121b0b190612060b9b296b09664b59264215452435342b04260424251b42121b0b69060b9b296529664b592643264b0426042b461b24092403240b29664b5b4956195b06592644391b0915091409194519031
private theorem box27973_12_gram35_checked : box27973_12_gram35.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box27973_12_gram35_run (by decide +kernel)

def box27973_12_gram33 : Tree 12 := .split 8 0x64b5b46164b5b461b695b4956195b065 1 9 (126324297577274) box27973_12_gram34 box27973_12_gram35
private theorem box27973_12_gram33_checked : box27973_12_gram33.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box27973_12_gram33_run box27973_12_gram33_left_eq box27973_12_gram33_right_eq box27973_12_gram34_checked box27973_12_gram35_checked

def box27973_12_gram31 : Tree 12 := .split 9 0x52969240b695604343915091945195419031 5 9 (-85764623091627) box27973_12_gram32 box27973_12_gram33
private theorem box27973_12_gram31_checked : box27973_12_gram31.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box27973_12_gram31_run box27973_12_gram31_left_eq box27973_12_gram31_right_eq box27973_12_gram32_checked box27973_12_gram33_checked

private def box27973_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram30_right.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_12_gram36_run0 : Option (Grid 12) := box27973_12_gram36_run0Rows.map Grid.ofRows
private theorem box27973_12_gram36_run0_eq : (box27973_12_gram30_right.bind (run row27973Orientation.signs 1 0x9051)) = box27973_12_gram36_run0 := by decide +kernel

private theorem box27973_12_gram36_run : box27973_12_gram30_right.bind (run row27973Orientation.signs 1 0x9051) = box27973_12_gram36_run0 :=
  box27973_12_gram36_run0_eq

def box27973_12_gram36 : Tree 12 := .close 1 0x9051
private theorem box27973_12_gram36_checked : box27973_12_gram36.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box27973_12_gram36_run (by decide +kernel)

def box27973_12_gram30 : Tree 12 := .split 0 0x0 1 9 (136839912625630) box27973_12_gram31 box27973_12_gram36
private theorem box27973_12_gram30_checked : box27973_12_gram30.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box27973_12_gram30_run box27973_12_gram30_left_eq box27973_12_gram30_right_eq box27973_12_gram31_checked box27973_12_gram36_checked

private def box27973_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram29_right.bind (run row27973Orientation.signs 2 0xb596b695))).map Grid.toRows)
private def box27973_12_gram37_run0 : Option (Grid 12) := box27973_12_gram37_run0Rows.map Grid.ofRows
private theorem box27973_12_gram37_run0_eq : (box27973_12_gram29_right.bind (run row27973Orientation.signs 2 0xb596b695)) = box27973_12_gram37_run0 := by decide +kernel

private theorem box27973_12_gram37_run : box27973_12_gram29_right.bind (run row27973Orientation.signs 2 0xb596b695) = box27973_12_gram37_run0 :=
  box27973_12_gram37_run0_eq

def box27973_12_gram37 : Tree 12 := .close 2 0xb596b695
private theorem box27973_12_gram37_checked : box27973_12_gram37.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box27973_12_gram37_run (by decide +kernel)

def box27973_12_gram29 : Tree 12 := .split 0 0x0 5 9 (-68643842528063) box27973_12_gram30 box27973_12_gram37
private theorem box27973_12_gram29_checked : box27973_12_gram29.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box27973_12_gram29_run box27973_12_gram29_left_eq box27973_12_gram29_right_eq box27973_12_gram30_checked box27973_12_gram37_checked

private def box27973_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_12_gram28_right.bind (run row27973Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27973_12_gram38_run0 : Option (Grid 12) := box27973_12_gram38_run0Rows.map Grid.ofRows
private theorem box27973_12_gram38_run0_eq : (box27973_12_gram28_right.bind (run row27973Orientation.signs 1 0xb691)) = box27973_12_gram38_run0 := by decide +kernel

private theorem box27973_12_gram38_run : box27973_12_gram28_right.bind (run row27973Orientation.signs 1 0xb691) = box27973_12_gram38_run0 :=
  box27973_12_gram38_run0_eq

def box27973_12_gram38 : Tree 12 := .close 1 0xb691
private theorem box27973_12_gram38_checked : box27973_12_gram38.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27973_12_gram38_run (by decide +kernel)

def box27973_12_gram28 : Tree 12 := .split 0 0x0 1 9 (157871142722343) box27973_12_gram29 box27973_12_gram38
private theorem box27973_12_gram28_checked : box27973_12_gram28.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_12_gram28_run box27973_12_gram28_left_eq box27973_12_gram28_right_eq box27973_12_gram29_checked box27973_12_gram38_checked

def box27973_12_gram0 : Tree 12 := .split 3 0x326452636042 1 9 (115808682528918) box27973_12_gram1 box27973_12_gram28
private theorem box27973_12_gram0_checked : box27973_12_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_12_start = true :=
  Tree.checkToFrom_split_eq box27973_12_gram0_run box27973_12_gram0_left_eq box27973_12_gram0_right_eq box27973_12_gram1_checked box27973_12_gram28_checked

def box27973_12 : CoherenceTree 12 := .box box27973_12_gram0

theorem box27973_12_checked : box27973_12.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27973_12_gram0)
    box27973_12_start_eq box27973_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
