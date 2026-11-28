module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26397_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box26397_0_start : Option (Grid 12) := box26397_0_startRows.map Grid.ofRows
private theorem box26397_0_start_eq : (some (angleStart row26397Pattern row26397Cuts (203787883138514, 204157319045446))) = box26397_0_start := by decide +kernel

private def box26397_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_start.bind (run row26397Orientation.signs 6 0x216095a390435261b0616031))).map Grid.toRows)
private def box26397_0_gram0_run0 : Option (Grid 12) := box26397_0_gram0_run0Rows.map Grid.ofRows
private theorem box26397_0_gram0_run0_eq : (box26397_0_start.bind (run row26397Orientation.signs 6 0x216095a390435261b0616031)) = box26397_0_gram0_run0 := by decide +kernel

private theorem box26397_0_gram0_run : box26397_0_start.bind (run row26397Orientation.signs 6 0x216095a390435261b0616031) = box26397_0_gram0_run0 :=
  box26397_0_gram0_run0_eq

private def box26397_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram0_run0 0 0 2 4 (-108883598559678) false).map Grid.toRows)
private def box26397_0_gram0_left : Option (Grid 12) := box26397_0_gram0_leftRows.map Grid.ofRows
private theorem box26397_0_gram0_left_eq : splitChild? row26397Orientation.signs box26397_0_gram0_run0 0 0 2 4 (-108883598559678) false = box26397_0_gram0_left := by decide +kernel

private def box26397_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram0_run0 0 0 2 4 (-108883598559678) true).map Grid.toRows)
private def box26397_0_gram0_right : Option (Grid 12) := box26397_0_gram0_rightRows.map Grid.ofRows
private theorem box26397_0_gram0_right_eq : splitChild? row26397Orientation.signs box26397_0_gram0_run0 0 0 2 4 (-108883598559678) true = box26397_0_gram0_right := by decide +kernel

private def box26397_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram0_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_0_gram1_run0 : Option (Grid 12) := box26397_0_gram1_run0Rows.map Grid.ofRows
private theorem box26397_0_gram1_run0_eq : (box26397_0_gram0_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_0_gram1_run0 := by decide +kernel

private theorem box26397_0_gram1_run : box26397_0_gram0_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_0_gram1_run0 :=
  box26397_0_gram1_run0_eq

private def box26397_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram1_run0 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box26397_0_gram1_left : Option (Grid 12) := box26397_0_gram1_leftRows.map Grid.ofRows
private theorem box26397_0_gram1_left_eq : splitChild? row26397Orientation.signs box26397_0_gram1_run0 0 0 4 7 (-108883598559678) false = box26397_0_gram1_left := by decide +kernel

private def box26397_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram1_run0 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box26397_0_gram1_right : Option (Grid 12) := box26397_0_gram1_rightRows.map Grid.ofRows
private theorem box26397_0_gram1_right_eq : splitChild? row26397Orientation.signs box26397_0_gram1_run0 0 0 4 7 (-108883598559678) true = box26397_0_gram1_right := by decide +kernel

private theorem box26397_0_gram2_run : box26397_0_gram1_left.bind (run row26397Orientation.signs 0 0x0) = box26397_0_gram1_left :=
  run_from_zero row26397Orientation.signs 0 box26397_0_gram1_left

private def box26397_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram1_left 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box26397_0_gram2_left : Option (Grid 12) := box26397_0_gram2_leftRows.map Grid.ofRows
private theorem box26397_0_gram2_left_eq : splitChild? row26397Orientation.signs box26397_0_gram1_left 0 0 4 7 (-156520458802562) false = box26397_0_gram2_left := by decide +kernel

private def box26397_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram1_left 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box26397_0_gram2_right : Option (Grid 12) := box26397_0_gram2_rightRows.map Grid.ofRows
private theorem box26397_0_gram2_right_eq : splitChild? row26397Orientation.signs box26397_0_gram1_left 0 0 4 7 (-156520458802562) true = box26397_0_gram2_right := by decide +kernel

private def box26397_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_0_gram3_run0 : Option (Grid 12) := box26397_0_gram3_run0Rows.map Grid.ofRows
private theorem box26397_0_gram3_run0_eq : (box26397_0_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_0_gram3_run0 := by decide +kernel

private theorem box26397_0_gram3_run : box26397_0_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_0_gram3_run0 :=
  box26397_0_gram3_run0_eq

def box26397_0_gram3 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_0_gram3_checked : box26397_0_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram3_run (by decide +kernel)

private def box26397_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram2_right.bind (run row26397Orientation.signs 1 0x9253))).map Grid.toRows)
private def box26397_0_gram4_run0 : Option (Grid 12) := box26397_0_gram4_run0Rows.map Grid.ofRows
private theorem box26397_0_gram4_run0_eq : (box26397_0_gram2_right.bind (run row26397Orientation.signs 1 0x9253)) = box26397_0_gram4_run0 := by decide +kernel

private theorem box26397_0_gram4_run : box26397_0_gram2_right.bind (run row26397Orientation.signs 1 0x9253) = box26397_0_gram4_run0 :=
  box26397_0_gram4_run0_eq

private def box26397_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram4_run0 0 0 2 4 (-150647235075200) false).map Grid.toRows)
private def box26397_0_gram4_left : Option (Grid 12) := box26397_0_gram4_leftRows.map Grid.ofRows
private theorem box26397_0_gram4_left_eq : splitChild? row26397Orientation.signs box26397_0_gram4_run0 0 0 2 4 (-150647235075200) false = box26397_0_gram4_left := by decide +kernel

private def box26397_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram4_run0 0 0 2 4 (-150647235075200) true).map Grid.toRows)
private def box26397_0_gram4_right : Option (Grid 12) := box26397_0_gram4_rightRows.map Grid.ofRows
private theorem box26397_0_gram4_right_eq : splitChild? row26397Orientation.signs box26397_0_gram4_run0 0 0 2 4 (-150647235075200) true = box26397_0_gram4_right := by decide +kernel

private def box26397_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_0_gram5_run0 : Option (Grid 12) := box26397_0_gram5_run0Rows.map Grid.ofRows
private theorem box26397_0_gram5_run0_eq : (box26397_0_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_0_gram5_run0 := by decide +kernel

private theorem box26397_0_gram5_run : box26397_0_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_0_gram5_run0 :=
  box26397_0_gram5_run0_eq

def box26397_0_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_0_gram5_checked : box26397_0_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram5_run (by decide +kernel)

private def box26397_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram4_right.bind (run row26397Orientation.signs 18 0x541050939072719470949072913270949253706254325293609290426094967492747642))).map Grid.toRows)
private def box26397_0_gram6_run0 : Option (Grid 12) := box26397_0_gram6_run0Rows.map Grid.ofRows
private theorem box26397_0_gram6_run0_eq : (box26397_0_gram4_right.bind (run row26397Orientation.signs 18 0x541050939072719470949072913270949253706254325293609290426094967492747642)) = box26397_0_gram6_run0 := by decide +kernel

private theorem box26397_0_gram6_run : box26397_0_gram4_right.bind (run row26397Orientation.signs 18 0x541050939072719470949072913270949253706254325293609290426094967492747642) = box26397_0_gram6_run0 :=
  box26397_0_gram6_run0_eq

private def box26397_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram6_run0 0 0 4 7 (-132702028681120) false).map Grid.toRows)
private def box26397_0_gram6_left : Option (Grid 12) := box26397_0_gram6_leftRows.map Grid.ofRows
private theorem box26397_0_gram6_left_eq : splitChild? row26397Orientation.signs box26397_0_gram6_run0 0 0 4 7 (-132702028681120) false = box26397_0_gram6_left := by decide +kernel

private def box26397_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram6_run0 0 0 4 7 (-132702028681120) true).map Grid.toRows)
private def box26397_0_gram6_right : Option (Grid 12) := box26397_0_gram6_rightRows.map Grid.ofRows
private theorem box26397_0_gram6_right_eq : splitChild? row26397Orientation.signs box26397_0_gram6_run0 0 0 4 7 (-132702028681120) true = box26397_0_gram6_right := by decide +kernel

private def box26397_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram6_left.bind (run row26397Orientation.signs 12 0x429774959253953275327594329475849274736476428471))).map Grid.toRows)
private def box26397_0_gram7_run0 : Option (Grid 12) := box26397_0_gram7_run0Rows.map Grid.ofRows
private theorem box26397_0_gram7_run0_eq : (box26397_0_gram6_left.bind (run row26397Orientation.signs 12 0x429774959253953275327594329475849274736476428471)) = box26397_0_gram7_run0 := by decide +kernel

private theorem box26397_0_gram7_run : box26397_0_gram6_left.bind (run row26397Orientation.signs 12 0x429774959253953275327594329475849274736476428471) = box26397_0_gram7_run0 :=
  box26397_0_gram7_run0_eq

def box26397_0_gram7 : Tree 12 := .close 12 0x429774959253953275327594329475849274736476428471
private theorem box26397_0_gram7_checked : box26397_0_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram7_run (by decide +kernel)

private def box26397_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram6_right.bind (run row26397Orientation.signs 32 0xb0646092b0515041b4975497b47696b5b9a57495ba85759485749274905465939253b962b46295327532b261b061b251329096406340541065b77495b175b1657594719421945094736490549253609290729532753291323290634054107584736490545293509392536092907295328471329063406394719460949674927471647642))).map Grid.toRows)
private def box26397_0_gram8_run0 : Option (Grid 12) := box26397_0_gram8_run0Rows.map Grid.ofRows
private theorem box26397_0_gram8_run0_eq : (box26397_0_gram6_right.bind (run row26397Orientation.signs 32 0xb0646092b0515041b4975497b47696b5b9a57495ba85759485749274905465939253b962b46295327532b261b061b251329096406340541065b77495b175b1657594719421945094736490549253609290729532753291323290634054107584736490545293509392536092907295328471329063406394719460949674927471647642)) = box26397_0_gram8_run0 := by decide +kernel

private def box26397_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram8_run0.bind (run row26397Orientation.signs 32 0xb0646092b0515041b4975497b47696b5b9a57495ba85759485749274905465939253b962b46295327532b261b061b251329096406340541065b77495b175b16575947194))).map Grid.toRows)
private def box26397_0_gram8_run32 : Option (Grid 12) := box26397_0_gram8_run32Rows.map Grid.ofRows
private theorem box26397_0_gram8_run32_eq : (box26397_0_gram8_run0.bind (run row26397Orientation.signs 32 0xb0646092b0515041b4975497b47696b5b9a57495ba85759485749274905465939253b962b46295327532b261b061b251329096406340541065b77495b175b16575947194)) = box26397_0_gram8_run32 := by decide +kernel

private def box26397_0_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram8_run32.bind (run row26397Orientation.signs 2 0xb0646092))).map Grid.toRows)
private def box26397_0_gram8_run64 : Option (Grid 12) := box26397_0_gram8_run64Rows.map Grid.ofRows
private theorem box26397_0_gram8_run64_eq : (box26397_0_gram8_run32.bind (run row26397Orientation.signs 2 0xb0646092)) = box26397_0_gram8_run64 := by decide +kernel

private theorem box26397_0_gram8_run : box26397_0_gram6_right.bind (run row26397Orientation.signs 66 0xb0646092b0515041b4975497b47696b5b9a57495ba85759485749274905465939253b962b46295327532b261b061b251329096406340541065b77495b175b1657594719421945094736490549253609290729532753291323290634054107584736490545293509392536092907295328471329063406394719460949674927471647642) = box26397_0_gram8_run64 :=
  run_from_eq row26397Orientation.signs 32 34 0xb0646092b0515041b4975497b47696b5b9a57495ba85759485749274905465939253b962b46295327532b261b061b251329096406340541065b77495b175b1657594719421945094736490549253609290729532753291323290634054107584736490545293509392536092907295328471329063406394719460949674927471647642 box26397_0_gram8_run0_eq (run_from_eq row26397Orientation.signs 32 2 0xb0646092b0515041b4975497b47696b5b9a57495ba85759485749274905465939253b962b46295327532b261b061b251329096406340541065b77495b175b16575947194 box26397_0_gram8_run32_eq (box26397_0_gram8_run64_eq))

def box26397_0_gram8 : Tree 12 := .close 66 0xb0646092b0515041b4975497b47696b5b9a57495ba85759485749274905465939253b962b46295327532b261b061b251329096406340541065b77495b175b1657594719421945094736490549253609290729532753291323290634054107584736490545293509392536092907295328471329063406394719460949674927471647642
private theorem box26397_0_gram8_checked : box26397_0_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box26397_0_gram8_run (by decide +kernel)

def box26397_0_gram6 : Tree 12 := .split 18 0x541050939072719470949072913270949253706254325293609290426094967492747642 4 7 (-132702028681120) box26397_0_gram7 box26397_0_gram8
private theorem box26397_0_gram6_checked : box26397_0_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_0_gram6_run box26397_0_gram6_left_eq box26397_0_gram6_right_eq box26397_0_gram7_checked box26397_0_gram8_checked

def box26397_0_gram4 : Tree 12 := .split 1 0x9253 2 4 (-150647235075200) box26397_0_gram5 box26397_0_gram6
private theorem box26397_0_gram4_checked : box26397_0_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_0_gram4_run box26397_0_gram4_left_eq box26397_0_gram4_right_eq box26397_0_gram5_checked box26397_0_gram6_checked

def box26397_0_gram2 : Tree 12 := .split 0 0x0 4 7 (-156520458802562) box26397_0_gram3 box26397_0_gram4
private theorem box26397_0_gram2_checked : box26397_0_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_0_gram2_run box26397_0_gram2_left_eq box26397_0_gram2_right_eq box26397_0_gram3_checked box26397_0_gram4_checked

private theorem box26397_0_gram9_run : box26397_0_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_0_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_0_gram1_right

private def box26397_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram1_right 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box26397_0_gram9_left : Option (Grid 12) := box26397_0_gram9_leftRows.map Grid.ofRows
private theorem box26397_0_gram9_left_eq : splitChild? row26397Orientation.signs box26397_0_gram1_right 0 0 4 7 (-61246738316794) false = box26397_0_gram9_left := by decide +kernel

private def box26397_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram1_right 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box26397_0_gram9_right : Option (Grid 12) := box26397_0_gram9_rightRows.map Grid.ofRows
private theorem box26397_0_gram9_right_eq : splitChild? row26397Orientation.signs box26397_0_gram1_right 0 0 4 7 (-61246738316794) true = box26397_0_gram9_right := by decide +kernel

private theorem box26397_0_gram10_run : box26397_0_gram9_left.bind (run row26397Orientation.signs 0 0x0) = box26397_0_gram9_left :=
  run_from_zero row26397Orientation.signs 0 box26397_0_gram9_left

private def box26397_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram9_left 0 0 2 4 (-150647235075200) false).map Grid.toRows)
private def box26397_0_gram10_left : Option (Grid 12) := box26397_0_gram10_leftRows.map Grid.ofRows
private theorem box26397_0_gram10_left_eq : splitChild? row26397Orientation.signs box26397_0_gram9_left 0 0 2 4 (-150647235075200) false = box26397_0_gram10_left := by decide +kernel

private def box26397_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram9_left 0 0 2 4 (-150647235075200) true).map Grid.toRows)
private def box26397_0_gram10_right : Option (Grid 12) := box26397_0_gram10_rightRows.map Grid.ofRows
private theorem box26397_0_gram10_right_eq : splitChild? row26397Orientation.signs box26397_0_gram9_left 0 0 2 4 (-150647235075200) true = box26397_0_gram10_right := by decide +kernel

private def box26397_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram10_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_0_gram11_run0 : Option (Grid 12) := box26397_0_gram11_run0Rows.map Grid.ofRows
private theorem box26397_0_gram11_run0_eq : (box26397_0_gram10_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_0_gram11_run0 := by decide +kernel

private theorem box26397_0_gram11_run : box26397_0_gram10_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_0_gram11_run0 :=
  box26397_0_gram11_run0_eq

def box26397_0_gram11 : Tree 12 := .close 1 0x4120
private theorem box26397_0_gram11_checked : box26397_0_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram11_run (by decide +kernel)

private def box26397_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram10_right.bind (run row26397Orientation.signs 3 0x906496747642))).map Grid.toRows)
private def box26397_0_gram12_run0 : Option (Grid 12) := box26397_0_gram12_run0Rows.map Grid.ofRows
private theorem box26397_0_gram12_run0_eq : (box26397_0_gram10_right.bind (run row26397Orientation.signs 3 0x906496747642)) = box26397_0_gram12_run0 := by decide +kernel

private theorem box26397_0_gram12_run : box26397_0_gram10_right.bind (run row26397Orientation.signs 3 0x906496747642) = box26397_0_gram12_run0 :=
  box26397_0_gram12_run0_eq

private def box26397_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram12_run0 0 0 4 7 (-85065168438236) false).map Grid.toRows)
private def box26397_0_gram12_left : Option (Grid 12) := box26397_0_gram12_leftRows.map Grid.ofRows
private theorem box26397_0_gram12_left_eq : splitChild? row26397Orientation.signs box26397_0_gram12_run0 0 0 4 7 (-85065168438236) false = box26397_0_gram12_left := by decide +kernel

private def box26397_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram12_run0 0 0 4 7 (-85065168438236) true).map Grid.toRows)
private def box26397_0_gram12_right : Option (Grid 12) := box26397_0_gram12_rightRows.map Grid.ofRows
private theorem box26397_0_gram12_right_eq : splitChild? row26397Orientation.signs box26397_0_gram12_run0 0 0 4 7 (-85065168438236) true = box26397_0_gram12_right := by decide +kernel

private def box26397_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram12_left.bind (run row26397Orientation.signs 23 0xb962b251b051b9a5b16550939253907265b15461b165719470949164659352939072634070966094967492747642))).map Grid.toRows)
private def box26397_0_gram13_run0 : Option (Grid 12) := box26397_0_gram13_run0Rows.map Grid.ofRows
private theorem box26397_0_gram13_run0_eq : (box26397_0_gram12_left.bind (run row26397Orientation.signs 23 0xb962b251b051b9a5b16550939253907265b15461b165719470949164659352939072634070966094967492747642)) = box26397_0_gram13_run0 := by decide +kernel

private theorem box26397_0_gram13_run : box26397_0_gram12_left.bind (run row26397Orientation.signs 23 0xb962b251b051b9a5b16550939253907265b15461b165719470949164659352939072634070966094967492747642) = box26397_0_gram13_run0 :=
  box26397_0_gram13_run0_eq

private def box26397_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram13_run0 0 0 2 4 (-129765416817439) false).map Grid.toRows)
private def box26397_0_gram13_left : Option (Grid 12) := box26397_0_gram13_leftRows.map Grid.ofRows
private theorem box26397_0_gram13_left_eq : splitChild? row26397Orientation.signs box26397_0_gram13_run0 0 0 2 4 (-129765416817439) false = box26397_0_gram13_left := by decide +kernel

private def box26397_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram13_run0 0 0 2 4 (-129765416817439) true).map Grid.toRows)
private def box26397_0_gram13_right : Option (Grid 12) := box26397_0_gram13_rightRows.map Grid.ofRows
private theorem box26397_0_gram13_right_eq : splitChild? row26397Orientation.signs box26397_0_gram13_run0 0 0 2 4 (-129765416817439) true = box26397_0_gram13_right := by decide +kernel

private def box26397_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram13_left.bind (run row26397Orientation.signs 27 0xb095b0945094b9749074b9649054b043b95191405410b476b176b39570947164b962b4627642904295329132b261b251502132402140))).map Grid.toRows)
private def box26397_0_gram14_run0 : Option (Grid 12) := box26397_0_gram14_run0Rows.map Grid.ofRows
private theorem box26397_0_gram14_run0_eq : (box26397_0_gram13_left.bind (run row26397Orientation.signs 27 0xb095b0945094b9749074b9649054b043b95191405410b476b176b39570947164b962b4627642904295329132b261b251502132402140)) = box26397_0_gram14_run0 := by decide +kernel

private theorem box26397_0_gram14_run : box26397_0_gram13_left.bind (run row26397Orientation.signs 27 0xb095b0945094b9749074b9649054b043b95191405410b476b176b39570947164b962b4627642904295329132b261b251502132402140) = box26397_0_gram14_run0 :=
  box26397_0_gram14_run0_eq

def box26397_0_gram14 : Tree 12 := .close 27 0xb095b0945094b9749074b9649054b043b95191405410b476b176b39570947164b962b4627642904295329132b261b251502132402140
private theorem box26397_0_gram14_checked : box26397_0_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram14_run (by decide +kernel)

private def box26397_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram13_right.bind (run row26397Orientation.signs 21 0xb9549532b9515490b94095403240914054103210b476b176219450949274b07490747164b46276427042))).map Grid.toRows)
private def box26397_0_gram15_run0 : Option (Grid 12) := box26397_0_gram15_run0Rows.map Grid.ofRows
private theorem box26397_0_gram15_run0_eq : (box26397_0_gram13_right.bind (run row26397Orientation.signs 21 0xb9549532b9515490b94095403240914054103210b476b176219450949274b07490747164b46276427042)) = box26397_0_gram15_run0 := by decide +kernel

private theorem box26397_0_gram15_run : box26397_0_gram13_right.bind (run row26397Orientation.signs 21 0xb9549532b9515490b94095403240914054103210b476b176219450949274b07490747164b46276427042) = box26397_0_gram15_run0 :=
  box26397_0_gram15_run0_eq

def box26397_0_gram15 : Tree 12 := .close 21 0xb9549532b9515490b94095403240914054103210b476b176219450949274b07490747164b46276427042
private theorem box26397_0_gram15_checked : box26397_0_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box26397_0_gram15_run (by decide +kernel)

def box26397_0_gram13 : Tree 12 := .split 23 0xb962b251b051b9a5b16550939253907265b15461b165719470949164659352939072634070966094967492747642 2 4 (-129765416817439) box26397_0_gram14 box26397_0_gram15
private theorem box26397_0_gram13_checked : box26397_0_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box26397_0_gram13_run box26397_0_gram13_left_eq box26397_0_gram13_right_eq box26397_0_gram14_checked box26397_0_gram15_checked

private def box26397_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram12_right.bind (run row26397Orientation.signs 13 0x7130709490727096736490726394719460949674927476427042))).map Grid.toRows)
private def box26397_0_gram16_run0 : Option (Grid 12) := box26397_0_gram16_run0Rows.map Grid.ofRows
private theorem box26397_0_gram16_run0_eq : (box26397_0_gram12_right.bind (run row26397Orientation.signs 13 0x7130709490727096736490726394719460949674927476427042)) = box26397_0_gram16_run0 := by decide +kernel

private theorem box26397_0_gram16_run : box26397_0_gram12_right.bind (run row26397Orientation.signs 13 0x7130709490727096736490726394719460949674927476427042) = box26397_0_gram16_run0 :=
  box26397_0_gram16_run0_eq

private def box26397_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram16_run0 0 0 2 4 (-129765416817439) false).map Grid.toRows)
private def box26397_0_gram16_left : Option (Grid 12) := box26397_0_gram16_leftRows.map Grid.ofRows
private theorem box26397_0_gram16_left_eq : splitChild? row26397Orientation.signs box26397_0_gram16_run0 0 0 2 4 (-129765416817439) false = box26397_0_gram16_left := by decide +kernel

private def box26397_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram16_run0 0 0 2 4 (-129765416817439) true).map Grid.toRows)
private def box26397_0_gram16_right : Option (Grid 12) := box26397_0_gram16_rightRows.map Grid.ofRows
private theorem box26397_0_gram16_right_eq : splitChild? row26397Orientation.signs box26397_0_gram16_run0 0 0 2 4 (-129765416817439) true = box26397_0_gram16_right := by decide +kernel

private def box26397_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram16_left.bind (run row26397Orientation.signs 5 0x61b565936340b1767642))).map Grid.toRows)
private def box26397_0_gram17_run0 : Option (Grid 12) := box26397_0_gram17_run0Rows.map Grid.ofRows
private theorem box26397_0_gram17_run0_eq : (box26397_0_gram16_left.bind (run row26397Orientation.signs 5 0x61b565936340b1767642)) = box26397_0_gram17_run0 := by decide +kernel

private theorem box26397_0_gram17_run : box26397_0_gram16_left.bind (run row26397Orientation.signs 5 0x61b565936340b1767642) = box26397_0_gram17_run0 :=
  box26397_0_gram17_run0_eq

def box26397_0_gram17 : Tree 12 := .close 5 0x61b565936340b1767642
private theorem box26397_0_gram17_checked : box26397_0_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram17_run (by decide +kernel)

private def box26397_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram16_right.bind (run row26397Orientation.signs 8 0x61b565936340b1766394609496747642))).map Grid.toRows)
private def box26397_0_gram18_run0 : Option (Grid 12) := box26397_0_gram18_run0Rows.map Grid.ofRows
private theorem box26397_0_gram18_run0_eq : (box26397_0_gram16_right.bind (run row26397Orientation.signs 8 0x61b565936340b1766394609496747642)) = box26397_0_gram18_run0 := by decide +kernel

private theorem box26397_0_gram18_run : box26397_0_gram16_right.bind (run row26397Orientation.signs 8 0x61b565936340b1766394609496747642) = box26397_0_gram18_run0 :=
  box26397_0_gram18_run0_eq

def box26397_0_gram18 : Tree 12 := .close 8 0x61b565936340b1766394609496747642
private theorem box26397_0_gram18_checked : box26397_0_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_0_gram18_run (by decide +kernel)

def box26397_0_gram16 : Tree 12 := .split 13 0x7130709490727096736490726394719460949674927476427042 2 4 (-129765416817439) box26397_0_gram17 box26397_0_gram18
private theorem box26397_0_gram16_checked : box26397_0_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box26397_0_gram16_run box26397_0_gram16_left_eq box26397_0_gram16_right_eq box26397_0_gram17_checked box26397_0_gram18_checked

def box26397_0_gram12 : Tree 12 := .split 3 0x906496747642 4 7 (-85065168438236) box26397_0_gram13 box26397_0_gram16
private theorem box26397_0_gram12_checked : box26397_0_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box26397_0_gram12_run box26397_0_gram12_left_eq box26397_0_gram12_right_eq box26397_0_gram13_checked box26397_0_gram16_checked

def box26397_0_gram10 : Tree 12 := .split 0 0x0 2 4 (-150647235075200) box26397_0_gram11 box26397_0_gram12
private theorem box26397_0_gram10_checked : box26397_0_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box26397_0_gram10_run box26397_0_gram10_left_eq box26397_0_gram10_right_eq box26397_0_gram11_checked box26397_0_gram12_checked

private theorem box26397_0_gram19_run : box26397_0_gram9_right.bind (run row26397Orientation.signs 0 0x0) = box26397_0_gram9_right :=
  run_from_zero row26397Orientation.signs 0 box26397_0_gram9_right

private def box26397_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram9_right 0 0 2 4 (-150640167917896) false).map Grid.toRows)
private def box26397_0_gram19_left : Option (Grid 12) := box26397_0_gram19_leftRows.map Grid.ofRows
private theorem box26397_0_gram19_left_eq : splitChild? row26397Orientation.signs box26397_0_gram9_right 0 0 2 4 (-150640167917896) false = box26397_0_gram19_left := by decide +kernel

private def box26397_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram9_right 0 0 2 4 (-150640167917896) true).map Grid.toRows)
private def box26397_0_gram19_right : Option (Grid 12) := box26397_0_gram19_rightRows.map Grid.ofRows
private theorem box26397_0_gram19_right_eq : splitChild? row26397Orientation.signs box26397_0_gram9_right 0 0 2 4 (-150640167917896) true = box26397_0_gram19_right := by decide +kernel

private def box26397_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram19_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_0_gram20_run0 : Option (Grid 12) := box26397_0_gram20_run0Rows.map Grid.ofRows
private theorem box26397_0_gram20_run0_eq : (box26397_0_gram19_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_0_gram20_run0 := by decide +kernel

private theorem box26397_0_gram20_run : box26397_0_gram19_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_0_gram20_run0 :=
  box26397_0_gram20_run0_eq

def box26397_0_gram20 : Tree 12 := .close 1 0x4120
private theorem box26397_0_gram20_checked : box26397_0_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram20_run (by decide +kernel)

private def box26397_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram19_right.bind (run row26397Orientation.signs 4 0xb9a5b043b4767642))).map Grid.toRows)
private def box26397_0_gram21_run0 : Option (Grid 12) := box26397_0_gram21_run0Rows.map Grid.ofRows
private theorem box26397_0_gram21_run0_eq : (box26397_0_gram19_right.bind (run row26397Orientation.signs 4 0xb9a5b043b4767642)) = box26397_0_gram21_run0 := by decide +kernel

private theorem box26397_0_gram21_run : box26397_0_gram19_right.bind (run row26397Orientation.signs 4 0xb9a5b043b4767642) = box26397_0_gram21_run0 :=
  box26397_0_gram21_run0_eq

private def box26397_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram21_run0 0 0 4 7 (-37428308195352) false).map Grid.toRows)
private def box26397_0_gram21_left : Option (Grid 12) := box26397_0_gram21_leftRows.map Grid.ofRows
private theorem box26397_0_gram21_left_eq : splitChild? row26397Orientation.signs box26397_0_gram21_run0 0 0 4 7 (-37428308195352) false = box26397_0_gram21_left := by decide +kernel

private def box26397_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram21_run0 0 0 4 7 (-37428308195352) true).map Grid.toRows)
private def box26397_0_gram21_right : Option (Grid 12) := box26397_0_gram21_rightRows.map Grid.ofRows
private theorem box26397_0_gram21_right_eq : splitChild? row26397Orientation.signs box26397_0_gram21_run0 0 0 4 7 (-37428308195352) true = box26397_0_gram21_right := by decide +kernel

private def box26397_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram21_left.bind (run row26397Orientation.signs 22 0xb094b974b9a3ba93ba83ba53b0439072b340b9a5b39570b4b074b964ba83b043b340b47696749274b0747642))).map Grid.toRows)
private def box26397_0_gram22_run0 : Option (Grid 12) := box26397_0_gram22_run0Rows.map Grid.ofRows
private theorem box26397_0_gram22_run0_eq : (box26397_0_gram21_left.bind (run row26397Orientation.signs 22 0xb094b974b9a3ba93ba83ba53b0439072b340b9a5b39570b4b074b964ba83b043b340b47696749274b0747642)) = box26397_0_gram22_run0 := by decide +kernel

private theorem box26397_0_gram22_run : box26397_0_gram21_left.bind (run row26397Orientation.signs 22 0xb094b974b9a3ba93ba83ba53b0439072b340b9a5b39570b4b074b964ba83b043b340b47696749274b0747642) = box26397_0_gram22_run0 :=
  box26397_0_gram22_run0_eq

def box26397_0_gram22 : Tree 12 := .close 22 0xb094b974b9a3ba93ba83ba53b0439072b340b9a5b39570b4b074b964ba83b043b340b47696749274b0747642
private theorem box26397_0_gram22_checked : box26397_0_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram22_run (by decide +kernel)

private def box26397_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram21_right.bind (run row26397Orientation.signs 15 0xb094b953b043b3a8b9a5b964ba5390729642b340b47670b49274b0747642))).map Grid.toRows)
private def box26397_0_gram23_run0 : Option (Grid 12) := box26397_0_gram23_run0Rows.map Grid.ofRows
private theorem box26397_0_gram23_run0_eq : (box26397_0_gram21_right.bind (run row26397Orientation.signs 15 0xb094b953b043b3a8b9a5b964ba5390729642b340b47670b49274b0747642)) = box26397_0_gram23_run0 := by decide +kernel

private theorem box26397_0_gram23_run : box26397_0_gram21_right.bind (run row26397Orientation.signs 15 0xb094b953b043b3a8b9a5b964ba5390729642b340b47670b49274b0747642) = box26397_0_gram23_run0 :=
  box26397_0_gram23_run0_eq

def box26397_0_gram23 : Tree 12 := .close 15 0xb094b953b043b3a8b9a5b964ba5390729642b340b47670b49274b0747642
private theorem box26397_0_gram23_checked : box26397_0_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box26397_0_gram23_run (by decide +kernel)

def box26397_0_gram21 : Tree 12 := .split 4 0xb9a5b043b4767642 4 7 (-37428308195352) box26397_0_gram22 box26397_0_gram23
private theorem box26397_0_gram21_checked : box26397_0_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box26397_0_gram21_run box26397_0_gram21_left_eq box26397_0_gram21_right_eq box26397_0_gram22_checked box26397_0_gram23_checked

def box26397_0_gram19 : Tree 12 := .split 0 0x0 2 4 (-150640167917896) box26397_0_gram20 box26397_0_gram21
private theorem box26397_0_gram19_checked : box26397_0_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box26397_0_gram19_run box26397_0_gram19_left_eq box26397_0_gram19_right_eq box26397_0_gram20_checked box26397_0_gram21_checked

def box26397_0_gram9 : Tree 12 := .split 0 0x0 4 7 (-61246738316794) box26397_0_gram10 box26397_0_gram19
private theorem box26397_0_gram9_checked : box26397_0_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_0_gram9_run box26397_0_gram9_left_eq box26397_0_gram9_right_eq box26397_0_gram10_checked box26397_0_gram19_checked

def box26397_0_gram1 : Tree 12 := .split 2 0x32402140 4 7 (-108883598559678) box26397_0_gram2 box26397_0_gram9
private theorem box26397_0_gram1_checked : box26397_0_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_0_gram1_run box26397_0_gram1_left_eq box26397_0_gram1_right_eq box26397_0_gram2_checked box26397_0_gram9_checked

private theorem box26397_0_gram24_run : box26397_0_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_0_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_0_gram0_right

private def box26397_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram0_right 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box26397_0_gram24_left : Option (Grid 12) := box26397_0_gram24_leftRows.map Grid.ofRows
private theorem box26397_0_gram24_left_eq : splitChild? row26397Orientation.signs box26397_0_gram0_right 0 0 4 7 (-108883598559678) false = box26397_0_gram24_left := by decide +kernel

private def box26397_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram0_right 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box26397_0_gram24_right : Option (Grid 12) := box26397_0_gram24_rightRows.map Grid.ofRows
private theorem box26397_0_gram24_right_eq : splitChild? row26397Orientation.signs box26397_0_gram0_right 0 0 4 7 (-108883598559678) true = box26397_0_gram24_right := by decide +kernel

private theorem box26397_0_gram25_run : box26397_0_gram24_left.bind (run row26397Orientation.signs 0 0x0) = box26397_0_gram24_left :=
  run_from_zero row26397Orientation.signs 0 box26397_0_gram24_left

private def box26397_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram24_left 0 0 2 4 (-61246738316794) false).map Grid.toRows)
private def box26397_0_gram25_left : Option (Grid 12) := box26397_0_gram25_leftRows.map Grid.ofRows
private theorem box26397_0_gram25_left_eq : splitChild? row26397Orientation.signs box26397_0_gram24_left 0 0 2 4 (-61246738316794) false = box26397_0_gram25_left := by decide +kernel

private def box26397_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram24_left 0 0 2 4 (-61246738316794) true).map Grid.toRows)
private def box26397_0_gram25_right : Option (Grid 12) := box26397_0_gram25_rightRows.map Grid.ofRows
private theorem box26397_0_gram25_right_eq : splitChild? row26397Orientation.signs box26397_0_gram24_left 0 0 2 4 (-61246738316794) true = box26397_0_gram25_right := by decide +kernel

private theorem box26397_0_gram26_run : box26397_0_gram25_left.bind (run row26397Orientation.signs 0 0x0) = box26397_0_gram25_left :=
  run_from_zero row26397Orientation.signs 0 box26397_0_gram25_left

private def box26397_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram25_left 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box26397_0_gram26_left : Option (Grid 12) := box26397_0_gram26_leftRows.map Grid.ofRows
private theorem box26397_0_gram26_left_eq : splitChild? row26397Orientation.signs box26397_0_gram25_left 0 0 4 7 (-156520458802562) false = box26397_0_gram26_left := by decide +kernel

private def box26397_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram25_left 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box26397_0_gram26_right : Option (Grid 12) := box26397_0_gram26_rightRows.map Grid.ofRows
private theorem box26397_0_gram26_right_eq : splitChild? row26397Orientation.signs box26397_0_gram25_left 0 0 4 7 (-156520458802562) true = box26397_0_gram26_right := by decide +kernel

private def box26397_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram26_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_0_gram27_run0 : Option (Grid 12) := box26397_0_gram27_run0Rows.map Grid.ofRows
private theorem box26397_0_gram27_run0_eq : (box26397_0_gram26_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_0_gram27_run0 := by decide +kernel

private theorem box26397_0_gram27_run : box26397_0_gram26_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_0_gram27_run0 :=
  box26397_0_gram27_run0_eq

def box26397_0_gram27 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_0_gram27_checked : box26397_0_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram27_run (by decide +kernel)

private def box26397_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram26_right.bind (run row26397Orientation.signs 3 0x529332109274))).map Grid.toRows)
private def box26397_0_gram28_run0 : Option (Grid 12) := box26397_0_gram28_run0Rows.map Grid.ofRows
private theorem box26397_0_gram28_run0_eq : (box26397_0_gram26_right.bind (run row26397Orientation.signs 3 0x529332109274)) = box26397_0_gram28_run0 := by decide +kernel

private theorem box26397_0_gram28_run : box26397_0_gram26_right.bind (run row26397Orientation.signs 3 0x529332109274) = box26397_0_gram28_run0 :=
  box26397_0_gram28_run0_eq

private def box26397_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram28_run0 0 0 2 4 (-85065168438236) false).map Grid.toRows)
private def box26397_0_gram28_left : Option (Grid 12) := box26397_0_gram28_leftRows.map Grid.ofRows
private theorem box26397_0_gram28_left_eq : splitChild? row26397Orientation.signs box26397_0_gram28_run0 0 0 2 4 (-85065168438236) false = box26397_0_gram28_left := by decide +kernel

private def box26397_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram28_run0 0 0 2 4 (-85065168438236) true).map Grid.toRows)
private def box26397_0_gram28_right : Option (Grid 12) := box26397_0_gram28_rightRows.map Grid.ofRows
private theorem box26397_0_gram28_right_eq : splitChild? row26397Orientation.signs box26397_0_gram28_run0 0 0 2 4 (-85065168438236) true = box26397_0_gram28_right := by decide +kernel

private def box26397_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram28_left.bind (run row26397Orientation.signs 14 0x729492a3a293a2533240321021949164a29352939253967476423240))).map Grid.toRows)
private def box26397_0_gram29_run0 : Option (Grid 12) := box26397_0_gram29_run0Rows.map Grid.ofRows
private theorem box26397_0_gram29_run0_eq : (box26397_0_gram28_left.bind (run row26397Orientation.signs 14 0x729492a3a293a2533240321021949164a29352939253967476423240)) = box26397_0_gram29_run0 := by decide +kernel

private theorem box26397_0_gram29_run : box26397_0_gram28_left.bind (run row26397Orientation.signs 14 0x729492a3a293a2533240321021949164a29352939253967476423240) = box26397_0_gram29_run0 :=
  box26397_0_gram29_run0_eq

def box26397_0_gram29 : Tree 12 := .close 14 0x729492a3a293a2533240321021949164a29352939253967476423240
private theorem box26397_0_gram29_checked : box26397_0_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram29_run (by decide +kernel)

private def box26397_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram28_right.bind (run row26397Orientation.signs 6 0x325132412140213032959274))).map Grid.toRows)
private def box26397_0_gram30_run0 : Option (Grid 12) := box26397_0_gram30_run0Rows.map Grid.ofRows
private theorem box26397_0_gram30_run0_eq : (box26397_0_gram28_right.bind (run row26397Orientation.signs 6 0x325132412140213032959274)) = box26397_0_gram30_run0 := by decide +kernel

private theorem box26397_0_gram30_run : box26397_0_gram28_right.bind (run row26397Orientation.signs 6 0x325132412140213032959274) = box26397_0_gram30_run0 :=
  box26397_0_gram30_run0_eq

def box26397_0_gram30 : Tree 12 := .close 6 0x325132412140213032959274
private theorem box26397_0_gram30_checked : box26397_0_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box26397_0_gram30_run (by decide +kernel)

def box26397_0_gram28 : Tree 12 := .split 3 0x529332109274 2 4 (-85065168438236) box26397_0_gram29 box26397_0_gram30
private theorem box26397_0_gram28_checked : box26397_0_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_0_gram28_run box26397_0_gram28_left_eq box26397_0_gram28_right_eq box26397_0_gram29_checked box26397_0_gram30_checked

def box26397_0_gram26 : Tree 12 := .split 0 0x0 4 7 (-156520458802562) box26397_0_gram27 box26397_0_gram28
private theorem box26397_0_gram26_checked : box26397_0_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram25_left = true :=
  Tree.checkToFrom_split_eq box26397_0_gram26_run box26397_0_gram26_left_eq box26397_0_gram26_right_eq box26397_0_gram27_checked box26397_0_gram28_checked

private def box26397_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram25_right.bind (run row26397Orientation.signs 3 0x321032412140))).map Grid.toRows)
private def box26397_0_gram31_run0 : Option (Grid 12) := box26397_0_gram31_run0Rows.map Grid.ofRows
private theorem box26397_0_gram31_run0_eq : (box26397_0_gram25_right.bind (run row26397Orientation.signs 3 0x321032412140)) = box26397_0_gram31_run0 := by decide +kernel

private theorem box26397_0_gram31_run : box26397_0_gram25_right.bind (run row26397Orientation.signs 3 0x321032412140) = box26397_0_gram31_run0 :=
  box26397_0_gram31_run0_eq

def box26397_0_gram31 : Tree 12 := .close 3 0x321032412140
private theorem box26397_0_gram31_checked : box26397_0_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box26397_0_gram31_run (by decide +kernel)

def box26397_0_gram25 : Tree 12 := .split 0 0x0 2 4 (-61246738316794) box26397_0_gram26 box26397_0_gram31
private theorem box26397_0_gram25_checked : box26397_0_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box26397_0_gram25_run box26397_0_gram25_left_eq box26397_0_gram25_right_eq box26397_0_gram26_checked box26397_0_gram31_checked

private theorem box26397_0_gram32_run : box26397_0_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_0_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_0_gram24_right

private def box26397_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram24_right 0 0 2 4 (-61246738316794) false).map Grid.toRows)
private def box26397_0_gram32_left : Option (Grid 12) := box26397_0_gram32_leftRows.map Grid.ofRows
private theorem box26397_0_gram32_left_eq : splitChild? row26397Orientation.signs box26397_0_gram24_right 0 0 2 4 (-61246738316794) false = box26397_0_gram32_left := by decide +kernel

private def box26397_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram24_right 0 0 2 4 (-61246738316794) true).map Grid.toRows)
private def box26397_0_gram32_right : Option (Grid 12) := box26397_0_gram32_rightRows.map Grid.ofRows
private theorem box26397_0_gram32_right_eq : splitChild? row26397Orientation.signs box26397_0_gram24_right 0 0 2 4 (-61246738316794) true = box26397_0_gram32_right := by decide +kernel

private theorem box26397_0_gram33_run : box26397_0_gram32_left.bind (run row26397Orientation.signs 0 0x0) = box26397_0_gram32_left :=
  run_from_zero row26397Orientation.signs 0 box26397_0_gram32_left

private def box26397_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram32_left 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box26397_0_gram33_left : Option (Grid 12) := box26397_0_gram33_leftRows.map Grid.ofRows
private theorem box26397_0_gram33_left_eq : splitChild? row26397Orientation.signs box26397_0_gram32_left 0 0 4 7 (-61246738316794) false = box26397_0_gram33_left := by decide +kernel

private def box26397_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram32_left 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box26397_0_gram33_right : Option (Grid 12) := box26397_0_gram33_rightRows.map Grid.ofRows
private theorem box26397_0_gram33_right_eq : splitChild? row26397Orientation.signs box26397_0_gram32_left 0 0 4 7 (-61246738316794) true = box26397_0_gram33_right := by decide +kernel

private def box26397_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram33_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_0_gram34_run0 : Option (Grid 12) := box26397_0_gram34_run0Rows.map Grid.ofRows
private theorem box26397_0_gram34_run0_eq : (box26397_0_gram33_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_0_gram34_run0 := by decide +kernel

private theorem box26397_0_gram34_run : box26397_0_gram33_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_0_gram34_run0 :=
  box26397_0_gram34_run0_eq

private def box26397_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram34_run0 0 0 2 4 (-85065168438236) false).map Grid.toRows)
private def box26397_0_gram34_left : Option (Grid 12) := box26397_0_gram34_leftRows.map Grid.ofRows
private theorem box26397_0_gram34_left_eq : splitChild? row26397Orientation.signs box26397_0_gram34_run0 0 0 2 4 (-85065168438236) false = box26397_0_gram34_left := by decide +kernel

private def box26397_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram34_run0 0 0 2 4 (-85065168438236) true).map Grid.toRows)
private def box26397_0_gram34_right : Option (Grid 12) := box26397_0_gram34_rightRows.map Grid.ofRows
private theorem box26397_0_gram34_right_eq : splitChild? row26397Orientation.signs box26397_0_gram34_run0 0 0 2 4 (-85065168438236) true = box26397_0_gram34_right := by decide +kernel

private def box26397_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram34_left.bind (run row26397Orientation.signs 8 0x70626094906490429674927476422140))).map Grid.toRows)
private def box26397_0_gram35_run0 : Option (Grid 12) := box26397_0_gram35_run0Rows.map Grid.ofRows
private theorem box26397_0_gram35_run0_eq : (box26397_0_gram34_left.bind (run row26397Orientation.signs 8 0x70626094906490429674927476422140)) = box26397_0_gram35_run0 := by decide +kernel

private theorem box26397_0_gram35_run : box26397_0_gram34_left.bind (run row26397Orientation.signs 8 0x70626094906490429674927476422140) = box26397_0_gram35_run0 :=
  box26397_0_gram35_run0_eq

private def box26397_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram35_run0 0 0 4 7 (-85065168438236) false).map Grid.toRows)
private def box26397_0_gram35_left : Option (Grid 12) := box26397_0_gram35_leftRows.map Grid.ofRows
private theorem box26397_0_gram35_left_eq : splitChild? row26397Orientation.signs box26397_0_gram35_run0 0 0 4 7 (-85065168438236) false = box26397_0_gram35_left := by decide +kernel

private def box26397_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram35_run0 0 0 4 7 (-85065168438236) true).map Grid.toRows)
private def box26397_0_gram35_right : Option (Grid 12) := box26397_0_gram35_rightRows.map Grid.ofRows
private theorem box26397_0_gram35_right_eq : splitChild? row26397Orientation.signs box26397_0_gram35_run0 0 0 4 7 (-85065168438236) true = box26397_0_gram35_right := by decide +kernel

private def box26397_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram35_left.bind (run row26397Orientation.signs 13 0x3210329521949274916452937420321070966094967492747642))).map Grid.toRows)
private def box26397_0_gram36_run0 : Option (Grid 12) := box26397_0_gram36_run0Rows.map Grid.ofRows
private theorem box26397_0_gram36_run0_eq : (box26397_0_gram35_left.bind (run row26397Orientation.signs 13 0x3210329521949274916452937420321070966094967492747642)) = box26397_0_gram36_run0 := by decide +kernel

private theorem box26397_0_gram36_run : box26397_0_gram35_left.bind (run row26397Orientation.signs 13 0x3210329521949274916452937420321070966094967492747642) = box26397_0_gram36_run0 :=
  box26397_0_gram36_run0_eq

def box26397_0_gram36 : Tree 12 := .close 13 0x3210329521949274916452937420321070966094967492747642
private theorem box26397_0_gram36_checked : box26397_0_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram36_run (by decide +kernel)

private def box26397_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram35_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_0_gram37_run0 : Option (Grid 12) := box26397_0_gram37_run0Rows.map Grid.ofRows
private theorem box26397_0_gram37_run0_eq : (box26397_0_gram35_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_0_gram37_run0 := by decide +kernel

private theorem box26397_0_gram37_run : box26397_0_gram35_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_0_gram37_run0 :=
  box26397_0_gram37_run0_eq

def box26397_0_gram37 : Tree 12 := .close 3 0x907490727042
private theorem box26397_0_gram37_checked : box26397_0_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box26397_0_gram37_run (by decide +kernel)

def box26397_0_gram35 : Tree 12 := .split 8 0x70626094906490429674927476422140 4 7 (-85065168438236) box26397_0_gram36 box26397_0_gram37
private theorem box26397_0_gram35_checked : box26397_0_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box26397_0_gram35_run box26397_0_gram35_left_eq box26397_0_gram35_right_eq box26397_0_gram36_checked box26397_0_gram37_checked

private def box26397_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram34_right.bind (run row26397Orientation.signs 3 0x709490727042))).map Grid.toRows)
private def box26397_0_gram38_run0 : Option (Grid 12) := box26397_0_gram38_run0Rows.map Grid.ofRows
private theorem box26397_0_gram38_run0_eq : (box26397_0_gram34_right.bind (run row26397Orientation.signs 3 0x709490727042)) = box26397_0_gram38_run0 := by decide +kernel

private theorem box26397_0_gram38_run : box26397_0_gram34_right.bind (run row26397Orientation.signs 3 0x709490727042) = box26397_0_gram38_run0 :=
  box26397_0_gram38_run0_eq

def box26397_0_gram38 : Tree 12 := .close 3 0x709490727042
private theorem box26397_0_gram38_checked : box26397_0_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box26397_0_gram38_run (by decide +kernel)

def box26397_0_gram34 : Tree 12 := .split 1 0x9274 2 4 (-85065168438236) box26397_0_gram35 box26397_0_gram38
private theorem box26397_0_gram34_checked : box26397_0_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box26397_0_gram34_run box26397_0_gram34_left_eq box26397_0_gram34_right_eq box26397_0_gram35_checked box26397_0_gram38_checked

private def box26397_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram33_right.bind (run row26397Orientation.signs 4 0xb165607476427042))).map Grid.toRows)
private def box26397_0_gram39_run0 : Option (Grid 12) := box26397_0_gram39_run0Rows.map Grid.ofRows
private theorem box26397_0_gram39_run0_eq : (box26397_0_gram33_right.bind (run row26397Orientation.signs 4 0xb165607476427042)) = box26397_0_gram39_run0 := by decide +kernel

private theorem box26397_0_gram39_run : box26397_0_gram33_right.bind (run row26397Orientation.signs 4 0xb165607476427042) = box26397_0_gram39_run0 :=
  box26397_0_gram39_run0_eq

private def box26397_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram39_run0 0 0 2 4 (-85065168438236) false).map Grid.toRows)
private def box26397_0_gram39_left : Option (Grid 12) := box26397_0_gram39_leftRows.map Grid.ofRows
private theorem box26397_0_gram39_left_eq : splitChild? row26397Orientation.signs box26397_0_gram39_run0 0 0 2 4 (-85065168438236) false = box26397_0_gram39_left := by decide +kernel

private def box26397_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_0_gram39_run0 0 0 2 4 (-85065168438236) true).map Grid.toRows)
private def box26397_0_gram39_right : Option (Grid 12) := box26397_0_gram39_rightRows.map Grid.ofRows
private theorem box26397_0_gram39_right_eq : splitChild? row26397Orientation.signs box26397_0_gram39_run0 0 0 2 4 (-85065168438236) true = box26397_0_gram39_right := by decide +kernel

private def box26397_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram39_left.bind (run row26397Orientation.signs 8 0xba83ba53b340b476b076b07476426042))).map Grid.toRows)
private def box26397_0_gram40_run0 : Option (Grid 12) := box26397_0_gram40_run0Rows.map Grid.ofRows
private theorem box26397_0_gram40_run0_eq : (box26397_0_gram39_left.bind (run row26397Orientation.signs 8 0xba83ba53b340b476b076b07476426042)) = box26397_0_gram40_run0 := by decide +kernel

private theorem box26397_0_gram40_run : box26397_0_gram39_left.bind (run row26397Orientation.signs 8 0xba83ba53b340b476b076b07476426042) = box26397_0_gram40_run0 :=
  box26397_0_gram40_run0_eq

def box26397_0_gram40 : Tree 12 := .close 8 0xba83ba53b340b476b076b07476426042
private theorem box26397_0_gram40_checked : box26397_0_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box26397_0_gram40_run (by decide +kernel)

private def box26397_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram39_right.bind (run row26397Orientation.signs 22 0xb963b9539653b943b47265b1b981b261b470b1602160b34063406120b21060b7b476b076b074764270426042))).map Grid.toRows)
private def box26397_0_gram41_run0 : Option (Grid 12) := box26397_0_gram41_run0Rows.map Grid.ofRows
private theorem box26397_0_gram41_run0_eq : (box26397_0_gram39_right.bind (run row26397Orientation.signs 22 0xb963b9539653b943b47265b1b981b261b470b1602160b34063406120b21060b7b476b076b074764270426042)) = box26397_0_gram41_run0 := by decide +kernel

private theorem box26397_0_gram41_run : box26397_0_gram39_right.bind (run row26397Orientation.signs 22 0xb963b9539653b943b47265b1b981b261b470b1602160b34063406120b21060b7b476b076b074764270426042) = box26397_0_gram41_run0 :=
  box26397_0_gram41_run0_eq

def box26397_0_gram41 : Tree 12 := .close 22 0xb963b9539653b943b47265b1b981b261b470b1602160b34063406120b21060b7b476b076b074764270426042
private theorem box26397_0_gram41_checked : box26397_0_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box26397_0_gram41_run (by decide +kernel)

def box26397_0_gram39 : Tree 12 := .split 4 0xb165607476427042 2 4 (-85065168438236) box26397_0_gram40 box26397_0_gram41
private theorem box26397_0_gram39_checked : box26397_0_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram33_right = true :=
  Tree.checkToFrom_split_eq box26397_0_gram39_run box26397_0_gram39_left_eq box26397_0_gram39_right_eq box26397_0_gram40_checked box26397_0_gram41_checked

def box26397_0_gram33 : Tree 12 := .split 0 0x0 4 7 (-61246738316794) box26397_0_gram34 box26397_0_gram39
private theorem box26397_0_gram33_checked : box26397_0_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram32_left = true :=
  Tree.checkToFrom_split_eq box26397_0_gram33_run box26397_0_gram33_left_eq box26397_0_gram33_right_eq box26397_0_gram34_checked box26397_0_gram39_checked

private def box26397_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_0_gram32_right.bind (run row26397Orientation.signs 3 0x321032412140))).map Grid.toRows)
private def box26397_0_gram42_run0 : Option (Grid 12) := box26397_0_gram42_run0Rows.map Grid.ofRows
private theorem box26397_0_gram42_run0_eq : (box26397_0_gram32_right.bind (run row26397Orientation.signs 3 0x321032412140)) = box26397_0_gram42_run0 := by decide +kernel

private theorem box26397_0_gram42_run : box26397_0_gram32_right.bind (run row26397Orientation.signs 3 0x321032412140) = box26397_0_gram42_run0 :=
  box26397_0_gram42_run0_eq

def box26397_0_gram42 : Tree 12 := .close 3 0x321032412140
private theorem box26397_0_gram42_checked : box26397_0_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box26397_0_gram42_run (by decide +kernel)

def box26397_0_gram32 : Tree 12 := .split 0 0x0 2 4 (-61246738316794) box26397_0_gram33 box26397_0_gram42
private theorem box26397_0_gram32_checked : box26397_0_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_0_gram32_run box26397_0_gram32_left_eq box26397_0_gram32_right_eq box26397_0_gram33_checked box26397_0_gram42_checked

def box26397_0_gram24 : Tree 12 := .split 0 0x0 4 7 (-108883598559678) box26397_0_gram25 box26397_0_gram32
private theorem box26397_0_gram24_checked : box26397_0_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_0_gram24_run box26397_0_gram24_left_eq box26397_0_gram24_right_eq box26397_0_gram25_checked box26397_0_gram32_checked

def box26397_0_gram0 : Tree 12 := .split 6 0x216095a390435261b0616031 2 4 (-108883598559678) box26397_0_gram1 box26397_0_gram24
private theorem box26397_0_gram0_checked : box26397_0_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_0_start = true :=
  Tree.checkToFrom_split_eq box26397_0_gram0_run box26397_0_gram0_left_eq box26397_0_gram0_right_eq box26397_0_gram1_checked box26397_0_gram24_checked

def box26397_0 : CoherenceTree 12 := .box box26397_0_gram0

theorem box26397_0_checked : box26397_0.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box26397_0_gram0)
    box26397_0_start_eq box26397_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
