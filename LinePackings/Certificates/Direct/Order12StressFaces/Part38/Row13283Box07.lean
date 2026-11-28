module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box13283_7_start : Option (Grid 12) := box13283_7_startRows.map Grid.ofRows
private theorem box13283_7_start_eq : (some (angleStart row13283Pattern row13283Cuts (206373934487043, 206743370393976))) = box13283_7_start := by decide +kernel

private def box13283_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_start.bind (run row13283Orientation.signs 18 0x61205062605221303210506260522130321050622130321040312130321043a542859582))).map Grid.toRows)
private def box13283_7_gram0_run0 : Option (Grid 12) := box13283_7_gram0_run0Rows.map Grid.ofRows
private theorem box13283_7_gram0_run0_eq : (box13283_7_start.bind (run row13283Orientation.signs 18 0x61205062605221303210506260522130321050622130321040312130321043a542859582)) = box13283_7_gram0_run0 := by decide +kernel

private theorem box13283_7_gram0_run : box13283_7_start.bind (run row13283Orientation.signs 18 0x61205062605221303210506260522130321050622130321040312130321043a542859582) = box13283_7_gram0_run0 :=
  box13283_7_gram0_run0_eq

private def box13283_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram0_run0 0 0 4 5 (113944985933378) false).map Grid.toRows)
private def box13283_7_gram0_left : Option (Grid 12) := box13283_7_gram0_leftRows.map Grid.ofRows
private theorem box13283_7_gram0_left_eq : splitChild? row13283Orientation.signs box13283_7_gram0_run0 0 0 4 5 (113944985933378) false = box13283_7_gram0_left := by decide +kernel

private def box13283_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram0_run0 0 0 4 5 (113944985933378) true).map Grid.toRows)
private def box13283_7_gram0_right : Option (Grid 12) := box13283_7_gram0_rightRows.map Grid.ofRows
private theorem box13283_7_gram0_right_eq : splitChild? row13283Orientation.signs box13283_7_gram0_run0 0 0 4 5 (113944985933378) true = box13283_7_gram0_right := by decide +kernel

private theorem box13283_7_gram1_run : box13283_7_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_7_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_7_gram0_left

private def box13283_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram0_left 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box13283_7_gram1_left : Option (Grid 12) := box13283_7_gram1_leftRows.map Grid.ofRows
private theorem box13283_7_gram1_left_eq : splitChild? row13283Orientation.signs box13283_7_gram0_left 0 0 4 6 (-113944985933378) false = box13283_7_gram1_left := by decide +kernel

private def box13283_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram0_left 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box13283_7_gram1_right : Option (Grid 12) := box13283_7_gram1_rightRows.map Grid.ofRows
private theorem box13283_7_gram1_right_eq : splitChild? row13283Orientation.signs box13283_7_gram0_left 0 0 4 6 (-113944985933378) true = box13283_7_gram1_right := by decide +kernel

private def box13283_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_7_gram2_run0 : Option (Grid 12) := box13283_7_gram2_run0Rows.map Grid.ofRows
private theorem box13283_7_gram2_run0_eq : (box13283_7_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_7_gram2_run0 := by decide +kernel

private theorem box13283_7_gram2_run : box13283_7_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_7_gram2_run0 :=
  box13283_7_gram2_run0_eq

private def box13283_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram2_run0 0 0 4 5 (67545793703079) false).map Grid.toRows)
private def box13283_7_gram2_left : Option (Grid 12) := box13283_7_gram2_leftRows.map Grid.ofRows
private theorem box13283_7_gram2_left_eq : splitChild? row13283Orientation.signs box13283_7_gram2_run0 0 0 4 5 (67545793703079) false = box13283_7_gram2_left := by decide +kernel

private def box13283_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram2_run0 0 0 4 5 (67545793703079) true).map Grid.toRows)
private def box13283_7_gram2_right : Option (Grid 12) := box13283_7_gram2_rightRows.map Grid.ofRows
private theorem box13283_7_gram2_right_eq : splitChild? row13283Orientation.signs box13283_7_gram2_run0 0 0 4 5 (67545793703079) true = box13283_7_gram2_right := by decide +kernel

private theorem box13283_7_gram3_run : box13283_7_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_7_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_7_gram2_left

private def box13283_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram2_left 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box13283_7_gram3_left : Option (Grid 12) := box13283_7_gram3_leftRows.map Grid.ofRows
private theorem box13283_7_gram3_left_eq : splitChild? row13283Orientation.signs box13283_7_gram2_left 0 0 4 6 (-160344178163677) false = box13283_7_gram3_left := by decide +kernel

private def box13283_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram2_left 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box13283_7_gram3_right : Option (Grid 12) := box13283_7_gram3_rightRows.map Grid.ofRows
private theorem box13283_7_gram3_right_eq : splitChild? row13283Orientation.signs box13283_7_gram2_left 0 0 4 6 (-160344178163677) true = box13283_7_gram3_right := by decide +kernel

private def box13283_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram3_left.bind (run row13283Orientation.signs 29 0x506260526098806586945084849290625062605290414031428042858265869450848492408243714031428043a774b68496426591a4a9648654))).map Grid.toRows)
private def box13283_7_gram4_run0 : Option (Grid 12) := box13283_7_gram4_run0Rows.map Grid.ofRows
private theorem box13283_7_gram4_run0_eq : (box13283_7_gram3_left.bind (run row13283Orientation.signs 29 0x506260526098806586945084849290625062605290414031428042858265869450848492408243714031428043a774b68496426591a4a9648654)) = box13283_7_gram4_run0 := by decide +kernel

private theorem box13283_7_gram4_run : box13283_7_gram3_left.bind (run row13283Orientation.signs 29 0x506260526098806586945084849290625062605290414031428042858265869450848492408243714031428043a774b68496426591a4a9648654) = box13283_7_gram4_run0 :=
  box13283_7_gram4_run0_eq

def box13283_7_gram4 : Tree 12 := .close 29 0x506260526098806586945084849290625062605290414031428042858265869450848492408243714031428043a774b68496426591a4a9648654
private theorem box13283_7_gram4_checked : box13283_7_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_7_gram4_run (by decide +kernel)

private theorem box13283_7_gram5_run : box13283_7_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_7_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_7_gram3_right

private def box13283_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram3_right 0 0 4 5 (44346197587929) false).map Grid.toRows)
private def box13283_7_gram5_left : Option (Grid 12) := box13283_7_gram5_leftRows.map Grid.ofRows
private theorem box13283_7_gram5_left_eq : splitChild? row13283Orientation.signs box13283_7_gram3_right 0 0 4 5 (44346197587929) false = box13283_7_gram5_left := by decide +kernel

private def box13283_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram3_right 0 0 4 5 (44346197587929) true).map Grid.toRows)
private def box13283_7_gram5_right : Option (Grid 12) := box13283_7_gram5_rightRows.map Grid.ofRows
private theorem box13283_7_gram5_right_eq : splitChild? row13283Orientation.signs box13283_7_gram3_right 0 0 4 5 (44346197587929) true = box13283_7_gram5_right := by decide +kernel

private theorem box13283_7_gram6_run : box13283_7_gram5_left.bind (run row13283Orientation.signs 0 0x0) = box13283_7_gram5_left :=
  run_from_zero row13283Orientation.signs 0 box13283_7_gram5_left

private def box13283_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram5_left 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box13283_7_gram6_left : Option (Grid 12) := box13283_7_gram6_leftRows.map Grid.ofRows
private theorem box13283_7_gram6_left_eq : splitChild? row13283Orientation.signs box13283_7_gram5_left 0 0 4 6 (-137144582048528) false = box13283_7_gram6_left := by decide +kernel

private def box13283_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram5_left 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box13283_7_gram6_right : Option (Grid 12) := box13283_7_gram6_rightRows.map Grid.ofRows
private theorem box13283_7_gram6_right_eq : splitChild? row13283Orientation.signs box13283_7_gram5_left 0 0 4 6 (-137144582048528) true = box13283_7_gram6_right := by decide +kernel

private def box13283_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram6_left.bind (run row13283Orientation.signs 32 0x40a6a09690a54085a0945084a0548054849250924082a062906250626052904140314280431042a65084a2548492408242a68496a296426595a491a4a9648654))).map Grid.toRows)
private def box13283_7_gram7_run0 : Option (Grid 12) := box13283_7_gram7_run0Rows.map Grid.ofRows
private theorem box13283_7_gram7_run0_eq : (box13283_7_gram6_left.bind (run row13283Orientation.signs 32 0x40a6a09690a54085a0945084a0548054849250924082a062906250626052904140314280431042a65084a2548492408242a68496a296426595a491a4a9648654)) = box13283_7_gram7_run0 := by decide +kernel

private theorem box13283_7_gram7_run : box13283_7_gram6_left.bind (run row13283Orientation.signs 32 0x40a6a09690a54085a0945084a0548054849250924082a062906250626052904140314280431042a65084a2548492408242a68496a296426595a491a4a9648654) = box13283_7_gram7_run0 :=
  box13283_7_gram7_run0_eq

def box13283_7_gram7 : Tree 12 := .close 32 0x40a6a09690a54085a0945084a0548054849250924082a062906250626052904140314280431042a65084a2548492408242a68496a296426595a491a4a9648654
private theorem box13283_7_gram7_checked : box13283_7_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_7_gram7_run (by decide +kernel)

private def box13283_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram6_right.bind (run row13283Orientation.signs 13 0x84204298849682658694865484928420426542a68496a296a964))).map Grid.toRows)
private def box13283_7_gram8_run0 : Option (Grid 12) := box13283_7_gram8_run0Rows.map Grid.ofRows
private theorem box13283_7_gram8_run0_eq : (box13283_7_gram6_right.bind (run row13283Orientation.signs 13 0x84204298849682658694865484928420426542a68496a296a964)) = box13283_7_gram8_run0 := by decide +kernel

private theorem box13283_7_gram8_run : box13283_7_gram6_right.bind (run row13283Orientation.signs 13 0x84204298849682658694865484928420426542a68496a296a964) = box13283_7_gram8_run0 :=
  box13283_7_gram8_run0_eq

def box13283_7_gram8 : Tree 12 := .close 13 0x84204298849682658694865484928420426542a68496a296a964
private theorem box13283_7_gram8_checked : box13283_7_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box13283_7_gram8_run (by decide +kernel)

def box13283_7_gram6 : Tree 12 := .split 0 0x0 4 6 (-137144582048528) box13283_7_gram7 box13283_7_gram8
private theorem box13283_7_gram6_checked : box13283_7_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_7_gram6_run box13283_7_gram6_left_eq box13283_7_gram6_right_eq box13283_7_gram7_checked box13283_7_gram8_checked

private def box13283_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654))).map Grid.toRows)
private def box13283_7_gram9_run0 : Option (Grid 12) := box13283_7_gram9_run0Rows.map Grid.ofRows
private theorem box13283_7_gram9_run0_eq : (box13283_7_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654)) = box13283_7_gram9_run0 := by decide +kernel

private theorem box13283_7_gram9_run : box13283_7_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654) = box13283_7_gram9_run0 :=
  box13283_7_gram9_run0_eq

private def box13283_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram9_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box13283_7_gram9_left : Option (Grid 12) := box13283_7_gram9_leftRows.map Grid.ofRows
private theorem box13283_7_gram9_left_eq : splitChild? row13283Orientation.signs box13283_7_gram9_run0 0 0 4 6 (-137144582048528) false = box13283_7_gram9_left := by decide +kernel

private def box13283_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram9_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box13283_7_gram9_right : Option (Grid 12) := box13283_7_gram9_rightRows.map Grid.ofRows
private theorem box13283_7_gram9_right_eq : splitChild? row13283Orientation.signs box13283_7_gram9_run0 0 0 4 6 (-137144582048528) true = box13283_7_gram9_right := by decide +kernel

private def box13283_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram9_left.bind (run row13283Orientation.signs 17 0x842042108265869421949184849240824021428042a68496a295426595a4a9648654))).map Grid.toRows)
private def box13283_7_gram10_run0 : Option (Grid 12) := box13283_7_gram10_run0Rows.map Grid.ofRows
private theorem box13283_7_gram10_run0_eq : (box13283_7_gram9_left.bind (run row13283Orientation.signs 17 0x842042108265869421949184849240824021428042a68496a295426595a4a9648654)) = box13283_7_gram10_run0 := by decide +kernel

private theorem box13283_7_gram10_run : box13283_7_gram9_left.bind (run row13283Orientation.signs 17 0x842042108265869421949184849240824021428042a68496a295426595a4a9648654) = box13283_7_gram10_run0 :=
  box13283_7_gram10_run0_eq

def box13283_7_gram10 : Tree 12 := .close 17 0x842042108265869421949184849240824021428042a68496a295426595a4a9648654
private theorem box13283_7_gram10_checked : box13283_7_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box13283_7_gram10_run (by decide +kernel)

private def box13283_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram9_right.bind (run row13283Orientation.signs 24 0x209892a690a6a294a094a084908482548492408260525042a0419041403142804310403143104082a896849691a4a964))).map Grid.toRows)
private def box13283_7_gram11_run0 : Option (Grid 12) := box13283_7_gram11_run0Rows.map Grid.ofRows
private theorem box13283_7_gram11_run0_eq : (box13283_7_gram9_right.bind (run row13283Orientation.signs 24 0x209892a690a6a294a094a084908482548492408260525042a0419041403142804310403143104082a896849691a4a964)) = box13283_7_gram11_run0 := by decide +kernel

private theorem box13283_7_gram11_run : box13283_7_gram9_right.bind (run row13283Orientation.signs 24 0x209892a690a6a294a094a084908482548492408260525042a0419041403142804310403143104082a896849691a4a964) = box13283_7_gram11_run0 :=
  box13283_7_gram11_run0_eq

def box13283_7_gram11 : Tree 12 := .close 24 0x209892a690a6a294a094a084908482548492408260525042a0419041403142804310403143104082a896849691a4a964
private theorem box13283_7_gram11_checked : box13283_7_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box13283_7_gram11_run (by decide +kernel)

def box13283_7_gram9 : Tree 12 := .split 3 0x428542658654 4 6 (-137144582048528) box13283_7_gram10 box13283_7_gram11
private theorem box13283_7_gram9_checked : box13283_7_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_7_gram9_run box13283_7_gram9_left_eq box13283_7_gram9_right_eq box13283_7_gram10_checked box13283_7_gram11_checked

def box13283_7_gram5 : Tree 12 := .split 0 0x0 4 5 (44346197587929) box13283_7_gram6 box13283_7_gram9
private theorem box13283_7_gram5_checked : box13283_7_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_7_gram5_run box13283_7_gram5_left_eq box13283_7_gram5_right_eq box13283_7_gram6_checked box13283_7_gram9_checked

def box13283_7_gram3 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box13283_7_gram4 box13283_7_gram5
private theorem box13283_7_gram3_checked : box13283_7_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_7_gram3_run box13283_7_gram3_left_eq box13283_7_gram3_right_eq box13283_7_gram4_checked box13283_7_gram5_checked

private def box13283_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284914393424280431040828492428584654265))).map Grid.toRows)
private def box13283_7_gram12_run0 : Option (Grid 12) := box13283_7_gram12_run0Rows.map Grid.ofRows
private theorem box13283_7_gram12_run0_eq : (box13283_7_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284914393424280431040828492428584654265)) = box13283_7_gram12_run0 := by decide +kernel

private theorem box13283_7_gram12_run : box13283_7_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284914393424280431040828492428584654265) = box13283_7_gram12_run0 :=
  box13283_7_gram12_run0_eq

def box13283_7_gram12 : Tree 12 := .close 12 0x321021943284914393424280431040828492428584654265
private theorem box13283_7_gram12_checked : box13283_7_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box13283_7_gram12_run (by decide +kernel)

def box13283_7_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (67545793703079) box13283_7_gram3 box13283_7_gram12
private theorem box13283_7_gram2_checked : box13283_7_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_7_gram2_run box13283_7_gram2_left_eq box13283_7_gram2_right_eq box13283_7_gram3_checked box13283_7_gram12_checked

private def box13283_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram1_right.bind (run row13283Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box13283_7_gram13_run0 : Option (Grid 12) := box13283_7_gram13_run0Rows.map Grid.ofRows
private theorem box13283_7_gram13_run0_eq : (box13283_7_gram1_right.bind (run row13283Orientation.signs 1 0x61a4)) = box13283_7_gram13_run0 := by decide +kernel

private theorem box13283_7_gram13_run : box13283_7_gram1_right.bind (run row13283Orientation.signs 1 0x61a4) = box13283_7_gram13_run0 :=
  box13283_7_gram13_run0_eq

private def box13283_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram13_run0 0 0 4 5 (67545793703079) false).map Grid.toRows)
private def box13283_7_gram13_left : Option (Grid 12) := box13283_7_gram13_leftRows.map Grid.ofRows
private theorem box13283_7_gram13_left_eq : splitChild? row13283Orientation.signs box13283_7_gram13_run0 0 0 4 5 (67545793703079) false = box13283_7_gram13_left := by decide +kernel

private def box13283_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram13_run0 0 0 4 5 (67545793703079) true).map Grid.toRows)
private def box13283_7_gram13_right : Option (Grid 12) := box13283_7_gram13_rightRows.map Grid.ofRows
private theorem box13283_7_gram13_right_eq : splitChild? row13283Orientation.signs box13283_7_gram13_run0 0 0 4 5 (67545793703079) true = box13283_7_gram13_right := by decide +kernel

private theorem box13283_7_gram14_run : box13283_7_gram13_left.bind (run row13283Orientation.signs 0 0x0) = box13283_7_gram13_left :=
  run_from_zero row13283Orientation.signs 0 box13283_7_gram13_left

private def box13283_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram13_left 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box13283_7_gram14_left : Option (Grid 12) := box13283_7_gram14_leftRows.map Grid.ofRows
private theorem box13283_7_gram14_left_eq : splitChild? row13283Orientation.signs box13283_7_gram13_left 0 0 4 6 (-67545793703079) false = box13283_7_gram14_left := by decide +kernel

private def box13283_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram13_left 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box13283_7_gram14_right : Option (Grid 12) := box13283_7_gram14_rightRows.map Grid.ofRows
private theorem box13283_7_gram14_right_eq : splitChild? row13283Orientation.signs box13283_7_gram13_left 0 0 4 6 (-67545793703079) true = box13283_7_gram14_right := by decide +kernel

private def box13283_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram14_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_7_gram15_run0 : Option (Grid 12) := box13283_7_gram15_run0Rows.map Grid.ofRows
private theorem box13283_7_gram15_run0_eq : (box13283_7_gram14_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_7_gram15_run0 := by decide +kernel

private theorem box13283_7_gram15_run : box13283_7_gram14_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_7_gram15_run0 :=
  box13283_7_gram15_run0_eq

private def box13283_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram15_run0 0 0 4 5 (44346197587929) false).map Grid.toRows)
private def box13283_7_gram15_left : Option (Grid 12) := box13283_7_gram15_leftRows.map Grid.ofRows
private theorem box13283_7_gram15_left_eq : splitChild? row13283Orientation.signs box13283_7_gram15_run0 0 0 4 5 (44346197587929) false = box13283_7_gram15_left := by decide +kernel

private def box13283_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram15_run0 0 0 4 5 (44346197587929) true).map Grid.toRows)
private def box13283_7_gram15_right : Option (Grid 12) := box13283_7_gram15_rightRows.map Grid.ofRows
private theorem box13283_7_gram15_right_eq : splitChild? row13283Orientation.signs box13283_7_gram15_run0 0 0 4 5 (44346197587929) true = box13283_7_gram15_right := by decide +kernel

private def box13283_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram15_left.bind (run row13283Orientation.signs 28 0x65205098608590658065869486545062605290418450605490625062605260545062403143106054605250424031431040525042426595a4))).map Grid.toRows)
private def box13283_7_gram16_run0 : Option (Grid 12) := box13283_7_gram16_run0Rows.map Grid.ofRows
private theorem box13283_7_gram16_run0_eq : (box13283_7_gram15_left.bind (run row13283Orientation.signs 28 0x65205098608590658065869486545062605290418450605490625062605260545062403143106054605250424031431040525042426595a4)) = box13283_7_gram16_run0 := by decide +kernel

private theorem box13283_7_gram16_run : box13283_7_gram15_left.bind (run row13283Orientation.signs 28 0x65205098608590658065869486545062605290418450605490625062605260545062403143106054605250424031431040525042426595a4) = box13283_7_gram16_run0 :=
  box13283_7_gram16_run0_eq

def box13283_7_gram16 : Tree 12 := .close 28 0x65205098608590658065869486545062605290418450605490625062605260545062403143106054605250424031431040525042426595a4
private theorem box13283_7_gram16_checked : box13283_7_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box13283_7_gram16_run (by decide +kernel)

private def box13283_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram15_right.bind (run row13283Orientation.signs 3 0x428551a4ba54))).map Grid.toRows)
private def box13283_7_gram17_run0 : Option (Grid 12) := box13283_7_gram17_run0Rows.map Grid.ofRows
private theorem box13283_7_gram17_run0_eq : (box13283_7_gram15_right.bind (run row13283Orientation.signs 3 0x428551a4ba54)) = box13283_7_gram17_run0 := by decide +kernel

private theorem box13283_7_gram17_run : box13283_7_gram15_right.bind (run row13283Orientation.signs 3 0x428551a4ba54) = box13283_7_gram17_run0 :=
  box13283_7_gram17_run0_eq

private def box13283_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram17_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box13283_7_gram17_left : Option (Grid 12) := box13283_7_gram17_leftRows.map Grid.ofRows
private theorem box13283_7_gram17_left_eq : splitChild? row13283Orientation.signs box13283_7_gram17_run0 0 0 4 6 (-90745389818229) false = box13283_7_gram17_left := by decide +kernel

private def box13283_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram17_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box13283_7_gram17_right : Option (Grid 12) := box13283_7_gram17_rightRows.map Grid.ofRows
private theorem box13283_7_gram17_right_eq : splitChild? row13283Orientation.signs box13283_7_gram17_run0 0 0 4 6 (-90745389818229) true = box13283_7_gram17_right := by decide +kernel

private def box13283_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram17_left.bind (run row13283Orientation.signs 25 0x8065869486546052504284324031432121303210849621655164865461545142213032102165619491a6615451424265a964))).map Grid.toRows)
private def box13283_7_gram18_run0 : Option (Grid 12) := box13283_7_gram18_run0Rows.map Grid.ofRows
private theorem box13283_7_gram18_run0_eq : (box13283_7_gram17_left.bind (run row13283Orientation.signs 25 0x8065869486546052504284324031432121303210849621655164865461545142213032102165619491a6615451424265a964)) = box13283_7_gram18_run0 := by decide +kernel

private theorem box13283_7_gram18_run : box13283_7_gram17_left.bind (run row13283Orientation.signs 25 0x8065869486546052504284324031432121303210849621655164865461545142213032102165619491a6615451424265a964) = box13283_7_gram18_run0 :=
  box13283_7_gram18_run0_eq

def box13283_7_gram18 : Tree 12 := .close 25 0x8065869486546052504284324031432121303210849621655164865461545142213032102165619491a6615451424265a964
private theorem box13283_7_gram18_checked : box13283_7_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box13283_7_gram18_run (by decide +kernel)

private def box13283_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram17_right.bind (run row13283Orientation.signs 30 0x512050982165906551b4619460549062615260525142504290414031213043103210b1a791b4b9a4ba649564b154215440525142ba96426595a4a964))).map Grid.toRows)
private def box13283_7_gram19_run0 : Option (Grid 12) := box13283_7_gram19_run0Rows.map Grid.ofRows
private theorem box13283_7_gram19_run0_eq : (box13283_7_gram17_right.bind (run row13283Orientation.signs 30 0x512050982165906551b4619460549062615260525142504290414031213043103210b1a791b4b9a4ba649564b154215440525142ba96426595a4a964)) = box13283_7_gram19_run0 := by decide +kernel

private theorem box13283_7_gram19_run : box13283_7_gram17_right.bind (run row13283Orientation.signs 30 0x512050982165906551b4619460549062615260525142504290414031213043103210b1a791b4b9a4ba649564b154215440525142ba96426595a4a964) = box13283_7_gram19_run0 :=
  box13283_7_gram19_run0_eq

def box13283_7_gram19 : Tree 12 := .close 30 0x512050982165906551b4619460549062615260525142504290414031213043103210b1a791b4b9a4ba649564b154215440525142ba96426595a4a964
private theorem box13283_7_gram19_checked : box13283_7_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box13283_7_gram19_run (by decide +kernel)

def box13283_7_gram17 : Tree 12 := .split 3 0x428551a4ba54 4 6 (-90745389818229) box13283_7_gram18 box13283_7_gram19
private theorem box13283_7_gram17_checked : box13283_7_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box13283_7_gram17_run box13283_7_gram17_left_eq box13283_7_gram17_right_eq box13283_7_gram18_checked box13283_7_gram19_checked

def box13283_7_gram15 : Tree 12 := .split 1 0xa964 4 5 (44346197587929) box13283_7_gram16 box13283_7_gram17
private theorem box13283_7_gram15_checked : box13283_7_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box13283_7_gram15_run box13283_7_gram15_left_eq box13283_7_gram15_right_eq box13283_7_gram16_checked box13283_7_gram17_checked

private def box13283_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram14_right.bind (run row13283Orientation.signs 29 0x9085906595645064605490436052504290414031431064a942a991b4b9a4ba64a964b164b1544052514264a94265a96464a9ba9695a461a4a964))).map Grid.toRows)
private def box13283_7_gram20_run0 : Option (Grid 12) := box13283_7_gram20_run0Rows.map Grid.ofRows
private theorem box13283_7_gram20_run0_eq : (box13283_7_gram14_right.bind (run row13283Orientation.signs 29 0x9085906595645064605490436052504290414031431064a942a991b4b9a4ba64a964b164b1544052514264a94265a96464a9ba9695a461a4a964)) = box13283_7_gram20_run0 := by decide +kernel

private theorem box13283_7_gram20_run : box13283_7_gram14_right.bind (run row13283Orientation.signs 29 0x9085906595645064605490436052504290414031431064a942a991b4b9a4ba64a964b164b1544052514264a94265a96464a9ba9695a461a4a964) = box13283_7_gram20_run0 :=
  box13283_7_gram20_run0_eq

def box13283_7_gram20 : Tree 12 := .close 29 0x9085906595645064605490436052504290414031431064a942a991b4b9a4ba64a964b164b1544052514264a94265a96464a9ba9695a461a4a964
private theorem box13283_7_gram20_checked : box13283_7_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box13283_7_gram20_run (by decide +kernel)

def box13283_7_gram14 : Tree 12 := .split 0 0x0 4 6 (-67545793703079) box13283_7_gram15 box13283_7_gram20
private theorem box13283_7_gram14_checked : box13283_7_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box13283_7_gram14_run box13283_7_gram14_left_eq box13283_7_gram14_right_eq box13283_7_gram15_checked box13283_7_gram20_checked

private def box13283_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram13_right.bind (run row13283Orientation.signs 2 0x428551a4))).map Grid.toRows)
private def box13283_7_gram21_run0 : Option (Grid 12) := box13283_7_gram21_run0Rows.map Grid.ofRows
private theorem box13283_7_gram21_run0_eq : (box13283_7_gram13_right.bind (run row13283Orientation.signs 2 0x428551a4)) = box13283_7_gram21_run0 := by decide +kernel

private theorem box13283_7_gram21_run : box13283_7_gram13_right.bind (run row13283Orientation.signs 2 0x428551a4) = box13283_7_gram21_run0 :=
  box13283_7_gram21_run0_eq

private def box13283_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram21_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box13283_7_gram21_left : Option (Grid 12) := box13283_7_gram21_leftRows.map Grid.ofRows
private theorem box13283_7_gram21_left_eq : splitChild? row13283Orientation.signs box13283_7_gram21_run0 0 0 4 6 (-67545793703079) false = box13283_7_gram21_left := by decide +kernel

private def box13283_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram21_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box13283_7_gram21_right : Option (Grid 12) := box13283_7_gram21_rightRows.map Grid.ofRows
private theorem box13283_7_gram21_right_eq : splitChild? row13283Orientation.signs box13283_7_gram21_run0 0 0 4 6 (-67545793703079) true = box13283_7_gram21_right := by decide +kernel

private def box13283_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram21_left.bind (run row13283Orientation.signs 2 0xa9648654))).map Grid.toRows)
private def box13283_7_gram22_run0 : Option (Grid 12) := box13283_7_gram22_run0Rows.map Grid.ofRows
private theorem box13283_7_gram22_run0_eq : (box13283_7_gram21_left.bind (run row13283Orientation.signs 2 0xa9648654)) = box13283_7_gram22_run0 := by decide +kernel

private theorem box13283_7_gram22_run : box13283_7_gram21_left.bind (run row13283Orientation.signs 2 0xa9648654) = box13283_7_gram22_run0 :=
  box13283_7_gram22_run0_eq

private def box13283_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram22_run0 0 0 4 5 (90745389818228) false).map Grid.toRows)
private def box13283_7_gram22_left : Option (Grid 12) := box13283_7_gram22_leftRows.map Grid.ofRows
private theorem box13283_7_gram22_left_eq : splitChild? row13283Orientation.signs box13283_7_gram22_run0 0 0 4 5 (90745389818228) false = box13283_7_gram22_left := by decide +kernel

private def box13283_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram22_run0 0 0 4 5 (90745389818228) true).map Grid.toRows)
private def box13283_7_gram22_right : Option (Grid 12) := box13283_7_gram22_rightRows.map Grid.ofRows
private theorem box13283_7_gram22_right_eq : splitChild? row13283Orientation.signs box13283_7_gram22_run0 0 0 4 5 (90745389818228) true = box13283_7_gram22_right := by decide +kernel

private theorem box13283_7_gram23_run : box13283_7_gram22_left.bind (run row13283Orientation.signs 0 0x0) = box13283_7_gram22_left :=
  run_from_zero row13283Orientation.signs 0 box13283_7_gram22_left

private def box13283_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram22_left 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box13283_7_gram23_left : Option (Grid 12) := box13283_7_gram23_leftRows.map Grid.ofRows
private theorem box13283_7_gram23_left_eq : splitChild? row13283Orientation.signs box13283_7_gram22_left 0 0 4 6 (-90745389818229) false = box13283_7_gram23_left := by decide +kernel

private def box13283_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram22_left 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box13283_7_gram23_right : Option (Grid 12) := box13283_7_gram23_rightRows.map Grid.ofRows
private theorem box13283_7_gram23_right_eq : splitChild? row13283Orientation.signs box13283_7_gram22_left 0 0 4 6 (-90745389818229) true = box13283_7_gram23_right := by decide +kernel

private def box13283_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram23_left.bind (run row13283Orientation.signs 3 0xba968496a964))).map Grid.toRows)
private def box13283_7_gram24_run0 : Option (Grid 12) := box13283_7_gram24_run0Rows.map Grid.ofRows
private theorem box13283_7_gram24_run0_eq : (box13283_7_gram23_left.bind (run row13283Orientation.signs 3 0xba968496a964)) = box13283_7_gram24_run0 := by decide +kernel

private theorem box13283_7_gram24_run : box13283_7_gram23_left.bind (run row13283Orientation.signs 3 0xba968496a964) = box13283_7_gram24_run0 :=
  box13283_7_gram24_run0_eq

private def box13283_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram24_run0 0 0 4 5 (79145591760653) false).map Grid.toRows)
private def box13283_7_gram24_left : Option (Grid 12) := box13283_7_gram24_leftRows.map Grid.ofRows
private theorem box13283_7_gram24_left_eq : splitChild? row13283Orientation.signs box13283_7_gram24_run0 0 0 4 5 (79145591760653) false = box13283_7_gram24_left := by decide +kernel

private def box13283_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram24_run0 0 0 4 5 (79145591760653) true).map Grid.toRows)
private def box13283_7_gram24_right : Option (Grid 12) := box13283_7_gram24_rightRows.map Grid.ofRows
private theorem box13283_7_gram24_right_eq : splitChild? row13283Orientation.signs box13283_7_gram24_run0 0 0 4 5 (79145591760653) true = box13283_7_gram24_right := by decide +kernel

private def box13283_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram24_left.bind (run row13283Orientation.signs 11 0x80658694865484926052504240314280842043a54265))).map Grid.toRows)
private def box13283_7_gram25_run0 : Option (Grid 12) := box13283_7_gram25_run0Rows.map Grid.ofRows
private theorem box13283_7_gram25_run0_eq : (box13283_7_gram24_left.bind (run row13283Orientation.signs 11 0x80658694865484926052504240314280842043a54265)) = box13283_7_gram25_run0 := by decide +kernel

private theorem box13283_7_gram25_run : box13283_7_gram24_left.bind (run row13283Orientation.signs 11 0x80658694865484926052504240314280842043a54265) = box13283_7_gram25_run0 :=
  box13283_7_gram25_run0_eq

def box13283_7_gram25 : Tree 12 := .close 11 0x80658694865484926052504240314280842043a54265
private theorem box13283_7_gram25_checked : box13283_7_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box13283_7_gram25_run (by decide +kernel)

private def box13283_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram24_right.bind (run row13283Orientation.signs 15 0x8420421021b991b4b254b15440825142b1a7849642854265b9a4ba548654))).map Grid.toRows)
private def box13283_7_gram26_run0 : Option (Grid 12) := box13283_7_gram26_run0Rows.map Grid.ofRows
private theorem box13283_7_gram26_run0_eq : (box13283_7_gram24_right.bind (run row13283Orientation.signs 15 0x8420421021b991b4b254b15440825142b1a7849642854265b9a4ba548654)) = box13283_7_gram26_run0 := by decide +kernel

private theorem box13283_7_gram26_run : box13283_7_gram24_right.bind (run row13283Orientation.signs 15 0x8420421021b991b4b254b15440825142b1a7849642854265b9a4ba548654) = box13283_7_gram26_run0 :=
  box13283_7_gram26_run0_eq

def box13283_7_gram26 : Tree 12 := .close 15 0x8420421021b991b4b254b15440825142b1a7849642854265b9a4ba548654
private theorem box13283_7_gram26_checked : box13283_7_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box13283_7_gram26_run (by decide +kernel)

def box13283_7_gram24 : Tree 12 := .split 3 0xba968496a964 4 5 (79145591760653) box13283_7_gram25 box13283_7_gram26
private theorem box13283_7_gram24_checked : box13283_7_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box13283_7_gram24_run box13283_7_gram24_left_eq box13283_7_gram24_right_eq box13283_7_gram25_checked box13283_7_gram26_checked

private def box13283_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram23_right.bind (run row13283Orientation.signs 15 0x806586948654605250428432425140314321213032102154514284964265))).map Grid.toRows)
private def box13283_7_gram27_run0 : Option (Grid 12) := box13283_7_gram27_run0Rows.map Grid.ofRows
private theorem box13283_7_gram27_run0_eq : (box13283_7_gram23_right.bind (run row13283Orientation.signs 15 0x806586948654605250428432425140314321213032102154514284964265)) = box13283_7_gram27_run0 := by decide +kernel

private theorem box13283_7_gram27_run : box13283_7_gram23_right.bind (run row13283Orientation.signs 15 0x806586948654605250428432425140314321213032102154514284964265) = box13283_7_gram27_run0 :=
  box13283_7_gram27_run0_eq

def box13283_7_gram27 : Tree 12 := .close 15 0x806586948654605250428432425140314321213032102154514284964265
private theorem box13283_7_gram27_checked : box13283_7_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box13283_7_gram27_run (by decide +kernel)

def box13283_7_gram23 : Tree 12 := .split 0 0x0 4 6 (-90745389818229) box13283_7_gram24 box13283_7_gram27
private theorem box13283_7_gram23_checked : box13283_7_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box13283_7_gram23_run box13283_7_gram23_left_eq box13283_7_gram23_right_eq box13283_7_gram24_checked box13283_7_gram27_checked

private def box13283_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram22_right.bind (run row13283Orientation.signs 7 0x51424031a89643a5428542658654))).map Grid.toRows)
private def box13283_7_gram28_run0 : Option (Grid 12) := box13283_7_gram28_run0Rows.map Grid.ofRows
private theorem box13283_7_gram28_run0_eq : (box13283_7_gram22_right.bind (run row13283Orientation.signs 7 0x51424031a89643a5428542658654)) = box13283_7_gram28_run0 := by decide +kernel

private theorem box13283_7_gram28_run : box13283_7_gram22_right.bind (run row13283Orientation.signs 7 0x51424031a89643a5428542658654) = box13283_7_gram28_run0 :=
  box13283_7_gram28_run0_eq

private def box13283_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram28_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box13283_7_gram28_left : Option (Grid 12) := box13283_7_gram28_leftRows.map Grid.ofRows
private theorem box13283_7_gram28_left_eq : splitChild? row13283Orientation.signs box13283_7_gram28_run0 0 0 4 6 (-90745389818229) false = box13283_7_gram28_left := by decide +kernel

private def box13283_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram28_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box13283_7_gram28_right : Option (Grid 12) := box13283_7_gram28_rightRows.map Grid.ofRows
private theorem box13283_7_gram28_right_eq : splitChild? row13283Orientation.signs box13283_7_gram28_run0 0 0 4 6 (-90745389818229) true = box13283_7_gram28_right := by decide +kernel

private def box13283_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram28_left.bind (run row13283Orientation.signs 6 0x804242808420849642658654))).map Grid.toRows)
private def box13283_7_gram29_run0 : Option (Grid 12) := box13283_7_gram29_run0Rows.map Grid.ofRows
private theorem box13283_7_gram29_run0_eq : (box13283_7_gram28_left.bind (run row13283Orientation.signs 6 0x804242808420849642658654)) = box13283_7_gram29_run0 := by decide +kernel

private theorem box13283_7_gram29_run : box13283_7_gram28_left.bind (run row13283Orientation.signs 6 0x804242808420849642658654) = box13283_7_gram29_run0 :=
  box13283_7_gram29_run0_eq

def box13283_7_gram29 : Tree 12 := .close 6 0x804242808420849642658654
private theorem box13283_7_gram29_checked : box13283_7_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box13283_7_gram29_run (by decide +kernel)

private def box13283_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram28_right.bind (run row13283Orientation.signs 5 0x51b4b1a7ba64ba96a964))).map Grid.toRows)
private def box13283_7_gram30_run0 : Option (Grid 12) := box13283_7_gram30_run0Rows.map Grid.ofRows
private theorem box13283_7_gram30_run0_eq : (box13283_7_gram28_right.bind (run row13283Orientation.signs 5 0x51b4b1a7ba64ba96a964)) = box13283_7_gram30_run0 := by decide +kernel

private theorem box13283_7_gram30_run : box13283_7_gram28_right.bind (run row13283Orientation.signs 5 0x51b4b1a7ba64ba96a964) = box13283_7_gram30_run0 :=
  box13283_7_gram30_run0_eq

private def box13283_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram30_run0 0 0 4 5 (102345187875803) false).map Grid.toRows)
private def box13283_7_gram30_left : Option (Grid 12) := box13283_7_gram30_leftRows.map Grid.ofRows
private theorem box13283_7_gram30_left_eq : splitChild? row13283Orientation.signs box13283_7_gram30_run0 0 0 4 5 (102345187875803) false = box13283_7_gram30_left := by decide +kernel

private def box13283_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_7_gram30_run0 0 0 4 5 (102345187875803) true).map Grid.toRows)
private def box13283_7_gram30_right : Option (Grid 12) := box13283_7_gram30_rightRows.map Grid.ofRows
private theorem box13283_7_gram30_right_eq : splitChild? row13283Orientation.signs box13283_7_gram30_run0 0 0 4 5 (102345187875803) true = box13283_7_gram30_right := by decide +kernel

private def box13283_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram30_left.bind (run row13283Orientation.signs 22 0x806586946052504284324031432142802130321021b9b1a784a5426591b4b9a4ba64ba54b654b254b1545142))).map Grid.toRows)
private def box13283_7_gram31_run0 : Option (Grid 12) := box13283_7_gram31_run0Rows.map Grid.ofRows
private theorem box13283_7_gram31_run0_eq : (box13283_7_gram30_left.bind (run row13283Orientation.signs 22 0x806586946052504284324031432142802130321021b9b1a784a5426591b4b9a4ba64ba54b654b254b1545142)) = box13283_7_gram31_run0 := by decide +kernel

private theorem box13283_7_gram31_run : box13283_7_gram30_left.bind (run row13283Orientation.signs 22 0x806586946052504284324031432142802130321021b9b1a784a5426591b4b9a4ba64ba54b654b254b1545142) = box13283_7_gram31_run0 :=
  box13283_7_gram31_run0_eq

def box13283_7_gram31 : Tree 12 := .close 22 0x806586946052504284324031432142802130321021b9b1a784a5426591b4b9a4ba64ba54b654b254b1545142
private theorem box13283_7_gram31_checked : box13283_7_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box13283_7_gram31_run (by decide +kernel)

private def box13283_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram30_right.bind (run row13283Orientation.signs 13 0x2154514242802130321021b942858465426551b4b9a4b254b154))).map Grid.toRows)
private def box13283_7_gram32_run0 : Option (Grid 12) := box13283_7_gram32_run0Rows.map Grid.ofRows
private theorem box13283_7_gram32_run0_eq : (box13283_7_gram30_right.bind (run row13283Orientation.signs 13 0x2154514242802130321021b942858465426551b4b9a4b254b154)) = box13283_7_gram32_run0 := by decide +kernel

private theorem box13283_7_gram32_run : box13283_7_gram30_right.bind (run row13283Orientation.signs 13 0x2154514242802130321021b942858465426551b4b9a4b254b154) = box13283_7_gram32_run0 :=
  box13283_7_gram32_run0_eq

def box13283_7_gram32 : Tree 12 := .close 13 0x2154514242802130321021b942858465426551b4b9a4b254b154
private theorem box13283_7_gram32_checked : box13283_7_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box13283_7_gram32_run (by decide +kernel)

def box13283_7_gram30 : Tree 12 := .split 5 0x51b4b1a7ba64ba96a964 4 5 (102345187875803) box13283_7_gram31 box13283_7_gram32
private theorem box13283_7_gram30_checked : box13283_7_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box13283_7_gram30_run box13283_7_gram30_left_eq box13283_7_gram30_right_eq box13283_7_gram31_checked box13283_7_gram32_checked

def box13283_7_gram28 : Tree 12 := .split 7 0x51424031a89643a5428542658654 4 6 (-90745389818229) box13283_7_gram29 box13283_7_gram30
private theorem box13283_7_gram28_checked : box13283_7_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box13283_7_gram28_run box13283_7_gram28_left_eq box13283_7_gram28_right_eq box13283_7_gram29_checked box13283_7_gram30_checked

def box13283_7_gram22 : Tree 12 := .split 2 0xa9648654 4 5 (90745389818228) box13283_7_gram23 box13283_7_gram28
private theorem box13283_7_gram22_checked : box13283_7_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box13283_7_gram22_run box13283_7_gram22_left_eq box13283_7_gram22_right_eq box13283_7_gram23_checked box13283_7_gram28_checked

private def box13283_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram21_right.bind (run row13283Orientation.signs 17 0x6152514221303210216551b4514242a9b1a74265ba64a96464a9ba96429661a4a964))).map Grid.toRows)
private def box13283_7_gram33_run0 : Option (Grid 12) := box13283_7_gram33_run0Rows.map Grid.ofRows
private theorem box13283_7_gram33_run0_eq : (box13283_7_gram21_right.bind (run row13283Orientation.signs 17 0x6152514221303210216551b4514242a9b1a74265ba64a96464a9ba96429661a4a964)) = box13283_7_gram33_run0 := by decide +kernel

private theorem box13283_7_gram33_run : box13283_7_gram21_right.bind (run row13283Orientation.signs 17 0x6152514221303210216551b4514242a9b1a74265ba64a96464a9ba96429661a4a964) = box13283_7_gram33_run0 :=
  box13283_7_gram33_run0_eq

def box13283_7_gram33 : Tree 12 := .close 17 0x6152514221303210216551b4514242a9b1a74265ba64a96464a9ba96429661a4a964
private theorem box13283_7_gram33_checked : box13283_7_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box13283_7_gram33_run (by decide +kernel)

def box13283_7_gram21 : Tree 12 := .split 2 0x428551a4 4 6 (-67545793703079) box13283_7_gram22 box13283_7_gram33
private theorem box13283_7_gram21_checked : box13283_7_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box13283_7_gram21_run box13283_7_gram21_left_eq box13283_7_gram21_right_eq box13283_7_gram22_checked box13283_7_gram33_checked

def box13283_7_gram13 : Tree 12 := .split 1 0x61a4 4 5 (67545793703079) box13283_7_gram14 box13283_7_gram21
private theorem box13283_7_gram13_checked : box13283_7_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_7_gram13_run box13283_7_gram13_left_eq box13283_7_gram13_right_eq box13283_7_gram14_checked box13283_7_gram21_checked

def box13283_7_gram1 : Tree 12 := .split 0 0x0 4 6 (-113944985933378) box13283_7_gram2 box13283_7_gram13
private theorem box13283_7_gram1_checked : box13283_7_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_7_gram1_run box13283_7_gram1_left_eq box13283_7_gram1_right_eq box13283_7_gram2_checked box13283_7_gram13_checked

private def box13283_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram0_right.bind (run row13283Orientation.signs 32 0xa5212130321051a821a581a2a152514242a1a251a24142802130321051a821a881a581a25182a2414031428021304320321021a881a2a24140312130432021a8a2413241428084a581a5a29595a4403154a8a89643a5428551a4a954a8548654))).map Grid.toRows)
private def box13283_7_gram34_run0 : Option (Grid 12) := box13283_7_gram34_run0Rows.map Grid.ofRows
private theorem box13283_7_gram34_run0_eq : (box13283_7_gram0_right.bind (run row13283Orientation.signs 32 0xa5212130321051a821a581a2a152514242a1a251a24142802130321051a821a881a581a25182a2414031428021304320321021a881a2a24140312130432021a8a2413241428084a581a5a29595a4403154a8a89643a5428551a4a954a8548654)) = box13283_7_gram34_run0 := by decide +kernel

private def box13283_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_7_gram34_run0.bind (run row13283Orientation.signs 16 0xa5212130321051a821a581a2a152514242a1a251a24142802130321051a821a8))).map Grid.toRows)
private def box13283_7_gram34_run32 : Option (Grid 12) := box13283_7_gram34_run32Rows.map Grid.ofRows
private theorem box13283_7_gram34_run32_eq : (box13283_7_gram34_run0.bind (run row13283Orientation.signs 16 0xa5212130321051a821a581a2a152514242a1a251a24142802130321051a821a8)) = box13283_7_gram34_run32 := by decide +kernel

private theorem box13283_7_gram34_run : box13283_7_gram0_right.bind (run row13283Orientation.signs 48 0xa5212130321051a821a581a2a152514242a1a251a24142802130321051a821a881a581a25182a2414031428021304320321021a881a2a24140312130432021a8a2413241428084a581a5a29595a4403154a8a89643a5428551a4a954a8548654) = box13283_7_gram34_run32 :=
  run_from_eq row13283Orientation.signs 32 16 0xa5212130321051a821a581a2a152514242a1a251a24142802130321051a821a881a581a25182a2414031428021304320321021a881a2a24140312130432021a8a2413241428084a581a5a29595a4403154a8a89643a5428551a4a954a8548654 box13283_7_gram34_run0_eq (box13283_7_gram34_run32_eq)

def box13283_7_gram34 : Tree 12 := .close 48 0xa5212130321051a821a581a2a152514242a1a251a24142802130321051a821a881a581a25182a2414031428021304320321021a881a2a24140312130432021a8a2413241428084a581a5a29595a4403154a8a89643a5428551a4a954a8548654
private theorem box13283_7_gram34_checked : box13283_7_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_7_gram34_run (by decide +kernel)

def box13283_7_gram0 : Tree 12 := .split 18 0x61205062605221303210506260522130321050622130321040312130321043a542859582 4 5 (113944985933378) box13283_7_gram1 box13283_7_gram34
private theorem box13283_7_gram0_checked : box13283_7_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_7_start = true :=
  Tree.checkToFrom_split_eq box13283_7_gram0_run box13283_7_gram0_left_eq box13283_7_gram0_right_eq box13283_7_gram1_checked box13283_7_gram34_checked

def box13283_7 : CoherenceTree 12 := .box box13283_7_gram0

theorem box13283_7_checked : box13283_7.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box13283_7_gram0)
    box13283_7_start_eq box13283_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
