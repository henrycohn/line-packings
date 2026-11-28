module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box13283_4_start : Option (Grid 12) := box13283_4_startRows.map Grid.ofRows
private theorem box13283_4_start_eq : (some (angleStart row13283Pattern row13283Cuts (205265626766245, 205635062673177))) = box13283_4_start := by decide +kernel

private def box13283_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_start.bind (run row13283Orientation.signs 17 0x61206052213032105062605221303210506260524031213032109582506221303210))).map Grid.toRows)
private def box13283_4_gram0_run0 : Option (Grid 12) := box13283_4_gram0_run0Rows.map Grid.ofRows
private theorem box13283_4_gram0_run0_eq : (box13283_4_start.bind (run row13283Orientation.signs 17 0x61206052213032105062605221303210506260524031213032109582506221303210)) = box13283_4_gram0_run0 := by decide +kernel

private theorem box13283_4_gram0_run : box13283_4_start.bind (run row13283Orientation.signs 17 0x61206052213032105062605221303210506260524031213032109582506221303210) = box13283_4_gram0_run0 :=
  box13283_4_gram0_run0_eq

private def box13283_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram0_run0 0 0 4 5 (111770001300543) false).map Grid.toRows)
private def box13283_4_gram0_left : Option (Grid 12) := box13283_4_gram0_leftRows.map Grid.ofRows
private theorem box13283_4_gram0_left_eq : splitChild? row13283Orientation.signs box13283_4_gram0_run0 0 0 4 5 (111770001300543) false = box13283_4_gram0_left := by decide +kernel

private def box13283_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram0_run0 0 0 4 5 (111770001300543) true).map Grid.toRows)
private def box13283_4_gram0_right : Option (Grid 12) := box13283_4_gram0_rightRows.map Grid.ofRows
private theorem box13283_4_gram0_right_eq : splitChild? row13283Orientation.signs box13283_4_gram0_run0 0 0 4 5 (111770001300543) true = box13283_4_gram0_right := by decide +kernel

private theorem box13283_4_gram1_run : box13283_4_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_4_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_4_gram0_left

private def box13283_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram0_left 0 0 4 6 (-111770001300544) false).map Grid.toRows)
private def box13283_4_gram1_left : Option (Grid 12) := box13283_4_gram1_leftRows.map Grid.ofRows
private theorem box13283_4_gram1_left_eq : splitChild? row13283Orientation.signs box13283_4_gram0_left 0 0 4 6 (-111770001300544) false = box13283_4_gram1_left := by decide +kernel

private def box13283_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram0_left 0 0 4 6 (-111770001300544) true).map Grid.toRows)
private def box13283_4_gram1_right : Option (Grid 12) := box13283_4_gram1_rightRows.map Grid.ofRows
private theorem box13283_4_gram1_right_eq : splitChild? row13283Orientation.signs box13283_4_gram0_left 0 0 4 6 (-111770001300544) true = box13283_4_gram1_right := by decide +kernel

private def box13283_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_4_gram2_run0 : Option (Grid 12) := box13283_4_gram2_run0Rows.map Grid.ofRows
private theorem box13283_4_gram2_run0_eq : (box13283_4_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_4_gram2_run0 := by decide +kernel

private theorem box13283_4_gram2_run : box13283_4_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_4_gram2_run0 :=
  box13283_4_gram2_run0_eq

private def box13283_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram2_run0 0 0 4 5 (64837470614226) false).map Grid.toRows)
private def box13283_4_gram2_left : Option (Grid 12) := box13283_4_gram2_leftRows.map Grid.ofRows
private theorem box13283_4_gram2_left_eq : splitChild? row13283Orientation.signs box13283_4_gram2_run0 0 0 4 5 (64837470614226) false = box13283_4_gram2_left := by decide +kernel

private def box13283_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram2_run0 0 0 4 5 (64837470614226) true).map Grid.toRows)
private def box13283_4_gram2_right : Option (Grid 12) := box13283_4_gram2_rightRows.map Grid.ofRows
private theorem box13283_4_gram2_right_eq : splitChild? row13283Orientation.signs box13283_4_gram2_run0 0 0 4 5 (64837470614226) true = box13283_4_gram2_right := by decide +kernel

private theorem box13283_4_gram3_run : box13283_4_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_4_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_4_gram2_left

private def box13283_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram2_left 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box13283_4_gram3_left : Option (Grid 12) := box13283_4_gram3_leftRows.map Grid.ofRows
private theorem box13283_4_gram3_left_eq : splitChild? row13283Orientation.signs box13283_4_gram2_left 0 0 4 6 (-158702531986861) false = box13283_4_gram3_left := by decide +kernel

private def box13283_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram2_left 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box13283_4_gram3_right : Option (Grid 12) := box13283_4_gram3_rightRows.map Grid.ofRows
private theorem box13283_4_gram3_right_eq : splitChild? row13283Orientation.signs box13283_4_gram2_left 0 0 4 6 (-158702531986861) true = box13283_4_gram3_right := by decide +kernel

private def box13283_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram3_left.bind (run row13283Orientation.signs 26 0x809660859065806586948492958290625062605290414021428082658694508484924082428042a68496a296426591a4a9648654))).map Grid.toRows)
private def box13283_4_gram4_run0 : Option (Grid 12) := box13283_4_gram4_run0Rows.map Grid.ofRows
private theorem box13283_4_gram4_run0_eq : (box13283_4_gram3_left.bind (run row13283Orientation.signs 26 0x809660859065806586948492958290625062605290414021428082658694508484924082428042a68496a296426591a4a9648654)) = box13283_4_gram4_run0 := by decide +kernel

private theorem box13283_4_gram4_run : box13283_4_gram3_left.bind (run row13283Orientation.signs 26 0x809660859065806586948492958290625062605290414021428082658694508484924082428042a68496a296426591a4a9648654) = box13283_4_gram4_run0 :=
  box13283_4_gram4_run0_eq

def box13283_4_gram4 : Tree 12 := .close 26 0x809660859065806586948492958290625062605290414021428082658694508484924082428042a68496a296426591a4a9648654
private theorem box13283_4_gram4_checked : box13283_4_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_4_gram4_run (by decide +kernel)

private theorem box13283_4_gram5_run : box13283_4_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_4_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_4_gram3_right

private def box13283_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram3_right 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box13283_4_gram5_left : Option (Grid 12) := box13283_4_gram5_leftRows.map Grid.ofRows
private theorem box13283_4_gram5_left_eq : splitChild? row13283Orientation.signs box13283_4_gram3_right 0 0 4 6 (-135236266643703) false = box13283_4_gram5_left := by decide +kernel

private def box13283_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram3_right 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box13283_4_gram5_right : Option (Grid 12) := box13283_4_gram5_rightRows.map Grid.ofRows
private theorem box13283_4_gram5_right_eq : splitChild? row13283Orientation.signs box13283_4_gram3_right 0 0 4 6 (-135236266643703) true = box13283_4_gram5_right := by decide +kernel

private def box13283_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram5_left.bind (run row13283Orientation.signs 15 0x3120329821949342428043108492408242a68496a296426591a4a9648654))).map Grid.toRows)
private def box13283_4_gram6_run0 : Option (Grid 12) := box13283_4_gram6_run0Rows.map Grid.ofRows
private theorem box13283_4_gram6_run0_eq : (box13283_4_gram5_left.bind (run row13283Orientation.signs 15 0x3120329821949342428043108492408242a68496a296426591a4a9648654)) = box13283_4_gram6_run0 := by decide +kernel

private theorem box13283_4_gram6_run : box13283_4_gram5_left.bind (run row13283Orientation.signs 15 0x3120329821949342428043108492408242a68496a296426591a4a9648654) = box13283_4_gram6_run0 :=
  box13283_4_gram6_run0_eq

def box13283_4_gram6 : Tree 12 := .close 15 0x3120329821949342428043108492408242a68496a296426591a4a9648654
private theorem box13283_4_gram6_checked : box13283_4_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box13283_4_gram6_run (by decide +kernel)

private def box13283_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram5_right.bind (run row13283Orientation.signs 4 0x42a68496a296a964))).map Grid.toRows)
private def box13283_4_gram7_run0 : Option (Grid 12) := box13283_4_gram7_run0Rows.map Grid.ofRows
private theorem box13283_4_gram7_run0_eq : (box13283_4_gram5_right.bind (run row13283Orientation.signs 4 0x42a68496a296a964)) = box13283_4_gram7_run0 := by decide +kernel

private theorem box13283_4_gram7_run : box13283_4_gram5_right.bind (run row13283Orientation.signs 4 0x42a68496a296a964) = box13283_4_gram7_run0 :=
  box13283_4_gram7_run0_eq

private def box13283_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram7_run0 0 0 4 5 (41371205271068) false).map Grid.toRows)
private def box13283_4_gram7_left : Option (Grid 12) := box13283_4_gram7_leftRows.map Grid.ofRows
private theorem box13283_4_gram7_left_eq : splitChild? row13283Orientation.signs box13283_4_gram7_run0 0 0 4 5 (41371205271068) false = box13283_4_gram7_left := by decide +kernel

private def box13283_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram7_run0 0 0 4 5 (41371205271068) true).map Grid.toRows)
private def box13283_4_gram7_right : Option (Grid 12) := box13283_4_gram7_rightRows.map Grid.ofRows
private theorem box13283_4_gram7_right_eq : splitChild? row13283Orientation.signs box13283_4_gram7_run0 0 0 4 5 (41371205271068) true = box13283_4_gram7_right := by decide +kernel

private def box13283_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram7_left.bind (run row13283Orientation.signs 10 0x4086608586945084865484926052504284204265))).map Grid.toRows)
private def box13283_4_gram8_run0 : Option (Grid 12) := box13283_4_gram8_run0Rows.map Grid.ofRows
private theorem box13283_4_gram8_run0_eq : (box13283_4_gram7_left.bind (run row13283Orientation.signs 10 0x4086608586945084865484926052504284204265)) = box13283_4_gram8_run0 := by decide +kernel

private theorem box13283_4_gram8_run : box13283_4_gram7_left.bind (run row13283Orientation.signs 10 0x4086608586945084865484926052504284204265) = box13283_4_gram8_run0 :=
  box13283_4_gram8_run0_eq

def box13283_4_gram8 : Tree 12 := .close 10 0x4086608586945084865484926052504284204265
private theorem box13283_4_gram8_checked : box13283_4_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box13283_4_gram8_run (by decide +kernel)

private def box13283_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram7_right.bind (run row13283Orientation.signs 2 0x42658654))).map Grid.toRows)
private def box13283_4_gram9_run0 : Option (Grid 12) := box13283_4_gram9_run0Rows.map Grid.ofRows
private theorem box13283_4_gram9_run0_eq : (box13283_4_gram7_right.bind (run row13283Orientation.signs 2 0x42658654)) = box13283_4_gram9_run0 := by decide +kernel

private theorem box13283_4_gram9_run : box13283_4_gram7_right.bind (run row13283Orientation.signs 2 0x42658654) = box13283_4_gram9_run0 :=
  box13283_4_gram9_run0_eq

private def box13283_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram9_run0 0 0 4 6 (-123503133972124) false).map Grid.toRows)
private def box13283_4_gram9_left : Option (Grid 12) := box13283_4_gram9_leftRows.map Grid.ofRows
private theorem box13283_4_gram9_left_eq : splitChild? row13283Orientation.signs box13283_4_gram9_run0 0 0 4 6 (-123503133972124) false = box13283_4_gram9_left := by decide +kernel

private def box13283_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram9_run0 0 0 4 6 (-123503133972124) true).map Grid.toRows)
private def box13283_4_gram9_right : Option (Grid 12) := box13283_4_gram9_rightRows.map Grid.ofRows
private theorem box13283_4_gram9_right_eq : splitChild? row13283Orientation.signs box13283_4_gram9_run0 0 0 4 6 (-123503133972124) true = box13283_4_gram9_right := by decide +kernel

private def box13283_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram9_left.bind (run row13283Orientation.signs 19 0x805484925092908240829062605290414031428043105084408242a68496a29595a491a4a964))).map Grid.toRows)
private def box13283_4_gram10_run0 : Option (Grid 12) := box13283_4_gram10_run0Rows.map Grid.ofRows
private theorem box13283_4_gram10_run0_eq : (box13283_4_gram9_left.bind (run row13283Orientation.signs 19 0x805484925092908240829062605290414031428043105084408242a68496a29595a491a4a964)) = box13283_4_gram10_run0 := by decide +kernel

private theorem box13283_4_gram10_run : box13283_4_gram9_left.bind (run row13283Orientation.signs 19 0x805484925092908240829062605290414031428043105084408242a68496a29595a491a4a964) = box13283_4_gram10_run0 :=
  box13283_4_gram10_run0_eq

def box13283_4_gram10 : Tree 12 := .close 19 0x805484925092908240829062605290414031428043105084408242a68496a29595a491a4a964
private theorem box13283_4_gram10_checked : box13283_4_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box13283_4_gram10_run (by decide +kernel)

private def box13283_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram9_right.bind (run row13283Orientation.signs 8 0x42804265408242a68496a29595a4a964))).map Grid.toRows)
private def box13283_4_gram11_run0 : Option (Grid 12) := box13283_4_gram11_run0Rows.map Grid.ofRows
private theorem box13283_4_gram11_run0_eq : (box13283_4_gram9_right.bind (run row13283Orientation.signs 8 0x42804265408242a68496a29595a4a964)) = box13283_4_gram11_run0 := by decide +kernel

private theorem box13283_4_gram11_run : box13283_4_gram9_right.bind (run row13283Orientation.signs 8 0x42804265408242a68496a29595a4a964) = box13283_4_gram11_run0 :=
  box13283_4_gram11_run0_eq

def box13283_4_gram11 : Tree 12 := .close 8 0x42804265408242a68496a29595a4a964
private theorem box13283_4_gram11_checked : box13283_4_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box13283_4_gram11_run (by decide +kernel)

def box13283_4_gram9 : Tree 12 := .split 2 0x42658654 4 6 (-123503133972124) box13283_4_gram10 box13283_4_gram11
private theorem box13283_4_gram9_checked : box13283_4_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box13283_4_gram9_run box13283_4_gram9_left_eq box13283_4_gram9_right_eq box13283_4_gram10_checked box13283_4_gram11_checked

def box13283_4_gram7 : Tree 12 := .split 4 0x42a68496a296a964 4 5 (41371205271068) box13283_4_gram8 box13283_4_gram9
private theorem box13283_4_gram7_checked : box13283_4_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_4_gram7_run box13283_4_gram7_left_eq box13283_4_gram7_right_eq box13283_4_gram8_checked box13283_4_gram9_checked

def box13283_4_gram5 : Tree 12 := .split 0 0x0 4 6 (-135236266643703) box13283_4_gram6 box13283_4_gram7
private theorem box13283_4_gram5_checked : box13283_4_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_4_gram5_run box13283_4_gram5_left_eq box13283_4_gram5_right_eq box13283_4_gram6_checked box13283_4_gram7_checked

def box13283_4_gram3 : Tree 12 := .split 0 0x0 4 6 (-158702531986861) box13283_4_gram4 box13283_4_gram5
private theorem box13283_4_gram3_checked : box13283_4_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_4_gram3_run box13283_4_gram3_left_eq box13283_4_gram3_right_eq box13283_4_gram4_checked box13283_4_gram5_checked

private def box13283_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram2_right.bind (run row13283Orientation.signs 3 0x428542658654))).map Grid.toRows)
private def box13283_4_gram12_run0 : Option (Grid 12) := box13283_4_gram12_run0Rows.map Grid.ofRows
private theorem box13283_4_gram12_run0_eq : (box13283_4_gram2_right.bind (run row13283Orientation.signs 3 0x428542658654)) = box13283_4_gram12_run0 := by decide +kernel

private theorem box13283_4_gram12_run : box13283_4_gram2_right.bind (run row13283Orientation.signs 3 0x428542658654) = box13283_4_gram12_run0 :=
  box13283_4_gram12_run0_eq

private def box13283_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram12_run0 0 0 4 6 (-152604441829465) false).map Grid.toRows)
private def box13283_4_gram12_left : Option (Grid 12) := box13283_4_gram12_leftRows.map Grid.ofRows
private theorem box13283_4_gram12_left_eq : splitChild? row13283Orientation.signs box13283_4_gram12_run0 0 0 4 6 (-152604441829465) false = box13283_4_gram12_left := by decide +kernel

private def box13283_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram12_run0 0 0 4 6 (-152604441829465) true).map Grid.toRows)
private def box13283_4_gram12_right : Option (Grid 12) := box13283_4_gram12_rightRows.map Grid.ofRows
private theorem box13283_4_gram12_right_eq : splitChild? row13283Orientation.signs box13283_4_gram12_run0 0 0 4 6 (-152604441829465) true = box13283_4_gram12_right := by decide +kernel

private def box13283_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram12_left.bind (run row13283Orientation.signs 1 0x6054))).map Grid.toRows)
private def box13283_4_gram13_run0 : Option (Grid 12) := box13283_4_gram13_run0Rows.map Grid.ofRows
private theorem box13283_4_gram13_run0_eq : (box13283_4_gram12_left.bind (run row13283Orientation.signs 1 0x6054)) = box13283_4_gram13_run0 := by decide +kernel

private theorem box13283_4_gram13_run : box13283_4_gram12_left.bind (run row13283Orientation.signs 1 0x6054) = box13283_4_gram13_run0 :=
  box13283_4_gram13_run0_eq

def box13283_4_gram13 : Tree 12 := .close 1 0x6054
private theorem box13283_4_gram13_checked : box13283_4_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box13283_4_gram13_run (by decide +kernel)

private def box13283_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram12_right.bind (run row13283Orientation.signs 9 0x321021943284918484924280431040828496))).map Grid.toRows)
private def box13283_4_gram14_run0 : Option (Grid 12) := box13283_4_gram14_run0Rows.map Grid.ofRows
private theorem box13283_4_gram14_run0_eq : (box13283_4_gram12_right.bind (run row13283Orientation.signs 9 0x321021943284918484924280431040828496)) = box13283_4_gram14_run0 := by decide +kernel

private theorem box13283_4_gram14_run : box13283_4_gram12_right.bind (run row13283Orientation.signs 9 0x321021943284918484924280431040828496) = box13283_4_gram14_run0 :=
  box13283_4_gram14_run0_eq

def box13283_4_gram14 : Tree 12 := .close 9 0x321021943284918484924280431040828496
private theorem box13283_4_gram14_checked : box13283_4_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box13283_4_gram14_run (by decide +kernel)

def box13283_4_gram12 : Tree 12 := .split 3 0x428542658654 4 6 (-152604441829465) box13283_4_gram13 box13283_4_gram14
private theorem box13283_4_gram12_checked : box13283_4_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box13283_4_gram12_run box13283_4_gram12_left_eq box13283_4_gram12_right_eq box13283_4_gram13_checked box13283_4_gram14_checked

def box13283_4_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (64837470614226) box13283_4_gram3 box13283_4_gram12
private theorem box13283_4_gram2_checked : box13283_4_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_4_gram2_run box13283_4_gram2_left_eq box13283_4_gram2_right_eq box13283_4_gram3_checked box13283_4_gram12_checked

private def box13283_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram1_right.bind (run row13283Orientation.signs 1 0x4296))).map Grid.toRows)
private def box13283_4_gram15_run0 : Option (Grid 12) := box13283_4_gram15_run0Rows.map Grid.ofRows
private theorem box13283_4_gram15_run0_eq : (box13283_4_gram1_right.bind (run row13283Orientation.signs 1 0x4296)) = box13283_4_gram15_run0 := by decide +kernel

private theorem box13283_4_gram15_run : box13283_4_gram1_right.bind (run row13283Orientation.signs 1 0x4296) = box13283_4_gram15_run0 :=
  box13283_4_gram15_run0_eq

private def box13283_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram15_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box13283_4_gram15_left : Option (Grid 12) := box13283_4_gram15_leftRows.map Grid.ofRows
private theorem box13283_4_gram15_left_eq : splitChild? row13283Orientation.signs box13283_4_gram15_run0 0 0 4 6 (-64837470614227) false = box13283_4_gram15_left := by decide +kernel

private def box13283_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram15_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box13283_4_gram15_right : Option (Grid 12) := box13283_4_gram15_rightRows.map Grid.ofRows
private theorem box13283_4_gram15_right_eq : splitChild? row13283Orientation.signs box13283_4_gram15_run0 0 0 4 6 (-64837470614227) true = box13283_4_gram15_right := by decide +kernel

private def box13283_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram15_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_4_gram16_run0 : Option (Grid 12) := box13283_4_gram16_run0Rows.map Grid.ofRows
private theorem box13283_4_gram16_run0_eq : (box13283_4_gram15_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_4_gram16_run0 := by decide +kernel

private theorem box13283_4_gram16_run : box13283_4_gram15_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_4_gram16_run0 :=
  box13283_4_gram16_run0_eq

private def box13283_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram16_run0 0 0 4 5 (64837470614226) false).map Grid.toRows)
private def box13283_4_gram16_left : Option (Grid 12) := box13283_4_gram16_leftRows.map Grid.ofRows
private theorem box13283_4_gram16_left_eq : splitChild? row13283Orientation.signs box13283_4_gram16_run0 0 0 4 5 (64837470614226) false = box13283_4_gram16_left := by decide +kernel

private def box13283_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram16_run0 0 0 4 5 (64837470614226) true).map Grid.toRows)
private def box13283_4_gram16_right : Option (Grid 12) := box13283_4_gram16_rightRows.map Grid.ofRows
private theorem box13283_4_gram16_right_eq : splitChild? row13283Orientation.signs box13283_4_gram16_run0 0 0 4 5 (64837470614226) true = box13283_4_gram16_right := by decide +kernel

private theorem box13283_4_gram17_run : box13283_4_gram16_left.bind (run row13283Orientation.signs 0 0x0) = box13283_4_gram16_left :=
  run_from_zero row13283Orientation.signs 0 box13283_4_gram16_left

private def box13283_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram16_left 0 0 4 6 (-88303735957386) false).map Grid.toRows)
private def box13283_4_gram17_left : Option (Grid 12) := box13283_4_gram17_leftRows.map Grid.ofRows
private theorem box13283_4_gram17_left_eq : splitChild? row13283Orientation.signs box13283_4_gram16_left 0 0 4 6 (-88303735957386) false = box13283_4_gram17_left := by decide +kernel

private def box13283_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram16_left 0 0 4 6 (-88303735957386) true).map Grid.toRows)
private def box13283_4_gram17_right : Option (Grid 12) := box13283_4_gram17_rightRows.map Grid.ofRows
private theorem box13283_4_gram17_right_eq : splitChild? row13283Orientation.signs box13283_4_gram16_left 0 0 4 6 (-88303735957386) true = box13283_4_gram17_right := by decide +kernel

private def box13283_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram17_left.bind (run row13283Orientation.signs 5 0xba64ba96a59695a4a964))).map Grid.toRows)
private def box13283_4_gram18_run0 : Option (Grid 12) := box13283_4_gram18_run0Rows.map Grid.ofRows
private theorem box13283_4_gram18_run0_eq : (box13283_4_gram17_left.bind (run row13283Orientation.signs 5 0xba64ba96a59695a4a964)) = box13283_4_gram18_run0 := by decide +kernel

private theorem box13283_4_gram18_run : box13283_4_gram17_left.bind (run row13283Orientation.signs 5 0xba64ba96a59695a4a964) = box13283_4_gram18_run0 :=
  box13283_4_gram18_run0_eq

private def box13283_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram18_run0 0 0 4 5 (41371205271068) false).map Grid.toRows)
private def box13283_4_gram18_left : Option (Grid 12) := box13283_4_gram18_leftRows.map Grid.ofRows
private theorem box13283_4_gram18_left_eq : splitChild? row13283Orientation.signs box13283_4_gram18_run0 0 0 4 5 (41371205271068) false = box13283_4_gram18_left := by decide +kernel

private def box13283_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram18_run0 0 0 4 5 (41371205271068) true).map Grid.toRows)
private def box13283_4_gram18_right : Option (Grid 12) := box13283_4_gram18_rightRows.map Grid.ofRows
private theorem box13283_4_gram18_right_eq : splitChild? row13283Orientation.signs box13283_4_gram18_run0 0 0 4 5 (41371205271068) true = box13283_4_gram18_right := by decide +kernel

private def box13283_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram18_left.bind (run row13283Orientation.signs 25 0x90859065806595a4869486546054906260525042904140318420431091a6a59695a461946154405251425042403143204265))).map Grid.toRows)
private def box13283_4_gram19_run0 : Option (Grid 12) := box13283_4_gram19_run0Rows.map Grid.ofRows
private theorem box13283_4_gram19_run0_eq : (box13283_4_gram18_left.bind (run row13283Orientation.signs 25 0x90859065806595a4869486546054906260525042904140318420431091a6a59695a461946154405251425042403143204265)) = box13283_4_gram19_run0 := by decide +kernel

private theorem box13283_4_gram19_run : box13283_4_gram18_left.bind (run row13283Orientation.signs 25 0x90859065806595a4869486546054906260525042904140318420431091a6a59695a461946154405251425042403143204265) = box13283_4_gram19_run0 :=
  box13283_4_gram19_run0_eq

def box13283_4_gram19 : Tree 12 := .close 25 0x90859065806595a4869486546054906260525042904140318420431091a6a59695a461946154405251425042403143204265
private theorem box13283_4_gram19_checked : box13283_4_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box13283_4_gram19_run (by decide +kernel)

private def box13283_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram18_right.bind (run row13283Orientation.signs 11 0x823121308120321021545142426551b4b1a74285ba54))).map Grid.toRows)
private def box13283_4_gram20_run0 : Option (Grid 12) := box13283_4_gram20_run0Rows.map Grid.ofRows
private theorem box13283_4_gram20_run0_eq : (box13283_4_gram18_right.bind (run row13283Orientation.signs 11 0x823121308120321021545142426551b4b1a74285ba54)) = box13283_4_gram20_run0 := by decide +kernel

private theorem box13283_4_gram20_run : box13283_4_gram18_right.bind (run row13283Orientation.signs 11 0x823121308120321021545142426551b4b1a74285ba54) = box13283_4_gram20_run0 :=
  box13283_4_gram20_run0_eq

def box13283_4_gram20 : Tree 12 := .close 11 0x823121308120321021545142426551b4b1a74285ba54
private theorem box13283_4_gram20_checked : box13283_4_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box13283_4_gram20_run (by decide +kernel)

def box13283_4_gram18 : Tree 12 := .split 5 0xba64ba96a59695a4a964 4 5 (41371205271068) box13283_4_gram19 box13283_4_gram20
private theorem box13283_4_gram18_checked : box13283_4_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box13283_4_gram18_run box13283_4_gram18_left_eq box13283_4_gram18_right_eq box13283_4_gram19_checked box13283_4_gram20_checked

private def box13283_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram17_right.bind (run row13283Orientation.signs 27 0x652050989085608590658654906250626052904184506054506260524031431060545042403143109564405240314320426595a4a964))).map Grid.toRows)
private def box13283_4_gram21_run0 : Option (Grid 12) := box13283_4_gram21_run0Rows.map Grid.ofRows
private theorem box13283_4_gram21_run0_eq : (box13283_4_gram17_right.bind (run row13283Orientation.signs 27 0x652050989085608590658654906250626052904184506054506260524031431060545042403143109564405240314320426595a4a964)) = box13283_4_gram21_run0 := by decide +kernel

private theorem box13283_4_gram21_run : box13283_4_gram17_right.bind (run row13283Orientation.signs 27 0x652050989085608590658654906250626052904184506054506260524031431060545042403143109564405240314320426595a4a964) = box13283_4_gram21_run0 :=
  box13283_4_gram21_run0_eq

def box13283_4_gram21 : Tree 12 := .close 27 0x652050989085608590658654906250626052904184506054506260524031431060545042403143109564405240314320426595a4a964
private theorem box13283_4_gram21_checked : box13283_4_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box13283_4_gram21_run (by decide +kernel)

def box13283_4_gram17 : Tree 12 := .split 0 0x0 4 6 (-88303735957386) box13283_4_gram18 box13283_4_gram21
private theorem box13283_4_gram17_checked : box13283_4_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box13283_4_gram17_run box13283_4_gram17_left_eq box13283_4_gram17_right_eq box13283_4_gram18_checked box13283_4_gram21_checked

private def box13283_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram16_right.bind (run row13283Orientation.signs 3 0x403143a54285))).map Grid.toRows)
private def box13283_4_gram22_run0 : Option (Grid 12) := box13283_4_gram22_run0Rows.map Grid.ofRows
private theorem box13283_4_gram22_run0_eq : (box13283_4_gram16_right.bind (run row13283Orientation.signs 3 0x403143a54285)) = box13283_4_gram22_run0 := by decide +kernel

private theorem box13283_4_gram22_run : box13283_4_gram16_right.bind (run row13283Orientation.signs 3 0x403143a54285) = box13283_4_gram22_run0 :=
  box13283_4_gram22_run0_eq

private def box13283_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram22_run0 0 0 4 5 (88303735957384) false).map Grid.toRows)
private def box13283_4_gram22_left : Option (Grid 12) := box13283_4_gram22_leftRows.map Grid.ofRows
private theorem box13283_4_gram22_left_eq : splitChild? row13283Orientation.signs box13283_4_gram22_run0 0 0 4 5 (88303735957384) false = box13283_4_gram22_left := by decide +kernel

private def box13283_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram22_run0 0 0 4 5 (88303735957384) true).map Grid.toRows)
private def box13283_4_gram22_right : Option (Grid 12) := box13283_4_gram22_rightRows.map Grid.ofRows
private theorem box13283_4_gram22_right_eq : splitChild? row13283Orientation.signs box13283_4_gram22_run0 0 0 4 5 (88303735957384) true = box13283_4_gram22_right := by decide +kernel

private theorem box13283_4_gram23_run : box13283_4_gram22_left.bind (run row13283Orientation.signs 0 0x0) = box13283_4_gram22_left :=
  run_from_zero row13283Orientation.signs 0 box13283_4_gram22_left

private def box13283_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram22_left 0 0 4 6 (-88303735957386) false).map Grid.toRows)
private def box13283_4_gram23_left : Option (Grid 12) := box13283_4_gram23_leftRows.map Grid.ofRows
private theorem box13283_4_gram23_left_eq : splitChild? row13283Orientation.signs box13283_4_gram22_left 0 0 4 6 (-88303735957386) false = box13283_4_gram23_left := by decide +kernel

private def box13283_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram22_left 0 0 4 6 (-88303735957386) true).map Grid.toRows)
private def box13283_4_gram23_right : Option (Grid 12) := box13283_4_gram23_rightRows.map Grid.ofRows
private theorem box13283_4_gram23_right_eq : splitChild? row13283Orientation.signs box13283_4_gram22_left 0 0 4 6 (-88303735957386) true = box13283_4_gram23_right := by decide +kernel

private def box13283_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram23_left.bind (run row13283Orientation.signs 5 0xb1a7ba54ba968465a964))).map Grid.toRows)
private def box13283_4_gram24_run0 : Option (Grid 12) := box13283_4_gram24_run0Rows.map Grid.ofRows
private theorem box13283_4_gram24_run0_eq : (box13283_4_gram23_left.bind (run row13283Orientation.signs 5 0xb1a7ba54ba968465a964)) = box13283_4_gram24_run0 := by decide +kernel

private theorem box13283_4_gram24_run : box13283_4_gram23_left.bind (run row13283Orientation.signs 5 0xb1a7ba54ba968465a964) = box13283_4_gram24_run0 :=
  box13283_4_gram24_run0_eq

private def box13283_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram24_run0 0 0 4 5 (76570603285805) false).map Grid.toRows)
private def box13283_4_gram24_left : Option (Grid 12) := box13283_4_gram24_leftRows.map Grid.ofRows
private theorem box13283_4_gram24_left_eq : splitChild? row13283Orientation.signs box13283_4_gram24_run0 0 0 4 5 (76570603285805) false = box13283_4_gram24_left := by decide +kernel

private def box13283_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram24_run0 0 0 4 5 (76570603285805) true).map Grid.toRows)
private def box13283_4_gram24_right : Option (Grid 12) := box13283_4_gram24_rightRows.map Grid.ofRows
private theorem box13283_4_gram24_right_eq : splitChild? row13283Orientation.signs box13283_4_gram24_run0 0 0 4 5 (76570603285805) true = box13283_4_gram24_right := by decide +kernel

private def box13283_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram24_left.bind (run row13283Orientation.signs 8 0x80658694865484926052504284204265))).map Grid.toRows)
private def box13283_4_gram25_run0 : Option (Grid 12) := box13283_4_gram25_run0Rows.map Grid.ofRows
private theorem box13283_4_gram25_run0_eq : (box13283_4_gram24_left.bind (run row13283Orientation.signs 8 0x80658694865484926052504284204265)) = box13283_4_gram25_run0 := by decide +kernel

private theorem box13283_4_gram25_run : box13283_4_gram24_left.bind (run row13283Orientation.signs 8 0x80658694865484926052504284204265) = box13283_4_gram25_run0 :=
  box13283_4_gram25_run0_eq

def box13283_4_gram25 : Tree 12 := .close 8 0x80658694865484926052504284204265
private theorem box13283_4_gram25_checked : box13283_4_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box13283_4_gram25_run (by decide +kernel)

private def box13283_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram24_right.bind (run row13283Orientation.signs 21 0x80424251403143214280213084203210426551b4215451424031b1a7849643a54285426551b4ba548654))).map Grid.toRows)
private def box13283_4_gram26_run0 : Option (Grid 12) := box13283_4_gram26_run0Rows.map Grid.ofRows
private theorem box13283_4_gram26_run0_eq : (box13283_4_gram24_right.bind (run row13283Orientation.signs 21 0x80424251403143214280213084203210426551b4215451424031b1a7849643a54285426551b4ba548654)) = box13283_4_gram26_run0 := by decide +kernel

private theorem box13283_4_gram26_run : box13283_4_gram24_right.bind (run row13283Orientation.signs 21 0x80424251403143214280213084203210426551b4215451424031b1a7849643a54285426551b4ba548654) = box13283_4_gram26_run0 :=
  box13283_4_gram26_run0_eq

def box13283_4_gram26 : Tree 12 := .close 21 0x80424251403143214280213084203210426551b4215451424031b1a7849643a54285426551b4ba548654
private theorem box13283_4_gram26_checked : box13283_4_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box13283_4_gram26_run (by decide +kernel)

def box13283_4_gram24 : Tree 12 := .split 5 0xb1a7ba54ba968465a964 4 5 (76570603285805) box13283_4_gram25 box13283_4_gram26
private theorem box13283_4_gram24_checked : box13283_4_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box13283_4_gram24_run box13283_4_gram24_left_eq box13283_4_gram24_right_eq box13283_4_gram25_checked box13283_4_gram26_checked

private def box13283_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram23_right.bind (run row13283Orientation.signs 16 0x439293824251432121303210216551b461545142b1a7ba96426561a4a964b654))).map Grid.toRows)
private def box13283_4_gram27_run0 : Option (Grid 12) := box13283_4_gram27_run0Rows.map Grid.ofRows
private theorem box13283_4_gram27_run0_eq : (box13283_4_gram23_right.bind (run row13283Orientation.signs 16 0x439293824251432121303210216551b461545142b1a7ba96426561a4a964b654)) = box13283_4_gram27_run0 := by decide +kernel

private theorem box13283_4_gram27_run : box13283_4_gram23_right.bind (run row13283Orientation.signs 16 0x439293824251432121303210216551b461545142b1a7ba96426561a4a964b654) = box13283_4_gram27_run0 :=
  box13283_4_gram27_run0_eq

def box13283_4_gram27 : Tree 12 := .close 16 0x439293824251432121303210216551b461545142b1a7ba96426561a4a964b654
private theorem box13283_4_gram27_checked : box13283_4_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box13283_4_gram27_run (by decide +kernel)

def box13283_4_gram23 : Tree 12 := .split 0 0x0 4 6 (-88303735957386) box13283_4_gram24 box13283_4_gram27
private theorem box13283_4_gram23_checked : box13283_4_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box13283_4_gram23_run box13283_4_gram23_left_eq box13283_4_gram23_right_eq box13283_4_gram24_checked box13283_4_gram27_checked

private def box13283_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram22_right.bind (run row13283Orientation.signs 7 0x84a54031a89643a5428551a48654))).map Grid.toRows)
private def box13283_4_gram28_run0 : Option (Grid 12) := box13283_4_gram28_run0Rows.map Grid.ofRows
private theorem box13283_4_gram28_run0_eq : (box13283_4_gram22_right.bind (run row13283Orientation.signs 7 0x84a54031a89643a5428551a48654)) = box13283_4_gram28_run0 := by decide +kernel

private theorem box13283_4_gram28_run : box13283_4_gram22_right.bind (run row13283Orientation.signs 7 0x84a54031a89643a5428551a48654) = box13283_4_gram28_run0 :=
  box13283_4_gram28_run0_eq

private def box13283_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram28_run0 0 0 4 6 (-88303735957386) false).map Grid.toRows)
private def box13283_4_gram28_left : Option (Grid 12) := box13283_4_gram28_leftRows.map Grid.ofRows
private theorem box13283_4_gram28_left_eq : splitChild? row13283Orientation.signs box13283_4_gram28_run0 0 0 4 6 (-88303735957386) false = box13283_4_gram28_left := by decide +kernel

private def box13283_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_4_gram28_run0 0 0 4 6 (-88303735957386) true).map Grid.toRows)
private def box13283_4_gram28_right : Option (Grid 12) := box13283_4_gram28_rightRows.map Grid.ofRows
private theorem box13283_4_gram28_right_eq : splitChild? row13283Orientation.signs box13283_4_gram28_run0 0 0 4 6 (-88303735957386) true = box13283_4_gram28_right := by decide +kernel

private def box13283_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram28_left.bind (run row13283Orientation.signs 9 0x849664858465869486548420849642658654))).map Grid.toRows)
private def box13283_4_gram29_run0 : Option (Grid 12) := box13283_4_gram29_run0Rows.map Grid.ofRows
private theorem box13283_4_gram29_run0_eq : (box13283_4_gram28_left.bind (run row13283Orientation.signs 9 0x849664858465869486548420849642658654)) = box13283_4_gram29_run0 := by decide +kernel

private theorem box13283_4_gram29_run : box13283_4_gram28_left.bind (run row13283Orientation.signs 9 0x849664858465869486548420849642658654) = box13283_4_gram29_run0 :=
  box13283_4_gram29_run0_eq

def box13283_4_gram29 : Tree 12 := .close 9 0x849664858465869486548420849642658654
private theorem box13283_4_gram29_checked : box13283_4_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box13283_4_gram29_run (by decide +kernel)

private def box13283_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram28_right.bind (run row13283Orientation.signs 8 0x82312130812032102154514242804265))).map Grid.toRows)
private def box13283_4_gram30_run0 : Option (Grid 12) := box13283_4_gram30_run0Rows.map Grid.ofRows
private theorem box13283_4_gram30_run0_eq : (box13283_4_gram28_right.bind (run row13283Orientation.signs 8 0x82312130812032102154514242804265)) = box13283_4_gram30_run0 := by decide +kernel

private theorem box13283_4_gram30_run : box13283_4_gram28_right.bind (run row13283Orientation.signs 8 0x82312130812032102154514242804265) = box13283_4_gram30_run0 :=
  box13283_4_gram30_run0_eq

def box13283_4_gram30 : Tree 12 := .close 8 0x82312130812032102154514242804265
private theorem box13283_4_gram30_checked : box13283_4_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box13283_4_gram30_run (by decide +kernel)

def box13283_4_gram28 : Tree 12 := .split 7 0x84a54031a89643a5428551a48654 4 6 (-88303735957386) box13283_4_gram29 box13283_4_gram30
private theorem box13283_4_gram28_checked : box13283_4_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box13283_4_gram28_run box13283_4_gram28_left_eq box13283_4_gram28_right_eq box13283_4_gram29_checked box13283_4_gram30_checked

def box13283_4_gram22 : Tree 12 := .split 3 0x403143a54285 4 5 (88303735957384) box13283_4_gram23 box13283_4_gram28
private theorem box13283_4_gram22_checked : box13283_4_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box13283_4_gram22_run box13283_4_gram22_left_eq box13283_4_gram22_right_eq box13283_4_gram23_checked box13283_4_gram28_checked

def box13283_4_gram16 : Tree 12 := .split 1 0xa964 4 5 (64837470614226) box13283_4_gram17 box13283_4_gram22
private theorem box13283_4_gram16_checked : box13283_4_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box13283_4_gram16_run box13283_4_gram16_left_eq box13283_4_gram16_right_eq box13283_4_gram17_checked box13283_4_gram22_checked

private def box13283_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram15_right.bind (run row13283Orientation.signs 32 0xa291a261a251a2412130321021b991a6a1b461b4b16491646152514242a1b1a751b6a1b461b4b9a4ba6464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a74265ba64a964b16464a9ba96429661a4a964))).map Grid.toRows)
private def box13283_4_gram31_run0 : Option (Grid 12) := box13283_4_gram31_run0Rows.map Grid.ofRows
private theorem box13283_4_gram31_run0_eq : (box13283_4_gram15_right.bind (run row13283Orientation.signs 32 0xa291a261a251a2412130321021b991a6a1b461b4b16491646152514242a1b1a751b6a1b461b4b9a4ba6464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a74265ba64a964b16464a9ba96429661a4a964)) = box13283_4_gram31_run0 := by decide +kernel

private def box13283_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram31_run0.bind (run row13283Orientation.signs 15 0xa291a261a251a2412130321021b991a6a1b461b4b16491646152514242a1))).map Grid.toRows)
private def box13283_4_gram31_run32 : Option (Grid 12) := box13283_4_gram31_run32Rows.map Grid.ofRows
private theorem box13283_4_gram31_run32_eq : (box13283_4_gram31_run0.bind (run row13283Orientation.signs 15 0xa291a261a251a2412130321021b991a6a1b461b4b16491646152514242a1)) = box13283_4_gram31_run32 := by decide +kernel

private theorem box13283_4_gram31_run : box13283_4_gram15_right.bind (run row13283Orientation.signs 47 0xa291a261a251a2412130321021b991a6a1b461b4b16491646152514242a1b1a751b6a1b461b4b9a4ba6464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a74265ba64a964b16464a9ba96429661a4a964) = box13283_4_gram31_run32 :=
  run_from_eq row13283Orientation.signs 32 15 0xa291a261a251a2412130321021b991a6a1b461b4b16491646152514242a1b1a751b6a1b461b4b9a4ba6464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a74265ba64a964b16464a9ba96429661a4a964 box13283_4_gram31_run0_eq (box13283_4_gram31_run32_eq)

def box13283_4_gram31 : Tree 12 := .close 47 0xa291a261a251a2412130321021b991a6a1b461b4b16491646152514242a1b1a751b6a1b461b4b9a4ba6464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a74265ba64a964b16464a9ba96429661a4a964
private theorem box13283_4_gram31_checked : box13283_4_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box13283_4_gram31_run (by decide +kernel)

def box13283_4_gram15 : Tree 12 := .split 1 0x4296 4 6 (-64837470614227) box13283_4_gram16 box13283_4_gram31
private theorem box13283_4_gram15_checked : box13283_4_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_4_gram15_run box13283_4_gram15_left_eq box13283_4_gram15_right_eq box13283_4_gram16_checked box13283_4_gram31_checked

def box13283_4_gram1 : Tree 12 := .split 0 0x0 4 6 (-111770001300544) box13283_4_gram2 box13283_4_gram15
private theorem box13283_4_gram1_checked : box13283_4_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_4_gram1_run box13283_4_gram1_left_eq box13283_4_gram1_right_eq box13283_4_gram2_checked box13283_4_gram15_checked

private def box13283_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_4_gram0_right.bind (run row13283Orientation.signs 24 0x823121303210218381a2a2412130321021a8a2412130321021a8a241428084a5403154a8a89643a54285a954a8548654))).map Grid.toRows)
private def box13283_4_gram32_run0 : Option (Grid 12) := box13283_4_gram32_run0Rows.map Grid.ofRows
private theorem box13283_4_gram32_run0_eq : (box13283_4_gram0_right.bind (run row13283Orientation.signs 24 0x823121303210218381a2a2412130321021a8a2412130321021a8a241428084a5403154a8a89643a54285a954a8548654)) = box13283_4_gram32_run0 := by decide +kernel

private theorem box13283_4_gram32_run : box13283_4_gram0_right.bind (run row13283Orientation.signs 24 0x823121303210218381a2a2412130321021a8a2412130321021a8a241428084a5403154a8a89643a54285a954a8548654) = box13283_4_gram32_run0 :=
  box13283_4_gram32_run0_eq

def box13283_4_gram32 : Tree 12 := .close 24 0x823121303210218381a2a2412130321021a8a2412130321021a8a241428084a5403154a8a89643a54285a954a8548654
private theorem box13283_4_gram32_checked : box13283_4_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_4_gram32_run (by decide +kernel)

def box13283_4_gram0 : Tree 12 := .split 17 0x61206052213032105062605221303210506260524031213032109582506221303210 4 5 (111770001300543) box13283_4_gram1 box13283_4_gram32
private theorem box13283_4_gram0_checked : box13283_4_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_4_start = true :=
  Tree.checkToFrom_split_eq box13283_4_gram0_run box13283_4_gram0_left_eq box13283_4_gram0_right_eq box13283_4_gram1_checked box13283_4_gram32_checked

def box13283_4 : CoherenceTree 12 := .box box13283_4_gram0

theorem box13283_4_checked : box13283_4.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box13283_4_gram0)
    box13283_4_start_eq box13283_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
