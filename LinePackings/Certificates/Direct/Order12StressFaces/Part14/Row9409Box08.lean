module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box9409_8_start : Option (Grid 12) := box9409_8_startRows.map Grid.ofRows
private theorem box9409_8_start_eq : (some (angleStart row9409Pattern row9409Cuts (206743370393976, 207112806300908))) = box9409_8_start := by decide +kernel

private def box9409_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_start.bind (run row9409Orientation.signs 2 0x50423270))).map Grid.toRows)
private def box9409_8_gram0_run0 : Option (Grid 12) := box9409_8_gram0_run0Rows.map Grid.ofRows
private theorem box9409_8_gram0_run0_eq : (box9409_8_start.bind (run row9409Orientation.signs 2 0x50423270)) = box9409_8_gram0_run0 := by decide +kernel

private theorem box9409_8_gram0_run : box9409_8_start.bind (run row9409Orientation.signs 2 0x50423270) = box9409_8_gram0_run0 :=
  box9409_8_gram0_run0_eq

private def box9409_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram0_run0 0 0 5 6 (113614069839818) false).map Grid.toRows)
private def box9409_8_gram0_left : Option (Grid 12) := box9409_8_gram0_leftRows.map Grid.ofRows
private theorem box9409_8_gram0_left_eq : splitChild? row9409Orientation.signs box9409_8_gram0_run0 0 0 5 6 (113614069839818) false = box9409_8_gram0_left := by decide +kernel

private def box9409_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram0_run0 0 0 5 6 (113614069839818) true).map Grid.toRows)
private def box9409_8_gram0_right : Option (Grid 12) := box9409_8_gram0_rightRows.map Grid.ofRows
private theorem box9409_8_gram0_right_eq : splitChild? row9409Orientation.signs box9409_8_gram0_run0 0 0 5 6 (113614069839818) true = box9409_8_gram0_right := by decide +kernel

private def box9409_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram0_left.bind (run row9409Orientation.signs 26 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box9409_8_gram1_run0 : Option (Grid 12) := box9409_8_gram1_run0Rows.map Grid.ofRows
private theorem box9409_8_gram1_run0_eq : (box9409_8_gram0_left.bind (run row9409Orientation.signs 26 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380)) = box9409_8_gram1_run0 := by decide +kernel

private theorem box9409_8_gram1_run : box9409_8_gram0_left.bind (run row9409Orientation.signs 26 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380) = box9409_8_gram1_run0 :=
  box9409_8_gram1_run0_eq

private def box9409_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram1_run0 0 0 6 9 (-116833522949415) false).map Grid.toRows)
private def box9409_8_gram1_left : Option (Grid 12) := box9409_8_gram1_leftRows.map Grid.ofRows
private theorem box9409_8_gram1_left_eq : splitChild? row9409Orientation.signs box9409_8_gram1_run0 0 0 6 9 (-116833522949415) false = box9409_8_gram1_left := by decide +kernel

private def box9409_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram1_run0 0 0 6 9 (-116833522949415) true).map Grid.toRows)
private def box9409_8_gram1_right : Option (Grid 12) := box9409_8_gram1_rightRows.map Grid.ofRows
private theorem box9409_8_gram1_right_eq : splitChild? row9409Orientation.signs box9409_8_gram1_run0 0 0 6 9 (-116833522949415) true = box9409_8_gram1_right := by decide +kernel

private def box9409_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram1_left.bind (run row9409Orientation.signs 4 0x21308143324086a9))).map Grid.toRows)
private def box9409_8_gram2_run0 : Option (Grid 12) := box9409_8_gram2_run0Rows.map Grid.ofRows
private theorem box9409_8_gram2_run0_eq : (box9409_8_gram1_left.bind (run row9409Orientation.signs 4 0x21308143324086a9)) = box9409_8_gram2_run0 := by decide +kernel

private theorem box9409_8_gram2_run : box9409_8_gram1_left.bind (run row9409Orientation.signs 4 0x21308143324086a9) = box9409_8_gram2_run0 :=
  box9409_8_gram2_run0_eq

private def box9409_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram2_run0 0 0 5 6 (67922552118955) false).map Grid.toRows)
private def box9409_8_gram2_left : Option (Grid 12) := box9409_8_gram2_leftRows.map Grid.ofRows
private theorem box9409_8_gram2_left_eq : splitChild? row9409Orientation.signs box9409_8_gram2_run0 0 0 5 6 (67922552118955) false = box9409_8_gram2_left := by decide +kernel

private def box9409_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram2_run0 0 0 5 6 (67922552118955) true).map Grid.toRows)
private def box9409_8_gram2_right : Option (Grid 12) := box9409_8_gram2_rightRows.map Grid.ofRows
private theorem box9409_8_gram2_right_eq : splitChild? row9409Orientation.signs box9409_8_gram2_run0 0 0 5 6 (67922552118955) true = box9409_8_gram2_right := by decide +kernel

private def box9409_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram2_left.bind (run row9409Orientation.signs 17 0x4082804282314031438021304310321021844082817282a9a265926565a282a6a265))).map Grid.toRows)
private def box9409_8_gram3_run0 : Option (Grid 12) := box9409_8_gram3_run0Rows.map Grid.ofRows
private theorem box9409_8_gram3_run0_eq : (box9409_8_gram2_left.bind (run row9409Orientation.signs 17 0x4082804282314031438021304310321021844082817282a9a265926565a282a6a265)) = box9409_8_gram3_run0 := by decide +kernel

private theorem box9409_8_gram3_run : box9409_8_gram2_left.bind (run row9409Orientation.signs 17 0x4082804282314031438021304310321021844082817282a9a265926565a282a6a265) = box9409_8_gram3_run0 :=
  box9409_8_gram3_run0_eq

def box9409_8_gram3 : Tree 12 := .close 17 0x4082804282314031438021304310321021844082817282a9a265926565a282a6a265
private theorem box9409_8_gram3_checked : box9409_8_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_8_gram3_run (by decide +kernel)

private theorem box9409_8_gram4_run : box9409_8_gram2_right.bind (run row9409Orientation.signs 0 0x0) = box9409_8_gram2_right :=
  run_from_zero row9409Orientation.signs 0 box9409_8_gram2_right

private def box9409_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram2_right 0 0 6 9 (-160850329794508) false).map Grid.toRows)
private def box9409_8_gram4_left : Option (Grid 12) := box9409_8_gram4_leftRows.map Grid.ofRows
private theorem box9409_8_gram4_left_eq : splitChild? row9409Orientation.signs box9409_8_gram2_right 0 0 6 9 (-160850329794508) false = box9409_8_gram4_left := by decide +kernel

private def box9409_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram2_right 0 0 6 9 (-160850329794508) true).map Grid.toRows)
private def box9409_8_gram4_right : Option (Grid 12) := box9409_8_gram4_rightRows.map Grid.ofRows
private theorem box9409_8_gram4_right_eq : splitChild? row9409Orientation.signs box9409_8_gram2_right 0 0 6 9 (-160850329794508) true = box9409_8_gram4_right := by decide +kernel

private def box9409_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram4_left.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_8_gram5_run0 : Option (Grid 12) := box9409_8_gram5_run0Rows.map Grid.ofRows
private theorem box9409_8_gram5_run0_eq : (box9409_8_gram4_left.bind (run row9409Orientation.signs 1 0x9065)) = box9409_8_gram5_run0 := by decide +kernel

private theorem box9409_8_gram5_run : box9409_8_gram4_left.bind (run row9409Orientation.signs 1 0x9065) = box9409_8_gram5_run0 :=
  box9409_8_gram5_run0_eq

def box9409_8_gram5 : Tree 12 := .close 1 0x9065
private theorem box9409_8_gram5_checked : box9409_8_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box9409_8_gram5_run (by decide +kernel)

private theorem box9409_8_gram6_run : box9409_8_gram4_right.bind (run row9409Orientation.signs 0 0x0) = box9409_8_gram4_right :=
  run_from_zero row9409Orientation.signs 0 box9409_8_gram4_right

private def box9409_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram4_right 0 0 5 6 (90768310979386) false).map Grid.toRows)
private def box9409_8_gram6_left : Option (Grid 12) := box9409_8_gram6_leftRows.map Grid.ofRows
private theorem box9409_8_gram6_left_eq : splitChild? row9409Orientation.signs box9409_8_gram4_right 0 0 5 6 (90768310979386) false = box9409_8_gram6_left := by decide +kernel

private def box9409_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram4_right 0 0 5 6 (90768310979386) true).map Grid.toRows)
private def box9409_8_gram6_right : Option (Grid 12) := box9409_8_gram6_rightRows.map Grid.ofRows
private theorem box9409_8_gram6_right_eq : splitChild? row9409Orientation.signs box9409_8_gram4_right 0 0 5 6 (90768310979386) true = box9409_8_gram6_right := by decide +kernel

private def box9409_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram6_left.bind (run row9409Orientation.signs 6 0x82a982a697657465a2659265))).map Grid.toRows)
private def box9409_8_gram7_run0 : Option (Grid 12) := box9409_8_gram7_run0Rows.map Grid.ofRows
private theorem box9409_8_gram7_run0_eq : (box9409_8_gram6_left.bind (run row9409Orientation.signs 6 0x82a982a697657465a2659265)) = box9409_8_gram7_run0 := by decide +kernel

private theorem box9409_8_gram7_run : box9409_8_gram6_left.bind (run row9409Orientation.signs 6 0x82a982a697657465a2659265) = box9409_8_gram7_run0 :=
  box9409_8_gram7_run0_eq

private def box9409_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram7_run0 0 0 6 9 (-138841926371962) false).map Grid.toRows)
private def box9409_8_gram7_left : Option (Grid 12) := box9409_8_gram7_leftRows.map Grid.ofRows
private theorem box9409_8_gram7_left_eq : splitChild? row9409Orientation.signs box9409_8_gram7_run0 0 0 6 9 (-138841926371962) false = box9409_8_gram7_left := by decide +kernel

private def box9409_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram7_run0 0 0 6 9 (-138841926371962) true).map Grid.toRows)
private def box9409_8_gram7_right : Option (Grid 12) := box9409_8_gram7_rightRows.map Grid.ofRows
private theorem box9409_8_gram7_right_eq : splitChild? row9409Orientation.signs box9409_8_gram7_run0 0 0 6 9 (-138841926371962) true = box9409_8_gram7_right := by decide +kernel

private def box9409_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram7_left.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_8_gram8_run0 : Option (Grid 12) := box9409_8_gram8_run0Rows.map Grid.ofRows
private theorem box9409_8_gram8_run0_eq : (box9409_8_gram7_left.bind (run row9409Orientation.signs 1 0x9065)) = box9409_8_gram8_run0 := by decide +kernel

private theorem box9409_8_gram8_run : box9409_8_gram7_left.bind (run row9409Orientation.signs 1 0x9065) = box9409_8_gram8_run0 :=
  box9409_8_gram8_run0_eq

def box9409_8_gram8 : Tree 12 := .close 1 0x9065
private theorem box9409_8_gram8_checked : box9409_8_gram8.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box9409_8_gram8_run (by decide +kernel)

private def box9409_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram7_right.bind (run row9409Orientation.signs 14 0x40737043438270824082874280428732823121303210217474b9b496))).map Grid.toRows)
private def box9409_8_gram9_run0 : Option (Grid 12) := box9409_8_gram9_run0Rows.map Grid.ofRows
private theorem box9409_8_gram9_run0_eq : (box9409_8_gram7_right.bind (run row9409Orientation.signs 14 0x40737043438270824082874280428732823121303210217474b9b496)) = box9409_8_gram9_run0 := by decide +kernel

private theorem box9409_8_gram9_run : box9409_8_gram7_right.bind (run row9409Orientation.signs 14 0x40737043438270824082874280428732823121303210217474b9b496) = box9409_8_gram9_run0 :=
  box9409_8_gram9_run0_eq

def box9409_8_gram9 : Tree 12 := .close 14 0x40737043438270824082874280428732823121303210217474b9b496
private theorem box9409_8_gram9_checked : box9409_8_gram9.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box9409_8_gram9_run (by decide +kernel)

def box9409_8_gram7 : Tree 12 := .split 6 0x82a982a697657465a2659265 6 9 (-138841926371962) box9409_8_gram8 box9409_8_gram9
private theorem box9409_8_gram7_checked : box9409_8_gram7.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box9409_8_gram7_run box9409_8_gram7_left_eq box9409_8_gram7_right_eq box9409_8_gram8_checked box9409_8_gram9_checked

private def box9409_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram6_right.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_8_gram10_run0 : Option (Grid 12) := box9409_8_gram10_run0Rows.map Grid.ofRows
private theorem box9409_8_gram10_run0_eq : (box9409_8_gram6_right.bind (run row9409Orientation.signs 1 0x9065)) = box9409_8_gram10_run0 := by decide +kernel

private theorem box9409_8_gram10_run : box9409_8_gram6_right.bind (run row9409Orientation.signs 1 0x9065) = box9409_8_gram10_run0 :=
  box9409_8_gram10_run0_eq

def box9409_8_gram10 : Tree 12 := .close 1 0x9065
private theorem box9409_8_gram10_checked : box9409_8_gram10.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box9409_8_gram10_run (by decide +kernel)

def box9409_8_gram6 : Tree 12 := .split 0 0x0 5 6 (90768310979386) box9409_8_gram7 box9409_8_gram10
private theorem box9409_8_gram6_checked : box9409_8_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box9409_8_gram6_run box9409_8_gram6_left_eq box9409_8_gram6_right_eq box9409_8_gram7_checked box9409_8_gram10_checked

def box9409_8_gram4 : Tree 12 := .split 0 0x0 6 9 (-160850329794508) box9409_8_gram5 box9409_8_gram6
private theorem box9409_8_gram4_checked : box9409_8_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box9409_8_gram4_run box9409_8_gram4_left_eq box9409_8_gram4_right_eq box9409_8_gram5_checked box9409_8_gram6_checked

def box9409_8_gram2 : Tree 12 := .split 4 0x21308143324086a9 5 6 (67922552118955) box9409_8_gram3 box9409_8_gram4
private theorem box9409_8_gram2_checked : box9409_8_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box9409_8_gram2_run box9409_8_gram2_left_eq box9409_8_gram2_right_eq box9409_8_gram3_checked box9409_8_gram4_checked

private def box9409_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram1_right.bind (run row9409Orientation.signs 10 0x8241213060848694916481434031438032404310))).map Grid.toRows)
private def box9409_8_gram11_run0 : Option (Grid 12) := box9409_8_gram11_run0Rows.map Grid.ofRows
private theorem box9409_8_gram11_run0_eq : (box9409_8_gram1_right.bind (run row9409Orientation.signs 10 0x8241213060848694916481434031438032404310)) = box9409_8_gram11_run0 := by decide +kernel

private theorem box9409_8_gram11_run : box9409_8_gram1_right.bind (run row9409Orientation.signs 10 0x8241213060848694916481434031438032404310) = box9409_8_gram11_run0 :=
  box9409_8_gram11_run0_eq

private def box9409_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram11_run0 0 0 5 6 (67922552118955) false).map Grid.toRows)
private def box9409_8_gram11_left : Option (Grid 12) := box9409_8_gram11_leftRows.map Grid.ofRows
private theorem box9409_8_gram11_left_eq : splitChild? row9409Orientation.signs box9409_8_gram11_run0 0 0 5 6 (67922552118955) false = box9409_8_gram11_left := by decide +kernel

private def box9409_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram11_run0 0 0 5 6 (67922552118955) true).map Grid.toRows)
private def box9409_8_gram11_right : Option (Grid 12) := box9409_8_gram11_rightRows.map Grid.ofRows
private theorem box9409_8_gram11_right_eq : splitChild? row9409Orientation.signs box9409_8_gram11_run0 0 0 5 6 (67922552118955) true = box9409_8_gram11_right := by decide +kernel

private def box9409_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram11_left.bind (run row9409Orientation.signs 7 0xa26565a2a26565a2a26565a2a265))).map Grid.toRows)
private def box9409_8_gram12_run0 : Option (Grid 12) := box9409_8_gram12_run0Rows.map Grid.ofRows
private theorem box9409_8_gram12_run0_eq : (box9409_8_gram11_left.bind (run row9409Orientation.signs 7 0xa26565a2a26565a2a26565a2a265)) = box9409_8_gram12_run0 := by decide +kernel

private theorem box9409_8_gram12_run : box9409_8_gram11_left.bind (run row9409Orientation.signs 7 0xa26565a2a26565a2a26565a2a265) = box9409_8_gram12_run0 :=
  box9409_8_gram12_run0_eq

def box9409_8_gram12 : Tree 12 := .close 7 0xa26565a2a26565a2a26565a2a265
private theorem box9409_8_gram12_checked : box9409_8_gram12.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box9409_8_gram12_run (by decide +kernel)

private theorem box9409_8_gram13_run : box9409_8_gram11_right.bind (run row9409Orientation.signs 0 0x0) = box9409_8_gram11_right :=
  run_from_zero row9409Orientation.signs 0 box9409_8_gram11_right

private def box9409_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram11_right 0 0 6 9 (-71693881273669) false).map Grid.toRows)
private def box9409_8_gram13_left : Option (Grid 12) := box9409_8_gram13_leftRows.map Grid.ofRows
private theorem box9409_8_gram13_left_eq : splitChild? row9409Orientation.signs box9409_8_gram11_right 0 0 6 9 (-71693881273669) false = box9409_8_gram13_left := by decide +kernel

private def box9409_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram11_right 0 0 6 9 (-71693881273669) true).map Grid.toRows)
private def box9409_8_gram13_right : Option (Grid 12) := box9409_8_gram13_rightRows.map Grid.ofRows
private theorem box9409_8_gram13_right_eq : splitChild? row9409Orientation.signs box9409_8_gram11_right 0 0 6 9 (-71693881273669) true = box9409_8_gram13_right := by decide +kernel

private theorem box9409_8_gram14_run : box9409_8_gram13_left.bind (run row9409Orientation.signs 0 0x0) = box9409_8_gram13_left :=
  run_from_zero row9409Orientation.signs 0 box9409_8_gram13_left

private def box9409_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram13_left 0 0 5 6 (90768310979386) false).map Grid.toRows)
private def box9409_8_gram14_left : Option (Grid 12) := box9409_8_gram14_leftRows.map Grid.ofRows
private theorem box9409_8_gram14_left_eq : splitChild? row9409Orientation.signs box9409_8_gram13_left 0 0 5 6 (90768310979386) false = box9409_8_gram14_left := by decide +kernel

private def box9409_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram13_left 0 0 5 6 (90768310979386) true).map Grid.toRows)
private def box9409_8_gram14_right : Option (Grid 12) := box9409_8_gram14_rightRows.map Grid.ofRows
private theorem box9409_8_gram14_right_eq : splitChild? row9409Orientation.signs box9409_8_gram13_left 0 0 5 6 (90768310979386) true = box9409_8_gram14_right := by decide +kernel

private def box9409_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram14_left.bind (run row9409Orientation.signs 3 0xa06282a6a265))).map Grid.toRows)
private def box9409_8_gram15_run0 : Option (Grid 12) := box9409_8_gram15_run0Rows.map Grid.ofRows
private theorem box9409_8_gram15_run0_eq : (box9409_8_gram14_left.bind (run row9409Orientation.signs 3 0xa06282a6a265)) = box9409_8_gram15_run0 := by decide +kernel

private theorem box9409_8_gram15_run : box9409_8_gram14_left.bind (run row9409Orientation.signs 3 0xa06282a6a265) = box9409_8_gram15_run0 :=
  box9409_8_gram15_run0_eq

private def box9409_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram15_run0 0 0 6 9 (-94263702111542) false).map Grid.toRows)
private def box9409_8_gram15_left : Option (Grid 12) := box9409_8_gram15_leftRows.map Grid.ofRows
private theorem box9409_8_gram15_left_eq : splitChild? row9409Orientation.signs box9409_8_gram15_run0 0 0 6 9 (-94263702111542) false = box9409_8_gram15_left := by decide +kernel

private def box9409_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram15_run0 0 0 6 9 (-94263702111542) true).map Grid.toRows)
private def box9409_8_gram15_right : Option (Grid 12) := box9409_8_gram15_rightRows.map Grid.ofRows
private theorem box9409_8_gram15_right_eq : splitChild? row9409Orientation.signs box9409_8_gram15_run0 0 0 6 9 (-94263702111542) true = box9409_8_gram15_right := by decide +kernel

private def box9409_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram15_left.bind (run row9409Orientation.signs 4 0xb194a4b9b496a496))).map Grid.toRows)
private def box9409_8_gram16_run0 : Option (Grid 12) := box9409_8_gram16_run0Rows.map Grid.ofRows
private theorem box9409_8_gram16_run0_eq : (box9409_8_gram15_left.bind (run row9409Orientation.signs 4 0xb194a4b9b496a496)) = box9409_8_gram16_run0 := by decide +kernel

private theorem box9409_8_gram16_run : box9409_8_gram15_left.bind (run row9409Orientation.signs 4 0xb194a4b9b496a496) = box9409_8_gram16_run0 :=
  box9409_8_gram16_run0_eq

private def box9409_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram16_run0 0 0 5 6 (79345431549170) false).map Grid.toRows)
private def box9409_8_gram16_left : Option (Grid 12) := box9409_8_gram16_leftRows.map Grid.ofRows
private theorem box9409_8_gram16_left_eq : splitChild? row9409Orientation.signs box9409_8_gram16_run0 0 0 5 6 (79345431549170) false = box9409_8_gram16_left := by decide +kernel

private def box9409_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram16_run0 0 0 5 6 (79345431549170) true).map Grid.toRows)
private def box9409_8_gram16_right : Option (Grid 12) := box9409_8_gram16_rightRows.map Grid.ofRows
private theorem box9409_8_gram16_right_eq : splitChild? row9409Orientation.signs box9409_8_gram16_run0 0 0 5 6 (79345431549170) true = box9409_8_gram16_right := by decide +kernel

private def box9409_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram16_left.bind (run row9409Orientation.signs 2 0xa062a265))).map Grid.toRows)
private def box9409_8_gram17_run0 : Option (Grid 12) := box9409_8_gram17_run0Rows.map Grid.ofRows
private theorem box9409_8_gram17_run0_eq : (box9409_8_gram16_left.bind (run row9409Orientation.signs 2 0xa062a265)) = box9409_8_gram17_run0 := by decide +kernel

private theorem box9409_8_gram17_run : box9409_8_gram16_left.bind (run row9409Orientation.signs 2 0xa062a265) = box9409_8_gram17_run0 :=
  box9409_8_gram17_run0_eq

private def box9409_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram17_run0 0 0 6 9 (-105548612530479) false).map Grid.toRows)
private def box9409_8_gram17_left : Option (Grid 12) := box9409_8_gram17_leftRows.map Grid.ofRows
private theorem box9409_8_gram17_left_eq : splitChild? row9409Orientation.signs box9409_8_gram17_run0 0 0 6 9 (-105548612530479) false = box9409_8_gram17_left := by decide +kernel

private def box9409_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram17_run0 0 0 6 9 (-105548612530479) true).map Grid.toRows)
private def box9409_8_gram17_right : Option (Grid 12) := box9409_8_gram17_rightRows.map Grid.ofRows
private theorem box9409_8_gram17_right_eq : splitChild? row9409Orientation.signs box9409_8_gram17_run0 0 0 6 9 (-105548612530479) true = box9409_8_gram17_right := by decide +kernel

private def box9409_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram17_left.bind (run row9409Orientation.signs 3 0x431040a8a496))).map Grid.toRows)
private def box9409_8_gram18_run0 : Option (Grid 12) := box9409_8_gram18_run0Rows.map Grid.ofRows
private theorem box9409_8_gram18_run0_eq : (box9409_8_gram17_left.bind (run row9409Orientation.signs 3 0x431040a8a496)) = box9409_8_gram18_run0 := by decide +kernel

private theorem box9409_8_gram18_run : box9409_8_gram17_left.bind (run row9409Orientation.signs 3 0x431040a8a496) = box9409_8_gram18_run0 :=
  box9409_8_gram18_run0_eq

def box9409_8_gram18 : Tree 12 := .close 3 0x431040a8a496
private theorem box9409_8_gram18_checked : box9409_8_gram18.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box9409_8_gram18_run (by decide +kernel)

private def box9409_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram17_right.bind (run row9409Orientation.signs 3 0x431040a8a496))).map Grid.toRows)
private def box9409_8_gram19_run0 : Option (Grid 12) := box9409_8_gram19_run0Rows.map Grid.ofRows
private theorem box9409_8_gram19_run0_eq : (box9409_8_gram17_right.bind (run row9409Orientation.signs 3 0x431040a8a496)) = box9409_8_gram19_run0 := by decide +kernel

private theorem box9409_8_gram19_run : box9409_8_gram17_right.bind (run row9409Orientation.signs 3 0x431040a8a496) = box9409_8_gram19_run0 :=
  box9409_8_gram19_run0_eq

def box9409_8_gram19 : Tree 12 := .close 3 0x431040a8a496
private theorem box9409_8_gram19_checked : box9409_8_gram19.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box9409_8_gram19_run (by decide +kernel)

def box9409_8_gram17 : Tree 12 := .split 2 0xa062a265 6 9 (-105548612530479) box9409_8_gram18 box9409_8_gram19
private theorem box9409_8_gram17_checked : box9409_8_gram17.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box9409_8_gram17_run box9409_8_gram17_left_eq box9409_8_gram17_right_eq box9409_8_gram18_checked box9409_8_gram19_checked

private def box9409_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram16_right.bind (run row9409Orientation.signs 30 0x4073438270824082874280428732703282312130321021a6a184a1b28172a1528742824121303210b2765176217476b974b982a99765a26592655164))).map Grid.toRows)
private def box9409_8_gram20_run0 : Option (Grid 12) := box9409_8_gram20_run0Rows.map Grid.ofRows
private theorem box9409_8_gram20_run0_eq : (box9409_8_gram16_right.bind (run row9409Orientation.signs 30 0x4073438270824082874280428732703282312130321021a6a184a1b28172a1528742824121303210b2765176217476b974b982a99765a26592655164)) = box9409_8_gram20_run0 := by decide +kernel

private theorem box9409_8_gram20_run : box9409_8_gram16_right.bind (run row9409Orientation.signs 30 0x4073438270824082874280428732703282312130321021a6a184a1b28172a1528742824121303210b2765176217476b974b982a99765a26592655164) = box9409_8_gram20_run0 :=
  box9409_8_gram20_run0_eq

def box9409_8_gram20 : Tree 12 := .close 30 0x4073438270824082874280428732703282312130321021a6a184a1b28172a1528742824121303210b2765176217476b974b982a99765a26592655164
private theorem box9409_8_gram20_checked : box9409_8_gram20.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box9409_8_gram20_run (by decide +kernel)

def box9409_8_gram16 : Tree 12 := .split 4 0xb194a4b9b496a496 5 6 (79345431549170) box9409_8_gram17 box9409_8_gram20
private theorem box9409_8_gram16_checked : box9409_8_gram16.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box9409_8_gram16_run box9409_8_gram16_left_eq box9409_8_gram16_right_eq box9409_8_gram17_checked box9409_8_gram20_checked

private def box9409_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram15_right.bind (run row9409Orientation.signs 8 0x40314380431040a8a496a48686a9a965))).map Grid.toRows)
private def box9409_8_gram21_run0 : Option (Grid 12) := box9409_8_gram21_run0Rows.map Grid.ofRows
private theorem box9409_8_gram21_run0_eq : (box9409_8_gram15_right.bind (run row9409Orientation.signs 8 0x40314380431040a8a496a48686a9a965)) = box9409_8_gram21_run0 := by decide +kernel

private theorem box9409_8_gram21_run : box9409_8_gram15_right.bind (run row9409Orientation.signs 8 0x40314380431040a8a496a48686a9a965) = box9409_8_gram21_run0 :=
  box9409_8_gram21_run0_eq

def box9409_8_gram21 : Tree 12 := .close 8 0x40314380431040a8a496a48686a9a965
private theorem box9409_8_gram21_checked : box9409_8_gram21.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box9409_8_gram21_run (by decide +kernel)

def box9409_8_gram15 : Tree 12 := .split 3 0xa06282a6a265 6 9 (-94263702111542) box9409_8_gram16 box9409_8_gram21
private theorem box9409_8_gram15_checked : box9409_8_gram15.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box9409_8_gram15_run box9409_8_gram15_left_eq box9409_8_gram15_right_eq box9409_8_gram16_checked box9409_8_gram21_checked

private def box9409_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram14_right.bind (run row9409Orientation.signs 4 0xa06282a6a2656052))).map Grid.toRows)
private def box9409_8_gram22_run0 : Option (Grid 12) := box9409_8_gram22_run0Rows.map Grid.ofRows
private theorem box9409_8_gram22_run0_eq : (box9409_8_gram14_right.bind (run row9409Orientation.signs 4 0xa06282a6a2656052)) = box9409_8_gram22_run0 := by decide +kernel

private theorem box9409_8_gram22_run : box9409_8_gram14_right.bind (run row9409Orientation.signs 4 0xa06282a6a2656052) = box9409_8_gram22_run0 :=
  box9409_8_gram22_run0_eq

private def box9409_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram22_run0 0 0 6 9 (-94263702111542) false).map Grid.toRows)
private def box9409_8_gram22_left : Option (Grid 12) := box9409_8_gram22_leftRows.map Grid.ofRows
private theorem box9409_8_gram22_left_eq : splitChild? row9409Orientation.signs box9409_8_gram22_run0 0 0 6 9 (-94263702111542) false = box9409_8_gram22_left := by decide +kernel

private def box9409_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram22_run0 0 0 6 9 (-94263702111542) true).map Grid.toRows)
private def box9409_8_gram22_right : Option (Grid 12) := box9409_8_gram22_rightRows.map Grid.ofRows
private theorem box9409_8_gram22_right_eq : splitChild? row9409Orientation.signs box9409_8_gram22_run0 0 0 6 9 (-94263702111542) true = box9409_8_gram22_right := by decide +kernel

private def box9409_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram22_left.bind (run row9409Orientation.signs 16 0x8240421021844082817282312130321021748143438274b982a9b49697659265))).map Grid.toRows)
private def box9409_8_gram23_run0 : Option (Grid 12) := box9409_8_gram23_run0Rows.map Grid.ofRows
private theorem box9409_8_gram23_run0_eq : (box9409_8_gram22_left.bind (run row9409Orientation.signs 16 0x8240421021844082817282312130321021748143438274b982a9b49697659265)) = box9409_8_gram23_run0 := by decide +kernel

private theorem box9409_8_gram23_run : box9409_8_gram22_left.bind (run row9409Orientation.signs 16 0x8240421021844082817282312130321021748143438274b982a9b49697659265) = box9409_8_gram23_run0 :=
  box9409_8_gram23_run0_eq

def box9409_8_gram23 : Tree 12 := .close 16 0x8240421021844082817282312130321021748143438274b982a9b49697659265
private theorem box9409_8_gram23_checked : box9409_8_gram23.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box9409_8_gram23_run (by decide +kernel)

private def box9409_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram22_right.bind (run row9409Orientation.signs 5 0x431040a8a496a4b9b496))).map Grid.toRows)
private def box9409_8_gram24_run0 : Option (Grid 12) := box9409_8_gram24_run0Rows.map Grid.ofRows
private theorem box9409_8_gram24_run0_eq : (box9409_8_gram22_right.bind (run row9409Orientation.signs 5 0x431040a8a496a4b9b496)) = box9409_8_gram24_run0 := by decide +kernel

private theorem box9409_8_gram24_run : box9409_8_gram22_right.bind (run row9409Orientation.signs 5 0x431040a8a496a4b9b496) = box9409_8_gram24_run0 :=
  box9409_8_gram24_run0_eq

def box9409_8_gram24 : Tree 12 := .close 5 0x431040a8a496a4b9b496
private theorem box9409_8_gram24_checked : box9409_8_gram24.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box9409_8_gram24_run (by decide +kernel)

def box9409_8_gram22 : Tree 12 := .split 4 0xa06282a6a2656052 6 9 (-94263702111542) box9409_8_gram23 box9409_8_gram24
private theorem box9409_8_gram22_checked : box9409_8_gram22.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box9409_8_gram22_run box9409_8_gram22_left_eq box9409_8_gram22_right_eq box9409_8_gram23_checked box9409_8_gram24_checked

def box9409_8_gram14 : Tree 12 := .split 0 0x0 5 6 (90768310979386) box9409_8_gram15 box9409_8_gram22
private theorem box9409_8_gram14_checked : box9409_8_gram14.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box9409_8_gram14_run box9409_8_gram14_left_eq box9409_8_gram14_right_eq box9409_8_gram15_checked box9409_8_gram22_checked

private def box9409_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram13_right.bind (run row9409Orientation.signs 8 0x65a965a885a68596a986968486a98694))).map Grid.toRows)
private def box9409_8_gram25_run0 : Option (Grid 12) := box9409_8_gram25_run0Rows.map Grid.ofRows
private theorem box9409_8_gram25_run0_eq : (box9409_8_gram13_right.bind (run row9409Orientation.signs 8 0x65a965a885a68596a986968486a98694)) = box9409_8_gram25_run0 := by decide +kernel

private theorem box9409_8_gram25_run : box9409_8_gram13_right.bind (run row9409Orientation.signs 8 0x65a965a885a68596a986968486a98694) = box9409_8_gram25_run0 :=
  box9409_8_gram25_run0_eq

def box9409_8_gram25 : Tree 12 := .close 8 0x65a965a885a68596a986968486a98694
private theorem box9409_8_gram25_checked : box9409_8_gram25.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box9409_8_gram25_run (by decide +kernel)

def box9409_8_gram13 : Tree 12 := .split 0 0x0 6 9 (-71693881273669) box9409_8_gram14 box9409_8_gram25
private theorem box9409_8_gram13_checked : box9409_8_gram13.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box9409_8_gram13_run box9409_8_gram13_left_eq box9409_8_gram13_right_eq box9409_8_gram14_checked box9409_8_gram25_checked

def box9409_8_gram11 : Tree 12 := .split 10 0x8241213060848694916481434031438032404310 5 6 (67922552118955) box9409_8_gram12 box9409_8_gram13
private theorem box9409_8_gram11_checked : box9409_8_gram11.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box9409_8_gram11_run box9409_8_gram11_left_eq box9409_8_gram11_right_eq box9409_8_gram12_checked box9409_8_gram13_checked

def box9409_8_gram1 : Tree 12 := .split 26 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380 6 9 (-116833522949415) box9409_8_gram2 box9409_8_gram11
private theorem box9409_8_gram1_checked : box9409_8_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_8_gram1_run box9409_8_gram1_left_eq box9409_8_gram1_right_eq box9409_8_gram2_checked box9409_8_gram11_checked

private def box9409_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram0_right.bind (run row9409Orientation.signs 32 0x403143804310a2b65476b27676544031438043105476765440314380431074b9547697656574765440314380431040314380431074b9547697656574765440314380431074b99765b465746540314380))).map Grid.toRows)
private def box9409_8_gram26_run0 : Option (Grid 12) := box9409_8_gram26_run0Rows.map Grid.ofRows
private theorem box9409_8_gram26_run0_eq : (box9409_8_gram0_right.bind (run row9409Orientation.signs 32 0x403143804310a2b65476b27676544031438043105476765440314380431074b9547697656574765440314380431040314380431074b9547697656574765440314380431074b99765b465746540314380)) = box9409_8_gram26_run0 := by decide +kernel

private def box9409_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram26_run0.bind (run row9409Orientation.signs 8 0x403143804310a2b65476b27676544031))).map Grid.toRows)
private def box9409_8_gram26_run32 : Option (Grid 12) := box9409_8_gram26_run32Rows.map Grid.ofRows
private theorem box9409_8_gram26_run32_eq : (box9409_8_gram26_run0.bind (run row9409Orientation.signs 8 0x403143804310a2b65476b27676544031)) = box9409_8_gram26_run32 := by decide +kernel

private theorem box9409_8_gram26_run : box9409_8_gram0_right.bind (run row9409Orientation.signs 40 0x403143804310a2b65476b27676544031438043105476765440314380431074b9547697656574765440314380431040314380431074b9547697656574765440314380431074b99765b465746540314380) = box9409_8_gram26_run32 :=
  run_from_eq row9409Orientation.signs 32 8 0x403143804310a2b65476b27676544031438043105476765440314380431074b9547697656574765440314380431040314380431074b9547697656574765440314380431074b99765b465746540314380 box9409_8_gram26_run0_eq (box9409_8_gram26_run32_eq)

private def box9409_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram26_run32 0 0 6 9 (-84249594798614) false).map Grid.toRows)
private def box9409_8_gram26_left : Option (Grid 12) := box9409_8_gram26_leftRows.map Grid.ofRows
private theorem box9409_8_gram26_left_eq : splitChild? row9409Orientation.signs box9409_8_gram26_run32 0 0 6 9 (-84249594798614) false = box9409_8_gram26_left := by decide +kernel

private def box9409_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_8_gram26_run32 0 0 6 9 (-84249594798614) true).map Grid.toRows)
private def box9409_8_gram26_right : Option (Grid 12) := box9409_8_gram26_rightRows.map Grid.ofRows
private theorem box9409_8_gram26_right_eq : splitChild? row9409Orientation.signs box9409_8_gram26_run32 0 0 6 9 (-84249594798614) true = box9409_8_gram26_right := by decide +kernel

private def box9409_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram26_left.bind (run row9409Orientation.signs 21 0x81328241328082402130321082a982a64276217676959675a26592656574865476548143213074b99765))).map Grid.toRows)
private def box9409_8_gram27_run0 : Option (Grid 12) := box9409_8_gram27_run0Rows.map Grid.ofRows
private theorem box9409_8_gram27_run0_eq : (box9409_8_gram26_left.bind (run row9409Orientation.signs 21 0x81328241328082402130321082a982a64276217676959675a26592656574865476548143213074b99765)) = box9409_8_gram27_run0 := by decide +kernel

private theorem box9409_8_gram27_run : box9409_8_gram26_left.bind (run row9409Orientation.signs 21 0x81328241328082402130321082a982a64276217676959675a26592656574865476548143213074b99765) = box9409_8_gram27_run0 :=
  box9409_8_gram27_run0_eq

def box9409_8_gram27 : Tree 12 := .close 21 0x81328241328082402130321082a982a64276217676959675a26592656574865476548143213074b99765
private theorem box9409_8_gram27_checked : box9409_8_gram27.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box9409_8_gram27_run (by decide +kernel)

private def box9409_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram26_right.bind (run row9409Orientation.signs 32 0xa08480544082a06250626052a2b1823154802130a1b821b8a49885a654a682a6a4968196a4869186a265b19496846584a1846084b864986450628241324021304310a4b986a9b4968196b276869460849164865476544031438032404310))).map Grid.toRows)
private def box9409_8_gram28_run0 : Option (Grid 12) := box9409_8_gram28_run0Rows.map Grid.ofRows
private theorem box9409_8_gram28_run0_eq : (box9409_8_gram26_right.bind (run row9409Orientation.signs 32 0xa08480544082a06250626052a2b1823154802130a1b821b8a49885a654a682a6a4968196a4869186a265b19496846584a1846084b864986450628241324021304310a4b986a9b4968196b276869460849164865476544031438032404310)) = box9409_8_gram28_run0 := by decide +kernel

private def box9409_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_8_gram28_run0.bind (run row9409Orientation.signs 15 0xa08480544082a06250626052a2b1823154802130a1b821b8a49885a654a6))).map Grid.toRows)
private def box9409_8_gram28_run32 : Option (Grid 12) := box9409_8_gram28_run32Rows.map Grid.ofRows
private theorem box9409_8_gram28_run32_eq : (box9409_8_gram28_run0.bind (run row9409Orientation.signs 15 0xa08480544082a06250626052a2b1823154802130a1b821b8a49885a654a6)) = box9409_8_gram28_run32 := by decide +kernel

private theorem box9409_8_gram28_run : box9409_8_gram26_right.bind (run row9409Orientation.signs 47 0xa08480544082a06250626052a2b1823154802130a1b821b8a49885a654a682a6a4968196a4869186a265b19496846584a1846084b864986450628241324021304310a4b986a9b4968196b276869460849164865476544031438032404310) = box9409_8_gram28_run32 :=
  run_from_eq row9409Orientation.signs 32 15 0xa08480544082a06250626052a2b1823154802130a1b821b8a49885a654a682a6a4968196a4869186a265b19496846584a1846084b864986450628241324021304310a4b986a9b4968196b276869460849164865476544031438032404310 box9409_8_gram28_run0_eq (box9409_8_gram28_run32_eq)

def box9409_8_gram28 : Tree 12 := .close 47 0xa08480544082a06250626052a2b1823154802130a1b821b8a49885a654a682a6a4968196a4869186a265b19496846584a1846084b864986450628241324021304310a4b986a9b4968196b276869460849164865476544031438032404310
private theorem box9409_8_gram28_checked : box9409_8_gram28.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box9409_8_gram28_run (by decide +kernel)

def box9409_8_gram26 : Tree 12 := .split 40 0x403143804310a2b65476b27676544031438043105476765440314380431074b9547697656574765440314380431040314380431074b9547697656574765440314380431074b99765b465746540314380 6 9 (-84249594798614) box9409_8_gram27 box9409_8_gram28
private theorem box9409_8_gram26_checked : box9409_8_gram26.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_8_gram26_run box9409_8_gram26_left_eq box9409_8_gram26_right_eq box9409_8_gram27_checked box9409_8_gram28_checked

def box9409_8_gram0 : Tree 12 := .split 2 0x50423270 5 6 (113614069839818) box9409_8_gram1 box9409_8_gram26
private theorem box9409_8_gram0_checked : box9409_8_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_8_start = true :=
  Tree.checkToFrom_split_eq box9409_8_gram0_run box9409_8_gram0_left_eq box9409_8_gram0_right_eq box9409_8_gram1_checked box9409_8_gram26_checked

def box9409_8 : CoherenceTree 12 := .box box9409_8_gram0

theorem box9409_8_checked : box9409_8.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box9409_8_gram0)
    box9409_8_start_eq box9409_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
