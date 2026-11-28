module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box13283_0_start : Option (Grid 12) := box13283_0_startRows.map Grid.ofRows
private theorem box13283_0_start_eq : (some (angleStart row13283Pattern row13283Cuts (203787883138514, 204157319045446))) = box13283_0_start := by decide +kernel

private def box13283_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_start.bind (run row13283Orientation.signs 15 0x5062605221303210506260522130321040312130321043a5958221303210))).map Grid.toRows)
private def box13283_0_gram0_run0 : Option (Grid 12) := box13283_0_gram0_run0Rows.map Grid.ofRows
private theorem box13283_0_gram0_run0_eq : (box13283_0_start.bind (run row13283Orientation.signs 15 0x5062605221303210506260522130321040312130321043a5958221303210)) = box13283_0_gram0_run0 := by decide +kernel

private theorem box13283_0_gram0_run : box13283_0_start.bind (run row13283Orientation.signs 15 0x5062605221303210506260522130321040312130321043a5958221303210) = box13283_0_gram0_run0 :=
  box13283_0_gram0_run0_eq

private def box13283_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram0_run0 0 0 4 5 (108883598559678) false).map Grid.toRows)
private def box13283_0_gram0_left : Option (Grid 12) := box13283_0_gram0_leftRows.map Grid.ofRows
private theorem box13283_0_gram0_left_eq : splitChild? row13283Orientation.signs box13283_0_gram0_run0 0 0 4 5 (108883598559678) false = box13283_0_gram0_left := by decide +kernel

private def box13283_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram0_run0 0 0 4 5 (108883598559678) true).map Grid.toRows)
private def box13283_0_gram0_right : Option (Grid 12) := box13283_0_gram0_rightRows.map Grid.ofRows
private theorem box13283_0_gram0_right_eq : splitChild? row13283Orientation.signs box13283_0_gram0_run0 0 0 4 5 (108883598559678) true = box13283_0_gram0_right := by decide +kernel

private theorem box13283_0_gram1_run : box13283_0_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_0_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_0_gram0_left

private def box13283_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram0_left 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box13283_0_gram1_left : Option (Grid 12) := box13283_0_gram1_leftRows.map Grid.ofRows
private theorem box13283_0_gram1_left_eq : splitChild? row13283Orientation.signs box13283_0_gram0_left 0 0 4 6 (-108883598559678) false = box13283_0_gram1_left := by decide +kernel

private def box13283_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram0_left 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box13283_0_gram1_right : Option (Grid 12) := box13283_0_gram1_rightRows.map Grid.ofRows
private theorem box13283_0_gram1_right_eq : splitChild? row13283Orientation.signs box13283_0_gram0_left 0 0 4 6 (-108883598559678) true = box13283_0_gram1_right := by decide +kernel

private def box13283_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram1_left.bind (run row13283Orientation.signs 1 0x8654))).map Grid.toRows)
private def box13283_0_gram2_run0 : Option (Grid 12) := box13283_0_gram2_run0Rows.map Grid.ofRows
private theorem box13283_0_gram2_run0_eq : (box13283_0_gram1_left.bind (run row13283Orientation.signs 1 0x8654)) = box13283_0_gram2_run0 := by decide +kernel

private theorem box13283_0_gram2_run : box13283_0_gram1_left.bind (run row13283Orientation.signs 1 0x8654) = box13283_0_gram2_run0 :=
  box13283_0_gram2_run0_eq

private def box13283_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram2_run0 0 0 4 5 (61246738316794) false).map Grid.toRows)
private def box13283_0_gram2_left : Option (Grid 12) := box13283_0_gram2_leftRows.map Grid.ofRows
private theorem box13283_0_gram2_left_eq : splitChild? row13283Orientation.signs box13283_0_gram2_run0 0 0 4 5 (61246738316794) false = box13283_0_gram2_left := by decide +kernel

private def box13283_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram2_run0 0 0 4 5 (61246738316794) true).map Grid.toRows)
private def box13283_0_gram2_right : Option (Grid 12) := box13283_0_gram2_rightRows.map Grid.ofRows
private theorem box13283_0_gram2_right_eq : splitChild? row13283Orientation.signs box13283_0_gram2_run0 0 0 4 5 (61246738316794) true = box13283_0_gram2_right := by decide +kernel

private theorem box13283_0_gram3_run : box13283_0_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_0_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_0_gram2_left

private def box13283_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram2_left 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box13283_0_gram3_left : Option (Grid 12) := box13283_0_gram3_leftRows.map Grid.ofRows
private theorem box13283_0_gram3_left_eq : splitChild? row13283Orientation.signs box13283_0_gram2_left 0 0 4 6 (-156520458802562) false = box13283_0_gram3_left := by decide +kernel

private def box13283_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram2_left 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box13283_0_gram3_right : Option (Grid 12) := box13283_0_gram3_rightRows.map Grid.ofRows
private theorem box13283_0_gram3_right_eq : splitChild? row13283Orientation.signs box13283_0_gram2_left 0 0 4 6 (-156520458802562) true = box13283_0_gram3_right := by decide +kernel

private def box13283_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram3_left.bind (run row13283Orientation.signs 17 0x809290829062605290414031431050848492408242a68496a296426591a4a9648654))).map Grid.toRows)
private def box13283_0_gram4_run0 : Option (Grid 12) := box13283_0_gram4_run0Rows.map Grid.ofRows
private theorem box13283_0_gram4_run0_eq : (box13283_0_gram3_left.bind (run row13283Orientation.signs 17 0x809290829062605290414031431050848492408242a68496a296426591a4a9648654)) = box13283_0_gram4_run0 := by decide +kernel

private theorem box13283_0_gram4_run : box13283_0_gram3_left.bind (run row13283Orientation.signs 17 0x809290829062605290414031431050848492408242a68496a296426591a4a9648654) = box13283_0_gram4_run0 :=
  box13283_0_gram4_run0_eq

def box13283_0_gram4 : Tree 12 := .close 17 0x809290829062605290414031431050848492408242a68496a296426591a4a9648654
private theorem box13283_0_gram4_checked : box13283_0_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_0_gram4_run (by decide +kernel)

private theorem box13283_0_gram5_run : box13283_0_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_0_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_0_gram3_right

private def box13283_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram3_right 0 0 4 5 (37428308195352) false).map Grid.toRows)
private def box13283_0_gram5_left : Option (Grid 12) := box13283_0_gram5_leftRows.map Grid.ofRows
private theorem box13283_0_gram5_left_eq : splitChild? row13283Orientation.signs box13283_0_gram3_right 0 0 4 5 (37428308195352) false = box13283_0_gram5_left := by decide +kernel

private def box13283_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram3_right 0 0 4 5 (37428308195352) true).map Grid.toRows)
private def box13283_0_gram5_right : Option (Grid 12) := box13283_0_gram5_rightRows.map Grid.ofRows
private theorem box13283_0_gram5_right_eq : splitChild? row13283Orientation.signs box13283_0_gram3_right 0 0 4 5 (37428308195352) true = box13283_0_gram5_right := by decide +kernel

private theorem box13283_0_gram6_run : box13283_0_gram5_left.bind (run row13283Orientation.signs 0 0x0) = box13283_0_gram5_left :=
  run_from_zero row13283Orientation.signs 0 box13283_0_gram5_left

private def box13283_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram5_left 0 0 4 6 (-132702028681120) false).map Grid.toRows)
private def box13283_0_gram6_left : Option (Grid 12) := box13283_0_gram6_leftRows.map Grid.ofRows
private theorem box13283_0_gram6_left_eq : splitChild? row13283Orientation.signs box13283_0_gram5_left 0 0 4 6 (-132702028681120) false = box13283_0_gram6_left := by decide +kernel

private def box13283_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram5_left 0 0 4 6 (-132702028681120) true).map Grid.toRows)
private def box13283_0_gram6_right : Option (Grid 12) := box13283_0_gram6_rightRows.map Grid.ofRows
private theorem box13283_0_gram6_right_eq : splitChild? row13283Orientation.signs box13283_0_gram5_left 0 0 4 6 (-132702028681120) true = box13283_0_gram6_right := by decide +kernel

private def box13283_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram6_left.bind (run row13283Orientation.signs 12 0x80424031428043104265408242a68496a2964265a9648654))).map Grid.toRows)
private def box13283_0_gram7_run0 : Option (Grid 12) := box13283_0_gram7_run0Rows.map Grid.ofRows
private theorem box13283_0_gram7_run0_eq : (box13283_0_gram6_left.bind (run row13283Orientation.signs 12 0x80424031428043104265408242a68496a2964265a9648654)) = box13283_0_gram7_run0 := by decide +kernel

private theorem box13283_0_gram7_run : box13283_0_gram6_left.bind (run row13283Orientation.signs 12 0x80424031428043104265408242a68496a2964265a9648654) = box13283_0_gram7_run0 :=
  box13283_0_gram7_run0_eq

def box13283_0_gram7 : Tree 12 := .close 12 0x80424031428043104265408242a68496a2964265a9648654
private theorem box13283_0_gram7_checked : box13283_0_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_0_gram7_run (by decide +kernel)

private def box13283_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram6_right.bind (run row13283Orientation.signs 26 0x5420421021a9408691a5608595a48694508451648654a25484926052514250428420a5968496426595a442a6a29691a46194a964))).map Grid.toRows)
private def box13283_0_gram8_run0 : Option (Grid 12) := box13283_0_gram8_run0Rows.map Grid.ofRows
private theorem box13283_0_gram8_run0_eq : (box13283_0_gram6_right.bind (run row13283Orientation.signs 26 0x5420421021a9408691a5608595a48694508451648654a25484926052514250428420a5968496426595a442a6a29691a46194a964)) = box13283_0_gram8_run0 := by decide +kernel

private theorem box13283_0_gram8_run : box13283_0_gram6_right.bind (run row13283Orientation.signs 26 0x5420421021a9408691a5608595a48694508451648654a25484926052514250428420a5968496426595a442a6a29691a46194a964) = box13283_0_gram8_run0 :=
  box13283_0_gram8_run0_eq

def box13283_0_gram8 : Tree 12 := .close 26 0x5420421021a9408691a5608595a48694508451648654a25484926052514250428420a5968496426595a442a6a29691a46194a964
private theorem box13283_0_gram8_checked : box13283_0_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box13283_0_gram8_run (by decide +kernel)

def box13283_0_gram6 : Tree 12 := .split 0 0x0 4 6 (-132702028681120) box13283_0_gram7 box13283_0_gram8
private theorem box13283_0_gram6_checked : box13283_0_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_0_gram6_run box13283_0_gram6_left_eq box13283_0_gram6_right_eq box13283_0_gram7_checked box13283_0_gram8_checked

private def box13283_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram5_right.bind (run row13283Orientation.signs 3 0x849642658654))).map Grid.toRows)
private def box13283_0_gram9_run0 : Option (Grid 12) := box13283_0_gram9_run0Rows.map Grid.ofRows
private theorem box13283_0_gram9_run0_eq : (box13283_0_gram5_right.bind (run row13283Orientation.signs 3 0x849642658654)) = box13283_0_gram9_run0 := by decide +kernel

private theorem box13283_0_gram9_run : box13283_0_gram5_right.bind (run row13283Orientation.signs 3 0x849642658654) = box13283_0_gram9_run0 :=
  box13283_0_gram9_run0_eq

private def box13283_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram9_run0 0 0 4 6 (-132702028681120) false).map Grid.toRows)
private def box13283_0_gram9_left : Option (Grid 12) := box13283_0_gram9_leftRows.map Grid.ofRows
private theorem box13283_0_gram9_left_eq : splitChild? row13283Orientation.signs box13283_0_gram9_run0 0 0 4 6 (-132702028681120) false = box13283_0_gram9_left := by decide +kernel

private def box13283_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram9_run0 0 0 4 6 (-132702028681120) true).map Grid.toRows)
private def box13283_0_gram9_right : Option (Grid 12) := box13283_0_gram9_rightRows.map Grid.ofRows
private theorem box13283_0_gram9_right_eq : splitChild? row13283Orientation.signs box13283_0_gram9_run0 0 0 4 6 (-132702028681120) true = box13283_0_gram9_right := by decide +kernel

private def box13283_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram9_left.bind (run row13283Orientation.signs 12 0x42102194918484924082428042a68496a2964265a9648654))).map Grid.toRows)
private def box13283_0_gram10_run0 : Option (Grid 12) := box13283_0_gram10_run0Rows.map Grid.ofRows
private theorem box13283_0_gram10_run0_eq : (box13283_0_gram9_left.bind (run row13283Orientation.signs 12 0x42102194918484924082428042a68496a2964265a9648654)) = box13283_0_gram10_run0 := by decide +kernel

private theorem box13283_0_gram10_run : box13283_0_gram9_left.bind (run row13283Orientation.signs 12 0x42102194918484924082428042a68496a2964265a9648654) = box13283_0_gram10_run0 :=
  box13283_0_gram10_run0_eq

def box13283_0_gram10 : Tree 12 := .close 12 0x42102194918484924082428042a68496a2964265a9648654
private theorem box13283_0_gram10_checked : box13283_0_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box13283_0_gram10_run (by decide +kernel)

private def box13283_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram9_right.bind (run row13283Orientation.signs 4 0x849242a6a296a964))).map Grid.toRows)
private def box13283_0_gram11_run0 : Option (Grid 12) := box13283_0_gram11_run0Rows.map Grid.ofRows
private theorem box13283_0_gram11_run0_eq : (box13283_0_gram9_right.bind (run row13283Orientation.signs 4 0x849242a6a296a964)) = box13283_0_gram11_run0 := by decide +kernel

private theorem box13283_0_gram11_run : box13283_0_gram9_right.bind (run row13283Orientation.signs 4 0x849242a6a296a964) = box13283_0_gram11_run0 :=
  box13283_0_gram11_run0_eq

private def box13283_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram11_run0 0 0 4 5 (49337523256073) false).map Grid.toRows)
private def box13283_0_gram11_left : Option (Grid 12) := box13283_0_gram11_leftRows.map Grid.ofRows
private theorem box13283_0_gram11_left_eq : splitChild? row13283Orientation.signs box13283_0_gram11_run0 0 0 4 5 (49337523256073) false = box13283_0_gram11_left := by decide +kernel

private def box13283_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram11_run0 0 0 4 5 (49337523256073) true).map Grid.toRows)
private def box13283_0_gram11_right : Option (Grid 12) := box13283_0_gram11_rightRows.map Grid.ofRows
private theorem box13283_0_gram11_right_eq : splitChild? row13283Orientation.signs box13283_0_gram11_run0 0 0 4 5 (49337523256073) true = box13283_0_gram11_right := by decide +kernel

private def box13283_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram11_left.bind (run row13283Orientation.signs 3 0x408242804265))).map Grid.toRows)
private def box13283_0_gram12_run0 : Option (Grid 12) := box13283_0_gram12_run0Rows.map Grid.ofRows
private theorem box13283_0_gram12_run0_eq : (box13283_0_gram11_left.bind (run row13283Orientation.signs 3 0x408242804265)) = box13283_0_gram12_run0 := by decide +kernel

private theorem box13283_0_gram12_run : box13283_0_gram11_left.bind (run row13283Orientation.signs 3 0x408242804265) = box13283_0_gram12_run0 :=
  box13283_0_gram12_run0_eq

def box13283_0_gram12 : Tree 12 := .close 3 0x408242804265
private theorem box13283_0_gram12_checked : box13283_0_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box13283_0_gram12_run (by decide +kernel)

private def box13283_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram11_right.bind (run row13283Orientation.signs 8 0x8420426584924082403143a542854265))).map Grid.toRows)
private def box13283_0_gram13_run0 : Option (Grid 12) := box13283_0_gram13_run0Rows.map Grid.ofRows
private theorem box13283_0_gram13_run0_eq : (box13283_0_gram11_right.bind (run row13283Orientation.signs 8 0x8420426584924082403143a542854265)) = box13283_0_gram13_run0 := by decide +kernel

private theorem box13283_0_gram13_run : box13283_0_gram11_right.bind (run row13283Orientation.signs 8 0x8420426584924082403143a542854265) = box13283_0_gram13_run0 :=
  box13283_0_gram13_run0_eq

def box13283_0_gram13 : Tree 12 := .close 8 0x8420426584924082403143a542854265
private theorem box13283_0_gram13_checked : box13283_0_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box13283_0_gram13_run (by decide +kernel)

def box13283_0_gram11 : Tree 12 := .split 4 0x849242a6a296a964 4 5 (49337523256073) box13283_0_gram12 box13283_0_gram13
private theorem box13283_0_gram11_checked : box13283_0_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box13283_0_gram11_run box13283_0_gram11_left_eq box13283_0_gram11_right_eq box13283_0_gram12_checked box13283_0_gram13_checked

def box13283_0_gram9 : Tree 12 := .split 3 0x849642658654 4 6 (-132702028681120) box13283_0_gram10 box13283_0_gram11
private theorem box13283_0_gram9_checked : box13283_0_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_0_gram9_run box13283_0_gram9_left_eq box13283_0_gram9_right_eq box13283_0_gram10_checked box13283_0_gram11_checked

def box13283_0_gram5 : Tree 12 := .split 0 0x0 4 5 (37428308195352) box13283_0_gram6 box13283_0_gram9
private theorem box13283_0_gram5_checked : box13283_0_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_0_gram5_run box13283_0_gram5_left_eq box13283_0_gram5_right_eq box13283_0_gram6_checked box13283_0_gram9_checked

def box13283_0_gram3 : Tree 12 := .split 0 0x0 4 6 (-156520458802562) box13283_0_gram4 box13283_0_gram5
private theorem box13283_0_gram3_checked : box13283_0_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_0_gram3_run box13283_0_gram3_left_eq box13283_0_gram3_right_eq box13283_0_gram4_checked box13283_0_gram5_checked

private def box13283_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram2_right.bind (run row13283Orientation.signs 4 0x403143a542858654))).map Grid.toRows)
private def box13283_0_gram14_run0 : Option (Grid 12) := box13283_0_gram14_run0Rows.map Grid.ofRows
private theorem box13283_0_gram14_run0_eq : (box13283_0_gram2_right.bind (run row13283Orientation.signs 4 0x403143a542858654)) = box13283_0_gram14_run0 := by decide +kernel

private theorem box13283_0_gram14_run : box13283_0_gram2_right.bind (run row13283Orientation.signs 4 0x403143a542858654) = box13283_0_gram14_run0 :=
  box13283_0_gram14_run0_eq

private def box13283_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram14_run0 0 0 4 6 (-152404737349042) false).map Grid.toRows)
private def box13283_0_gram14_left : Option (Grid 12) := box13283_0_gram14_leftRows.map Grid.ofRows
private theorem box13283_0_gram14_left_eq : splitChild? row13283Orientation.signs box13283_0_gram14_run0 0 0 4 6 (-152404737349042) false = box13283_0_gram14_left := by decide +kernel

private def box13283_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram14_run0 0 0 4 6 (-152404737349042) true).map Grid.toRows)
private def box13283_0_gram14_right : Option (Grid 12) := box13283_0_gram14_rightRows.map Grid.ofRows
private theorem box13283_0_gram14_right_eq : splitChild? row13283Orientation.signs box13283_0_gram14_run0 0 0 4 6 (-152404737349042) true = box13283_0_gram14_right := by decide +kernel

private def box13283_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram14_left.bind (run row13283Orientation.signs 1 0x6054))).map Grid.toRows)
private def box13283_0_gram15_run0 : Option (Grid 12) := box13283_0_gram15_run0Rows.map Grid.ofRows
private theorem box13283_0_gram15_run0_eq : (box13283_0_gram14_left.bind (run row13283Orientation.signs 1 0x6054)) = box13283_0_gram15_run0 := by decide +kernel

private theorem box13283_0_gram15_run : box13283_0_gram14_left.bind (run row13283Orientation.signs 1 0x6054) = box13283_0_gram15_run0 :=
  box13283_0_gram15_run0_eq

def box13283_0_gram15 : Tree 12 := .close 1 0x6054
private theorem box13283_0_gram15_checked : box13283_0_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box13283_0_gram15_run (by decide +kernel)

private def box13283_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram14_right.bind (run row13283Orientation.signs 1 0x8496))).map Grid.toRows)
private def box13283_0_gram16_run0 : Option (Grid 12) := box13283_0_gram16_run0Rows.map Grid.ofRows
private theorem box13283_0_gram16_run0_eq : (box13283_0_gram14_right.bind (run row13283Orientation.signs 1 0x8496)) = box13283_0_gram16_run0 := by decide +kernel

private theorem box13283_0_gram16_run : box13283_0_gram14_right.bind (run row13283Orientation.signs 1 0x8496) = box13283_0_gram16_run0 :=
  box13283_0_gram16_run0_eq

private def box13283_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram16_run0 0 0 4 5 (85065168438236) false).map Grid.toRows)
private def box13283_0_gram16_left : Option (Grid 12) := box13283_0_gram16_leftRows.map Grid.ofRows
private theorem box13283_0_gram16_left_eq : splitChild? row13283Orientation.signs box13283_0_gram16_run0 0 0 4 5 (85065168438236) false = box13283_0_gram16_left := by decide +kernel

private def box13283_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram16_run0 0 0 4 5 (85065168438236) true).map Grid.toRows)
private def box13283_0_gram16_right : Option (Grid 12) := box13283_0_gram16_rightRows.map Grid.ofRows
private theorem box13283_0_gram16_right_eq : splitChild? row13283Orientation.signs box13283_0_gram16_run0 0 0 4 5 (85065168438236) true = box13283_0_gram16_right := by decide +kernel

private def box13283_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram16_left.bind (run row13283Orientation.signs 16 0x2065609490845084805484924082506260525042904140314280431040824265))).map Grid.toRows)
private def box13283_0_gram17_run0 : Option (Grid 12) := box13283_0_gram17_run0Rows.map Grid.ofRows
private theorem box13283_0_gram17_run0_eq : (box13283_0_gram16_left.bind (run row13283Orientation.signs 16 0x2065609490845084805484924082506260525042904140314280431040824265)) = box13283_0_gram17_run0 := by decide +kernel

private theorem box13283_0_gram17_run : box13283_0_gram16_left.bind (run row13283Orientation.signs 16 0x2065609490845084805484924082506260525042904140314280431040824265) = box13283_0_gram17_run0 :=
  box13283_0_gram17_run0_eq

def box13283_0_gram17 : Tree 12 := .close 16 0x2065609490845084805484924082506260525042904140314280431040824265
private theorem box13283_0_gram17_checked : box13283_0_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box13283_0_gram17_run (by decide +kernel)

private def box13283_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram16_right.bind (run row13283Orientation.signs 14 0x10949184908484924082814280429041402142808496428542658654))).map Grid.toRows)
private def box13283_0_gram18_run0 : Option (Grid 12) := box13283_0_gram18_run0Rows.map Grid.ofRows
private theorem box13283_0_gram18_run0_eq : (box13283_0_gram16_right.bind (run row13283Orientation.signs 14 0x10949184908484924082814280429041402142808496428542658654)) = box13283_0_gram18_run0 := by decide +kernel

private theorem box13283_0_gram18_run : box13283_0_gram16_right.bind (run row13283Orientation.signs 14 0x10949184908484924082814280429041402142808496428542658654) = box13283_0_gram18_run0 :=
  box13283_0_gram18_run0_eq

def box13283_0_gram18 : Tree 12 := .close 14 0x10949184908484924082814280429041402142808496428542658654
private theorem box13283_0_gram18_checked : box13283_0_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box13283_0_gram18_run (by decide +kernel)

def box13283_0_gram16 : Tree 12 := .split 1 0x8496 4 5 (85065168438236) box13283_0_gram17 box13283_0_gram18
private theorem box13283_0_gram16_checked : box13283_0_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box13283_0_gram16_run box13283_0_gram16_left_eq box13283_0_gram16_right_eq box13283_0_gram17_checked box13283_0_gram18_checked

def box13283_0_gram14 : Tree 12 := .split 4 0x403143a542858654 4 6 (-152404737349042) box13283_0_gram15 box13283_0_gram16
private theorem box13283_0_gram14_checked : box13283_0_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box13283_0_gram14_run box13283_0_gram14_left_eq box13283_0_gram14_right_eq box13283_0_gram15_checked box13283_0_gram16_checked

def box13283_0_gram2 : Tree 12 := .split 1 0x8654 4 5 (61246738316794) box13283_0_gram3 box13283_0_gram14
private theorem box13283_0_gram2_checked : box13283_0_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_0_gram2_run box13283_0_gram2_left_eq box13283_0_gram2_right_eq box13283_0_gram3_checked box13283_0_gram14_checked

private def box13283_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram1_right.bind (run row13283Orientation.signs 1 0x4296))).map Grid.toRows)
private def box13283_0_gram19_run0 : Option (Grid 12) := box13283_0_gram19_run0Rows.map Grid.ofRows
private theorem box13283_0_gram19_run0_eq : (box13283_0_gram1_right.bind (run row13283Orientation.signs 1 0x4296)) = box13283_0_gram19_run0 := by decide +kernel

private theorem box13283_0_gram19_run : box13283_0_gram1_right.bind (run row13283Orientation.signs 1 0x4296) = box13283_0_gram19_run0 :=
  box13283_0_gram19_run0_eq

private def box13283_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram19_run0 0 0 4 5 (61246738316794) false).map Grid.toRows)
private def box13283_0_gram19_left : Option (Grid 12) := box13283_0_gram19_leftRows.map Grid.ofRows
private theorem box13283_0_gram19_left_eq : splitChild? row13283Orientation.signs box13283_0_gram19_run0 0 0 4 5 (61246738316794) false = box13283_0_gram19_left := by decide +kernel

private def box13283_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram19_run0 0 0 4 5 (61246738316794) true).map Grid.toRows)
private def box13283_0_gram19_right : Option (Grid 12) := box13283_0_gram19_rightRows.map Grid.ofRows
private theorem box13283_0_gram19_right_eq : splitChild? row13283Orientation.signs box13283_0_gram19_run0 0 0 4 5 (61246738316794) true = box13283_0_gram19_right := by decide +kernel

private theorem box13283_0_gram20_run : box13283_0_gram19_left.bind (run row13283Orientation.signs 0 0x0) = box13283_0_gram19_left :=
  run_from_zero row13283Orientation.signs 0 box13283_0_gram19_left

private def box13283_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram19_left 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box13283_0_gram20_left : Option (Grid 12) := box13283_0_gram20_leftRows.map Grid.ofRows
private theorem box13283_0_gram20_left_eq : splitChild? row13283Orientation.signs box13283_0_gram19_left 0 0 4 6 (-61246738316794) false = box13283_0_gram20_left := by decide +kernel

private def box13283_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram19_left 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box13283_0_gram20_right : Option (Grid 12) := box13283_0_gram20_rightRows.map Grid.ofRows
private theorem box13283_0_gram20_right_eq : splitChild? row13283Orientation.signs box13283_0_gram19_left 0 0 4 6 (-61246738316794) true = box13283_0_gram20_right := by decide +kernel

private def box13283_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram20_left.bind (run row13283Orientation.signs 3 0xb1a7ba96a964))).map Grid.toRows)
private def box13283_0_gram21_run0 : Option (Grid 12) := box13283_0_gram21_run0Rows.map Grid.ofRows
private theorem box13283_0_gram21_run0_eq : (box13283_0_gram20_left.bind (run row13283Orientation.signs 3 0xb1a7ba96a964)) = box13283_0_gram21_run0 := by decide +kernel

private theorem box13283_0_gram21_run : box13283_0_gram20_left.bind (run row13283Orientation.signs 3 0xb1a7ba96a964) = box13283_0_gram21_run0 :=
  box13283_0_gram21_run0_eq

private def box13283_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram21_run0 0 0 4 5 (37428308195352) false).map Grid.toRows)
private def box13283_0_gram21_left : Option (Grid 12) := box13283_0_gram21_leftRows.map Grid.ofRows
private theorem box13283_0_gram21_left_eq : splitChild? row13283Orientation.signs box13283_0_gram21_run0 0 0 4 5 (37428308195352) false = box13283_0_gram21_left := by decide +kernel

private def box13283_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram21_run0 0 0 4 5 (37428308195352) true).map Grid.toRows)
private def box13283_0_gram21_right : Option (Grid 12) := box13283_0_gram21_rightRows.map Grid.ofRows
private theorem box13283_0_gram21_right_eq : splitChild? row13283Orientation.signs box13283_0_gram21_run0 0 0 4 5 (37428308195352) true = box13283_0_gram21_right := by decide +kernel

private def box13283_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram21_left.bind (run row13283Orientation.signs 18 0x5420509890656054906250626052504290414031431060544052504240314320426595a4))).map Grid.toRows)
private def box13283_0_gram22_run0 : Option (Grid 12) := box13283_0_gram22_run0Rows.map Grid.ofRows
private theorem box13283_0_gram22_run0_eq : (box13283_0_gram21_left.bind (run row13283Orientation.signs 18 0x5420509890656054906250626052504290414031431060544052504240314320426595a4)) = box13283_0_gram22_run0 := by decide +kernel

private theorem box13283_0_gram22_run : box13283_0_gram21_left.bind (run row13283Orientation.signs 18 0x5420509890656054906250626052504290414031431060544052504240314320426595a4) = box13283_0_gram22_run0 :=
  box13283_0_gram22_run0_eq

def box13283_0_gram22 : Tree 12 := .close 18 0x5420509890656054906250626052504290414031431060544052504240314320426595a4
private theorem box13283_0_gram22_checked : box13283_0_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box13283_0_gram22_run (by decide +kernel)

private def box13283_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram21_right.bind (run row13283Orientation.signs 22 0xb1546052514250424031213043103210403121304310321091b4b254b1542154405251424265428551b4ba54))).map Grid.toRows)
private def box13283_0_gram23_run0 : Option (Grid 12) := box13283_0_gram23_run0Rows.map Grid.ofRows
private theorem box13283_0_gram23_run0_eq : (box13283_0_gram21_right.bind (run row13283Orientation.signs 22 0xb1546052514250424031213043103210403121304310321091b4b254b1542154405251424265428551b4ba54)) = box13283_0_gram23_run0 := by decide +kernel

private theorem box13283_0_gram23_run : box13283_0_gram21_right.bind (run row13283Orientation.signs 22 0xb1546052514250424031213043103210403121304310321091b4b254b1542154405251424265428551b4ba54) = box13283_0_gram23_run0 :=
  box13283_0_gram23_run0_eq

private def box13283_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram23_run0 0 0 4 6 (-85065168438236) false).map Grid.toRows)
private def box13283_0_gram23_left : Option (Grid 12) := box13283_0_gram23_leftRows.map Grid.ofRows
private theorem box13283_0_gram23_left_eq : splitChild? row13283Orientation.signs box13283_0_gram23_run0 0 0 4 6 (-85065168438236) false = box13283_0_gram23_left := by decide +kernel

private def box13283_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram23_run0 0 0 4 6 (-85065168438236) true).map Grid.toRows)
private def box13283_0_gram23_right : Option (Grid 12) := box13283_0_gram23_rightRows.map Grid.ofRows
private theorem box13283_0_gram23_right_eq : splitChild? row13283Orientation.signs box13283_0_gram23_run0 0 0 4 6 (-85065168438236) true = box13283_0_gram23_right := by decide +kernel

private def box13283_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram23_left.bind (run row13283Orientation.signs 15 0x31828132823121308120321021b9b1a791b6b9a46194ba64a964b6546154))).map Grid.toRows)
private def box13283_0_gram24_run0 : Option (Grid 12) := box13283_0_gram24_run0Rows.map Grid.ofRows
private theorem box13283_0_gram24_run0_eq : (box13283_0_gram23_left.bind (run row13283Orientation.signs 15 0x31828132823121308120321021b9b1a791b6b9a46194ba64a964b6546154)) = box13283_0_gram24_run0 := by decide +kernel

private theorem box13283_0_gram24_run : box13283_0_gram23_left.bind (run row13283Orientation.signs 15 0x31828132823121308120321021b9b1a791b6b9a46194ba64a964b6546154) = box13283_0_gram24_run0 :=
  box13283_0_gram24_run0_eq

def box13283_0_gram24 : Tree 12 := .close 15 0x31828132823121308120321021b9b1a791b6b9a46194ba64a964b6546154
private theorem box13283_0_gram24_checked : box13283_0_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box13283_0_gram24_run (by decide +kernel)

private def box13283_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram23_right.bind (run row13283Orientation.signs 14 0x51b45162615251422130321021b9b1a791b64265b9a46194ba646120))).map Grid.toRows)
private def box13283_0_gram25_run0 : Option (Grid 12) := box13283_0_gram25_run0Rows.map Grid.ofRows
private theorem box13283_0_gram25_run0_eq : (box13283_0_gram23_right.bind (run row13283Orientation.signs 14 0x51b45162615251422130321021b9b1a791b64265b9a46194ba646120)) = box13283_0_gram25_run0 := by decide +kernel

private theorem box13283_0_gram25_run : box13283_0_gram23_right.bind (run row13283Orientation.signs 14 0x51b45162615251422130321021b9b1a791b64265b9a46194ba646120) = box13283_0_gram25_run0 :=
  box13283_0_gram25_run0_eq

def box13283_0_gram25 : Tree 12 := .close 14 0x51b45162615251422130321021b9b1a791b64265b9a46194ba646120
private theorem box13283_0_gram25_checked : box13283_0_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box13283_0_gram25_run (by decide +kernel)

def box13283_0_gram23 : Tree 12 := .split 22 0xb1546052514250424031213043103210403121304310321091b4b254b1542154405251424265428551b4ba54 4 6 (-85065168438236) box13283_0_gram24 box13283_0_gram25
private theorem box13283_0_gram23_checked : box13283_0_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box13283_0_gram23_run box13283_0_gram23_left_eq box13283_0_gram23_right_eq box13283_0_gram24_checked box13283_0_gram25_checked

def box13283_0_gram21 : Tree 12 := .split 3 0xb1a7ba96a964 4 5 (37428308195352) box13283_0_gram22 box13283_0_gram23
private theorem box13283_0_gram21_checked : box13283_0_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box13283_0_gram21_run box13283_0_gram21_left_eq box13283_0_gram21_right_eq box13283_0_gram22_checked box13283_0_gram23_checked

private def box13283_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram20_right.bind (run row13283Orientation.signs 22 0x604140316120431021a8a2b461b4ba64b2546054a8924052a2414031432064a9b1a7ba96a896426561a4a964))).map Grid.toRows)
private def box13283_0_gram26_run0 : Option (Grid 12) := box13283_0_gram26_run0Rows.map Grid.ofRows
private theorem box13283_0_gram26_run0_eq : (box13283_0_gram20_right.bind (run row13283Orientation.signs 22 0x604140316120431021a8a2b461b4ba64b2546054a8924052a2414031432064a9b1a7ba96a896426561a4a964)) = box13283_0_gram26_run0 := by decide +kernel

private theorem box13283_0_gram26_run : box13283_0_gram20_right.bind (run row13283Orientation.signs 22 0x604140316120431021a8a2b461b4ba64b2546054a8924052a2414031432064a9b1a7ba96a896426561a4a964) = box13283_0_gram26_run0 :=
  box13283_0_gram26_run0_eq

def box13283_0_gram26 : Tree 12 := .close 22 0x604140316120431021a8a2b461b4ba64b2546054a8924052a2414031432064a9b1a7ba96a896426561a4a964
private theorem box13283_0_gram26_checked : box13283_0_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box13283_0_gram26_run (by decide +kernel)

def box13283_0_gram20 : Tree 12 := .split 0 0x0 4 6 (-61246738316794) box13283_0_gram21 box13283_0_gram26
private theorem box13283_0_gram20_checked : box13283_0_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box13283_0_gram20_run box13283_0_gram20_left_eq box13283_0_gram20_right_eq box13283_0_gram21_checked box13283_0_gram26_checked

private def box13283_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram19_right.bind (run row13283Orientation.signs 3 0x403143a54285))).map Grid.toRows)
private def box13283_0_gram27_run0 : Option (Grid 12) := box13283_0_gram27_run0Rows.map Grid.ofRows
private theorem box13283_0_gram27_run0_eq : (box13283_0_gram19_right.bind (run row13283Orientation.signs 3 0x403143a54285)) = box13283_0_gram27_run0 := by decide +kernel

private theorem box13283_0_gram27_run : box13283_0_gram19_right.bind (run row13283Orientation.signs 3 0x403143a54285) = box13283_0_gram27_run0 :=
  box13283_0_gram27_run0_eq

private def box13283_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram27_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box13283_0_gram27_left : Option (Grid 12) := box13283_0_gram27_leftRows.map Grid.ofRows
private theorem box13283_0_gram27_left_eq : splitChild? row13283Orientation.signs box13283_0_gram27_run0 0 0 4 6 (-61246738316794) false = box13283_0_gram27_left := by decide +kernel

private def box13283_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram27_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box13283_0_gram27_right : Option (Grid 12) := box13283_0_gram27_rightRows.map Grid.ofRows
private theorem box13283_0_gram27_right_eq : splitChild? row13283Orientation.signs box13283_0_gram27_run0 0 0 4 6 (-61246738316794) true = box13283_0_gram27_right := by decide +kernel

private def box13283_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram27_left.bind (run row13283Orientation.signs 2 0xba96a964))).map Grid.toRows)
private def box13283_0_gram28_run0 : Option (Grid 12) := box13283_0_gram28_run0Rows.map Grid.ofRows
private theorem box13283_0_gram28_run0_eq : (box13283_0_gram27_left.bind (run row13283Orientation.signs 2 0xba96a964)) = box13283_0_gram28_run0 := by decide +kernel

private theorem box13283_0_gram28_run : box13283_0_gram27_left.bind (run row13283Orientation.signs 2 0xba96a964) = box13283_0_gram28_run0 :=
  box13283_0_gram28_run0_eq

private def box13283_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram28_run0 0 0 4 5 (85065168438236) false).map Grid.toRows)
private def box13283_0_gram28_left : Option (Grid 12) := box13283_0_gram28_leftRows.map Grid.ofRows
private theorem box13283_0_gram28_left_eq : splitChild? row13283Orientation.signs box13283_0_gram28_run0 0 0 4 5 (85065168438236) false = box13283_0_gram28_left := by decide +kernel

private def box13283_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram28_run0 0 0 4 5 (85065168438236) true).map Grid.toRows)
private def box13283_0_gram28_right : Option (Grid 12) := box13283_0_gram28_rightRows.map Grid.ofRows
private theorem box13283_0_gram28_right_eq : splitChild? row13283Orientation.signs box13283_0_gram28_run0 0 0 4 5 (85065168438236) true = box13283_0_gram28_right := by decide +kernel

private def box13283_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram28_left.bind (run row13283Orientation.signs 3 0x51b4b1a7ba54))).map Grid.toRows)
private def box13283_0_gram29_run0 : Option (Grid 12) := box13283_0_gram29_run0Rows.map Grid.ofRows
private theorem box13283_0_gram29_run0_eq : (box13283_0_gram28_left.bind (run row13283Orientation.signs 3 0x51b4b1a7ba54)) = box13283_0_gram29_run0 := by decide +kernel

private theorem box13283_0_gram29_run : box13283_0_gram28_left.bind (run row13283Orientation.signs 3 0x51b4b1a7ba54) = box13283_0_gram29_run0 :=
  box13283_0_gram29_run0_eq

private def box13283_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram29_run0 0 0 4 6 (-85065168438236) false).map Grid.toRows)
private def box13283_0_gram29_left : Option (Grid 12) := box13283_0_gram29_leftRows.map Grid.ofRows
private theorem box13283_0_gram29_left_eq : splitChild? row13283Orientation.signs box13283_0_gram29_run0 0 0 4 6 (-85065168438236) false = box13283_0_gram29_left := by decide +kernel

private def box13283_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram29_run0 0 0 4 6 (-85065168438236) true).map Grid.toRows)
private def box13283_0_gram29_right : Option (Grid 12) := box13283_0_gram29_rightRows.map Grid.ofRows
private theorem box13283_0_gram29_right_eq : splitChild? row13283Orientation.signs box13283_0_gram29_run0 0 0 4 6 (-85065168438236) true = box13283_0_gram29_right := by decide +kernel

private def box13283_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram29_left.bind (run row13283Orientation.signs 2 0x84968654))).map Grid.toRows)
private def box13283_0_gram30_run0 : Option (Grid 12) := box13283_0_gram30_run0Rows.map Grid.ofRows
private theorem box13283_0_gram30_run0_eq : (box13283_0_gram29_left.bind (run row13283Orientation.signs 2 0x84968654)) = box13283_0_gram30_run0 := by decide +kernel

private theorem box13283_0_gram30_run : box13283_0_gram29_left.bind (run row13283Orientation.signs 2 0x84968654) = box13283_0_gram30_run0 :=
  box13283_0_gram30_run0_eq

private def box13283_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram30_run0 0 0 4 5 (73155953377515) false).map Grid.toRows)
private def box13283_0_gram30_left : Option (Grid 12) := box13283_0_gram30_leftRows.map Grid.ofRows
private theorem box13283_0_gram30_left_eq : splitChild? row13283Orientation.signs box13283_0_gram30_run0 0 0 4 5 (73155953377515) false = box13283_0_gram30_left := by decide +kernel

private def box13283_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_0_gram30_run0 0 0 4 5 (73155953377515) true).map Grid.toRows)
private def box13283_0_gram30_right : Option (Grid 12) := box13283_0_gram30_rightRows.map Grid.ofRows
private theorem box13283_0_gram30_right_eq : splitChild? row13283Orientation.signs box13283_0_gram30_run0 0 0 4 5 (73155953377515) true = box13283_0_gram30_right := by decide +kernel

private def box13283_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram30_left.bind (run row13283Orientation.signs 4 0x5142428084204265))).map Grid.toRows)
private def box13283_0_gram31_run0 : Option (Grid 12) := box13283_0_gram31_run0Rows.map Grid.ofRows
private theorem box13283_0_gram31_run0_eq : (box13283_0_gram30_left.bind (run row13283Orientation.signs 4 0x5142428084204265)) = box13283_0_gram31_run0 := by decide +kernel

private theorem box13283_0_gram31_run : box13283_0_gram30_left.bind (run row13283Orientation.signs 4 0x5142428084204265) = box13283_0_gram31_run0 :=
  box13283_0_gram31_run0_eq

def box13283_0_gram31 : Tree 12 := .close 4 0x5142428084204265
private theorem box13283_0_gram31_checked : box13283_0_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box13283_0_gram31_run (by decide +kernel)

private def box13283_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram30_right.bind (run row13283Orientation.signs 4 0x51424280426551b4))).map Grid.toRows)
private def box13283_0_gram32_run0 : Option (Grid 12) := box13283_0_gram32_run0Rows.map Grid.ofRows
private theorem box13283_0_gram32_run0_eq : (box13283_0_gram30_right.bind (run row13283Orientation.signs 4 0x51424280426551b4)) = box13283_0_gram32_run0 := by decide +kernel

private theorem box13283_0_gram32_run : box13283_0_gram30_right.bind (run row13283Orientation.signs 4 0x51424280426551b4) = box13283_0_gram32_run0 :=
  box13283_0_gram32_run0_eq

def box13283_0_gram32 : Tree 12 := .close 4 0x51424280426551b4
private theorem box13283_0_gram32_checked : box13283_0_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box13283_0_gram32_run (by decide +kernel)

def box13283_0_gram30 : Tree 12 := .split 2 0x84968654 4 5 (73155953377515) box13283_0_gram31 box13283_0_gram32
private theorem box13283_0_gram30_checked : box13283_0_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box13283_0_gram30_run box13283_0_gram30_left_eq box13283_0_gram30_right_eq box13283_0_gram31_checked box13283_0_gram32_checked

private def box13283_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram29_right.bind (run row13283Orientation.signs 7 0x516261525142426561b461a4b654))).map Grid.toRows)
private def box13283_0_gram33_run0 : Option (Grid 12) := box13283_0_gram33_run0Rows.map Grid.ofRows
private theorem box13283_0_gram33_run0_eq : (box13283_0_gram29_right.bind (run row13283Orientation.signs 7 0x516261525142426561b461a4b654)) = box13283_0_gram33_run0 := by decide +kernel

private theorem box13283_0_gram33_run : box13283_0_gram29_right.bind (run row13283Orientation.signs 7 0x516261525142426561b461a4b654) = box13283_0_gram33_run0 :=
  box13283_0_gram33_run0_eq

def box13283_0_gram33 : Tree 12 := .close 7 0x516261525142426561b461a4b654
private theorem box13283_0_gram33_checked : box13283_0_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box13283_0_gram33_run (by decide +kernel)

def box13283_0_gram29 : Tree 12 := .split 3 0x51b4b1a7ba54 4 6 (-85065168438236) box13283_0_gram30 box13283_0_gram33
private theorem box13283_0_gram29_checked : box13283_0_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box13283_0_gram29_run box13283_0_gram29_left_eq box13283_0_gram29_right_eq box13283_0_gram30_checked box13283_0_gram33_checked

private def box13283_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram28_right.bind (run row13283Orientation.signs 16 0x9382934242514321218021303210215481a551b4b1a7a89642854265ba548654))).map Grid.toRows)
private def box13283_0_gram34_run0 : Option (Grid 12) := box13283_0_gram34_run0Rows.map Grid.ofRows
private theorem box13283_0_gram34_run0_eq : (box13283_0_gram28_right.bind (run row13283Orientation.signs 16 0x9382934242514321218021303210215481a551b4b1a7a89642854265ba548654)) = box13283_0_gram34_run0 := by decide +kernel

private theorem box13283_0_gram34_run : box13283_0_gram28_right.bind (run row13283Orientation.signs 16 0x9382934242514321218021303210215481a551b4b1a7a89642854265ba548654) = box13283_0_gram34_run0 :=
  box13283_0_gram34_run0_eq

def box13283_0_gram34 : Tree 12 := .close 16 0x9382934242514321218021303210215481a551b4b1a7a89642854265ba548654
private theorem box13283_0_gram34_checked : box13283_0_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box13283_0_gram34_run (by decide +kernel)

def box13283_0_gram28 : Tree 12 := .split 2 0xba96a964 4 5 (85065168438236) box13283_0_gram29 box13283_0_gram34
private theorem box13283_0_gram28_checked : box13283_0_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box13283_0_gram28_run box13283_0_gram28_left_eq box13283_0_gram28_right_eq box13283_0_gram29_checked box13283_0_gram34_checked

private def box13283_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram27_right.bind (run row13283Orientation.signs 14 0x516451626152514242a9426561b451b4a96464a9b1a7ba9661a4a964))).map Grid.toRows)
private def box13283_0_gram35_run0 : Option (Grid 12) := box13283_0_gram35_run0Rows.map Grid.ofRows
private theorem box13283_0_gram35_run0_eq : (box13283_0_gram27_right.bind (run row13283Orientation.signs 14 0x516451626152514242a9426561b451b4a96464a9b1a7ba9661a4a964)) = box13283_0_gram35_run0 := by decide +kernel

private theorem box13283_0_gram35_run : box13283_0_gram27_right.bind (run row13283Orientation.signs 14 0x516451626152514242a9426561b451b4a96464a9b1a7ba9661a4a964) = box13283_0_gram35_run0 :=
  box13283_0_gram35_run0_eq

def box13283_0_gram35 : Tree 12 := .close 14 0x516451626152514242a9426561b451b4a96464a9b1a7ba9661a4a964
private theorem box13283_0_gram35_checked : box13283_0_gram35.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box13283_0_gram35_run (by decide +kernel)

def box13283_0_gram27 : Tree 12 := .split 3 0x403143a54285 4 6 (-61246738316794) box13283_0_gram28 box13283_0_gram35
private theorem box13283_0_gram27_checked : box13283_0_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box13283_0_gram27_run box13283_0_gram27_left_eq box13283_0_gram27_right_eq box13283_0_gram28_checked box13283_0_gram35_checked

def box13283_0_gram19 : Tree 12 := .split 1 0x4296 4 5 (61246738316794) box13283_0_gram20 box13283_0_gram27
private theorem box13283_0_gram19_checked : box13283_0_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_0_gram19_run box13283_0_gram19_left_eq box13283_0_gram19_right_eq box13283_0_gram20_checked box13283_0_gram27_checked

def box13283_0_gram1 : Tree 12 := .split 0 0x0 4 6 (-108883598559678) box13283_0_gram2 box13283_0_gram19
private theorem box13283_0_gram1_checked : box13283_0_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_0_gram1_run box13283_0_gram1_left_eq box13283_0_gram1_right_eq box13283_0_gram2_checked box13283_0_gram19_checked

private def box13283_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram0_right.bind (run row13283Orientation.signs 32 0x823121303210218381a2a24142802130321021a8a2414031428021304320321021a8a2414031428021304320321021a884a5a854a241403142802130432054a821a8a89684a5a964a8546452a2413241403142802130432054a884a5a854324140312130432054a8a896a96464523241428084a54031a89643a54285a954a8548654))).map Grid.toRows)
private def box13283_0_gram36_run0 : Option (Grid 12) := box13283_0_gram36_run0Rows.map Grid.ofRows
private theorem box13283_0_gram36_run0_eq : (box13283_0_gram0_right.bind (run row13283Orientation.signs 32 0x823121303210218381a2a24142802130321021a8a2414031428021304320321021a8a2414031428021304320321021a884a5a854a241403142802130432054a821a8a89684a5a964a8546452a2413241403142802130432054a884a5a854324140312130432054a8a896a96464523241428084a54031a89643a54285a954a8548654)) = box13283_0_gram36_run0 := by decide +kernel

private def box13283_0_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram36_run0.bind (run row13283Orientation.signs 32 0x823121303210218381a2a24142802130321021a8a2414031428021304320321021a8a2414031428021304320321021a884a5a854a241403142802130432054a821a8))).map Grid.toRows)
private def box13283_0_gram36_run32 : Option (Grid 12) := box13283_0_gram36_run32Rows.map Grid.ofRows
private theorem box13283_0_gram36_run32_eq : (box13283_0_gram36_run0.bind (run row13283Orientation.signs 32 0x823121303210218381a2a24142802130321021a8a2414031428021304320321021a8a2414031428021304320321021a884a5a854a241403142802130432054a821a8)) = box13283_0_gram36_run32 := by decide +kernel

private def box13283_0_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_0_gram36_run32.bind (run row13283Orientation.signs 1 0x8231))).map Grid.toRows)
private def box13283_0_gram36_run64 : Option (Grid 12) := box13283_0_gram36_run64Rows.map Grid.ofRows
private theorem box13283_0_gram36_run64_eq : (box13283_0_gram36_run32.bind (run row13283Orientation.signs 1 0x8231)) = box13283_0_gram36_run64 := by decide +kernel

private theorem box13283_0_gram36_run : box13283_0_gram0_right.bind (run row13283Orientation.signs 65 0x823121303210218381a2a24142802130321021a8a2414031428021304320321021a8a2414031428021304320321021a884a5a854a241403142802130432054a821a8a89684a5a964a8546452a2413241403142802130432054a884a5a854324140312130432054a8a896a96464523241428084a54031a89643a54285a954a8548654) = box13283_0_gram36_run64 :=
  run_from_eq row13283Orientation.signs 32 33 0x823121303210218381a2a24142802130321021a8a2414031428021304320321021a8a2414031428021304320321021a884a5a854a241403142802130432054a821a8a89684a5a964a8546452a2413241403142802130432054a884a5a854324140312130432054a8a896a96464523241428084a54031a89643a54285a954a8548654 box13283_0_gram36_run0_eq (run_from_eq row13283Orientation.signs 32 1 0x823121303210218381a2a24142802130321021a8a2414031428021304320321021a8a2414031428021304320321021a884a5a854a241403142802130432054a821a8 box13283_0_gram36_run32_eq (box13283_0_gram36_run64_eq))

def box13283_0_gram36 : Tree 12 := .close 65 0x823121303210218381a2a24142802130321021a8a2414031428021304320321021a8a2414031428021304320321021a884a5a854a241403142802130432054a821a8a89684a5a964a8546452a2413241403142802130432054a884a5a854324140312130432054a8a896a96464523241428084a54031a89643a54285a954a8548654
private theorem box13283_0_gram36_checked : box13283_0_gram36.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_0_gram36_run (by decide +kernel)

def box13283_0_gram0 : Tree 12 := .split 15 0x5062605221303210506260522130321040312130321043a5958221303210 4 5 (108883598559678) box13283_0_gram1 box13283_0_gram36
private theorem box13283_0_gram0_checked : box13283_0_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_0_start = true :=
  Tree.checkToFrom_split_eq box13283_0_gram0_run box13283_0_gram0_left_eq box13283_0_gram0_right_eq box13283_0_gram1_checked box13283_0_gram36_checked

def box13283_0 : CoherenceTree 12 := .box box13283_0_gram0

theorem box13283_0_checked : box13283_0.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box13283_0_gram0)
    box13283_0_start_eq box13283_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
