module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box13283_6_start : Option (Grid 12) := box13283_6_startRows.map Grid.ofRows
private theorem box13283_6_start_eq : (some (angleStart row13283Pattern row13283Cuts (206004498580110, 206373934487043))) = box13283_6_start := by decide +kernel

private def box13283_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_start.bind (run row13283Orientation.signs 18 0x61205062605221303210506260522130321021303210213032102130321043a542859582))).map Grid.toRows)
private def box13283_6_gram0_run0 : Option (Grid 12) := box13283_6_gram0_run0Rows.map Grid.ofRows
private theorem box13283_6_gram0_run0_eq : (box13283_6_start.bind (run row13283Orientation.signs 18 0x61205062605221303210506260522130321021303210213032102130321043a542859582)) = box13283_6_gram0_run0 := by decide +kernel

private theorem box13283_6_gram0_run : box13283_6_start.bind (run row13283Orientation.signs 18 0x61205062605221303210506260522130321021303210213032102130321043a542859582) = box13283_6_gram0_run0 :=
  box13283_6_gram0_run0_eq

private def box13283_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram0_run0 0 0 4 5 (113219021286510) false).map Grid.toRows)
private def box13283_6_gram0_left : Option (Grid 12) := box13283_6_gram0_leftRows.map Grid.ofRows
private theorem box13283_6_gram0_left_eq : splitChild? row13283Orientation.signs box13283_6_gram0_run0 0 0 4 5 (113219021286510) false = box13283_6_gram0_left := by decide +kernel

private def box13283_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram0_run0 0 0 4 5 (113219021286510) true).map Grid.toRows)
private def box13283_6_gram0_right : Option (Grid 12) := box13283_6_gram0_rightRows.map Grid.ofRows
private theorem box13283_6_gram0_right_eq : splitChild? row13283Orientation.signs box13283_6_gram0_run0 0 0 4 5 (113219021286510) true = box13283_6_gram0_right := by decide +kernel

private theorem box13283_6_gram1_run : box13283_6_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_6_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_6_gram0_left

private def box13283_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram0_left 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box13283_6_gram1_left : Option (Grid 12) := box13283_6_gram1_leftRows.map Grid.ofRows
private theorem box13283_6_gram1_left_eq : splitChild? row13283Orientation.signs box13283_6_gram0_left 0 0 4 6 (-113219021286511) false = box13283_6_gram1_left := by decide +kernel

private def box13283_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram0_left 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box13283_6_gram1_right : Option (Grid 12) := box13283_6_gram1_rightRows.map Grid.ofRows
private theorem box13283_6_gram1_right_eq : splitChild? row13283Orientation.signs box13283_6_gram0_left 0 0 4 6 (-113219021286511) true = box13283_6_gram1_right := by decide +kernel

private def box13283_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_6_gram2_run0 : Option (Grid 12) := box13283_6_gram2_run0Rows.map Grid.ofRows
private theorem box13283_6_gram2_run0_eq : (box13283_6_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_6_gram2_run0 := by decide +kernel

private theorem box13283_6_gram2_run : box13283_6_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_6_gram2_run0 :=
  box13283_6_gram2_run0_eq

private def box13283_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram2_run0 0 0 4 5 (66641564686244) false).map Grid.toRows)
private def box13283_6_gram2_left : Option (Grid 12) := box13283_6_gram2_leftRows.map Grid.ofRows
private theorem box13283_6_gram2_left_eq : splitChild? row13283Orientation.signs box13283_6_gram2_run0 0 0 4 5 (66641564686244) false = box13283_6_gram2_left := by decide +kernel

private def box13283_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram2_run0 0 0 4 5 (66641564686244) true).map Grid.toRows)
private def box13283_6_gram2_right : Option (Grid 12) := box13283_6_gram2_rightRows.map Grid.ofRows
private theorem box13283_6_gram2_right_eq : splitChild? row13283Orientation.signs box13283_6_gram2_run0 0 0 4 5 (66641564686244) true = box13283_6_gram2_right := by decide +kernel

private theorem box13283_6_gram3_run : box13283_6_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_6_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_6_gram2_left

private def box13283_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram2_left 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box13283_6_gram3_left : Option (Grid 12) := box13283_6_gram3_leftRows.map Grid.ofRows
private theorem box13283_6_gram3_left_eq : splitChild? row13283Orientation.signs box13283_6_gram2_left 0 0 4 6 (-159796477886777) false = box13283_6_gram3_left := by decide +kernel

private def box13283_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram2_left 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box13283_6_gram3_right : Option (Grid 12) := box13283_6_gram3_rightRows.map Grid.ofRows
private theorem box13283_6_gram3_right_eq : splitChild? row13283Orientation.signs box13283_6_gram2_left 0 0 4 6 (-159796477886777) true = box13283_6_gram3_right := by decide +kernel

private def box13283_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram3_left.bind (run row13283Orientation.signs 29 0x652060986085806586945084849290625062605290414031428042858265869450848492408243714031428043a774b68496426591a4a9648654))).map Grid.toRows)
private def box13283_6_gram4_run0 : Option (Grid 12) := box13283_6_gram4_run0Rows.map Grid.ofRows
private theorem box13283_6_gram4_run0_eq : (box13283_6_gram3_left.bind (run row13283Orientation.signs 29 0x652060986085806586945084849290625062605290414031428042858265869450848492408243714031428043a774b68496426591a4a9648654)) = box13283_6_gram4_run0 := by decide +kernel

private theorem box13283_6_gram4_run : box13283_6_gram3_left.bind (run row13283Orientation.signs 29 0x652060986085806586945084849290625062605290414031428042858265869450848492408243714031428043a774b68496426591a4a9648654) = box13283_6_gram4_run0 :=
  box13283_6_gram4_run0_eq

def box13283_6_gram4 : Tree 12 := .close 29 0x652060986085806586945084849290625062605290414031428042858265869450848492408243714031428043a774b68496426591a4a9648654
private theorem box13283_6_gram4_checked : box13283_6_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_6_gram4_run (by decide +kernel)

private theorem box13283_6_gram5_run : box13283_6_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_6_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_6_gram3_right

private def box13283_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram3_right 0 0 4 5 (43352836386111) false).map Grid.toRows)
private def box13283_6_gram5_left : Option (Grid 12) := box13283_6_gram5_leftRows.map Grid.ofRows
private theorem box13283_6_gram5_left_eq : splitChild? row13283Orientation.signs box13283_6_gram3_right 0 0 4 5 (43352836386111) false = box13283_6_gram5_left := by decide +kernel

private def box13283_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram3_right 0 0 4 5 (43352836386111) true).map Grid.toRows)
private def box13283_6_gram5_right : Option (Grid 12) := box13283_6_gram5_rightRows.map Grid.ofRows
private theorem box13283_6_gram5_right_eq : splitChild? row13283Orientation.signs box13283_6_gram3_right 0 0 4 5 (43352836386111) true = box13283_6_gram5_right := by decide +kernel

private theorem box13283_6_gram6_run : box13283_6_gram5_left.bind (run row13283Orientation.signs 0 0x0) = box13283_6_gram5_left :=
  run_from_zero row13283Orientation.signs 0 box13283_6_gram5_left

private def box13283_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram5_left 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box13283_6_gram6_left : Option (Grid 12) := box13283_6_gram6_leftRows.map Grid.ofRows
private theorem box13283_6_gram6_left_eq : splitChild? row13283Orientation.signs box13283_6_gram5_left 0 0 4 6 (-136507749586644) false = box13283_6_gram6_left := by decide +kernel

private def box13283_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram5_left 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box13283_6_gram6_right : Option (Grid 12) := box13283_6_gram6_rightRows.map Grid.ofRows
private theorem box13283_6_gram6_right_eq : splitChild? row13283Orientation.signs box13283_6_gram5_left 0 0 4 6 (-136507749586644) true = box13283_6_gram6_right := by decide +kernel

private def box13283_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram6_left.bind (run row13283Orientation.signs 18 0x40855084805484925062605240314280431050848492408242a68496a2964265a9648654))).map Grid.toRows)
private def box13283_6_gram7_run0 : Option (Grid 12) := box13283_6_gram7_run0Rows.map Grid.ofRows
private theorem box13283_6_gram7_run0_eq : (box13283_6_gram6_left.bind (run row13283Orientation.signs 18 0x40855084805484925062605240314280431050848492408242a68496a2964265a9648654)) = box13283_6_gram7_run0 := by decide +kernel

private theorem box13283_6_gram7_run : box13283_6_gram6_left.bind (run row13283Orientation.signs 18 0x40855084805484925062605240314280431050848492408242a68496a2964265a9648654) = box13283_6_gram7_run0 :=
  box13283_6_gram7_run0_eq

def box13283_6_gram7 : Tree 12 := .close 18 0x40855084805484925062605240314280431050848492408242a68496a2964265a9648654
private theorem box13283_6_gram7_checked : box13283_6_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_6_gram7_run (by decide +kernel)

private def box13283_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram6_right.bind (run row13283Orientation.signs 14 0x842040868465826586948492605250428420426542a68496a296a964))).map Grid.toRows)
private def box13283_6_gram8_run0 : Option (Grid 12) := box13283_6_gram8_run0Rows.map Grid.ofRows
private theorem box13283_6_gram8_run0_eq : (box13283_6_gram6_right.bind (run row13283Orientation.signs 14 0x842040868465826586948492605250428420426542a68496a296a964)) = box13283_6_gram8_run0 := by decide +kernel

private theorem box13283_6_gram8_run : box13283_6_gram6_right.bind (run row13283Orientation.signs 14 0x842040868465826586948492605250428420426542a68496a296a964) = box13283_6_gram8_run0 :=
  box13283_6_gram8_run0_eq

def box13283_6_gram8 : Tree 12 := .close 14 0x842040868465826586948492605250428420426542a68496a296a964
private theorem box13283_6_gram8_checked : box13283_6_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box13283_6_gram8_run (by decide +kernel)

def box13283_6_gram6 : Tree 12 := .split 0 0x0 4 6 (-136507749586644) box13283_6_gram7 box13283_6_gram8
private theorem box13283_6_gram6_checked : box13283_6_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_6_gram6_run box13283_6_gram6_left_eq box13283_6_gram6_right_eq box13283_6_gram7_checked box13283_6_gram8_checked

private def box13283_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram5_right.bind (run row13283Orientation.signs 1 0x4285))).map Grid.toRows)
private def box13283_6_gram9_run0 : Option (Grid 12) := box13283_6_gram9_run0Rows.map Grid.ofRows
private theorem box13283_6_gram9_run0_eq : (box13283_6_gram5_right.bind (run row13283Orientation.signs 1 0x4285)) = box13283_6_gram9_run0 := by decide +kernel

private theorem box13283_6_gram9_run : box13283_6_gram5_right.bind (run row13283Orientation.signs 1 0x4285) = box13283_6_gram9_run0 :=
  box13283_6_gram9_run0_eq

private def box13283_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram9_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box13283_6_gram9_left : Option (Grid 12) := box13283_6_gram9_leftRows.map Grid.ofRows
private theorem box13283_6_gram9_left_eq : splitChild? row13283Orientation.signs box13283_6_gram9_run0 0 0 4 6 (-136507749586644) false = box13283_6_gram9_left := by decide +kernel

private def box13283_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram9_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box13283_6_gram9_right : Option (Grid 12) := box13283_6_gram9_rightRows.map Grid.ofRows
private theorem box13283_6_gram9_right_eq : splitChild? row13283Orientation.signs box13283_6_gram9_run0 0 0 4 6 (-136507749586644) true = box13283_6_gram9_right := by decide +kernel

private def box13283_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram9_left.bind (run row13283Orientation.signs 14 0x842042102194918484924082428042a68496a295426595a4a9648654))).map Grid.toRows)
private def box13283_6_gram10_run0 : Option (Grid 12) := box13283_6_gram10_run0Rows.map Grid.ofRows
private theorem box13283_6_gram10_run0_eq : (box13283_6_gram9_left.bind (run row13283Orientation.signs 14 0x842042102194918484924082428042a68496a295426595a4a9648654)) = box13283_6_gram10_run0 := by decide +kernel

private theorem box13283_6_gram10_run : box13283_6_gram9_left.bind (run row13283Orientation.signs 14 0x842042102194918484924082428042a68496a295426595a4a9648654) = box13283_6_gram10_run0 :=
  box13283_6_gram10_run0_eq

def box13283_6_gram10 : Tree 12 := .close 14 0x842042102194918484924082428042a68496a295426595a4a9648654
private theorem box13283_6_gram10_checked : box13283_6_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box13283_6_gram10_run (by decide +kernel)

private def box13283_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram9_right.bind (run row13283Orientation.signs 3 0x849691a4a964))).map Grid.toRows)
private def box13283_6_gram11_run0 : Option (Grid 12) := box13283_6_gram11_run0Rows.map Grid.ofRows
private theorem box13283_6_gram11_run0_eq : (box13283_6_gram9_right.bind (run row13283Orientation.signs 3 0x849691a4a964)) = box13283_6_gram11_run0 := by decide +kernel

private theorem box13283_6_gram11_run : box13283_6_gram9_right.bind (run row13283Orientation.signs 3 0x849691a4a964) = box13283_6_gram11_run0 :=
  box13283_6_gram11_run0_eq

private def box13283_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram11_run0 0 0 4 5 (54997200536177) false).map Grid.toRows)
private def box13283_6_gram11_left : Option (Grid 12) := box13283_6_gram11_leftRows.map Grid.ofRows
private theorem box13283_6_gram11_left_eq : splitChild? row13283Orientation.signs box13283_6_gram11_run0 0 0 4 5 (54997200536177) false = box13283_6_gram11_left := by decide +kernel

private def box13283_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram11_run0 0 0 4 5 (54997200536177) true).map Grid.toRows)
private def box13283_6_gram11_right : Option (Grid 12) := box13283_6_gram11_rightRows.map Grid.ofRows
private theorem box13283_6_gram11_right_eq : splitChild? row13283Orientation.signs box13283_6_gram11_run0 0 0 4 5 (54997200536177) true = box13283_6_gram11_right := by decide +kernel

private def box13283_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram11_left.bind (run row13283Orientation.signs 5 0x86948654849284204265))).map Grid.toRows)
private def box13283_6_gram12_run0 : Option (Grid 12) := box13283_6_gram12_run0Rows.map Grid.ofRows
private theorem box13283_6_gram12_run0_eq : (box13283_6_gram11_left.bind (run row13283Orientation.signs 5 0x86948654849284204265)) = box13283_6_gram12_run0 := by decide +kernel

private theorem box13283_6_gram12_run : box13283_6_gram11_left.bind (run row13283Orientation.signs 5 0x86948654849284204265) = box13283_6_gram12_run0 :=
  box13283_6_gram12_run0_eq

def box13283_6_gram12 : Tree 12 := .close 5 0x86948654849284204265
private theorem box13283_6_gram12_checked : box13283_6_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box13283_6_gram12_run (by decide +kernel)

private def box13283_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram11_right.bind (run row13283Orientation.signs 19 0x4085508484925092408290625062605290414031428043105084408284964285426595a48654))).map Grid.toRows)
private def box13283_6_gram13_run0 : Option (Grid 12) := box13283_6_gram13_run0Rows.map Grid.ofRows
private theorem box13283_6_gram13_run0_eq : (box13283_6_gram11_right.bind (run row13283Orientation.signs 19 0x4085508484925092408290625062605290414031428043105084408284964285426595a48654)) = box13283_6_gram13_run0 := by decide +kernel

private theorem box13283_6_gram13_run : box13283_6_gram11_right.bind (run row13283Orientation.signs 19 0x4085508484925092408290625062605290414031428043105084408284964285426595a48654) = box13283_6_gram13_run0 :=
  box13283_6_gram13_run0_eq

def box13283_6_gram13 : Tree 12 := .close 19 0x4085508484925092408290625062605290414031428043105084408284964285426595a48654
private theorem box13283_6_gram13_checked : box13283_6_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box13283_6_gram13_run (by decide +kernel)

def box13283_6_gram11 : Tree 12 := .split 3 0x849691a4a964 4 5 (54997200536177) box13283_6_gram12 box13283_6_gram13
private theorem box13283_6_gram11_checked : box13283_6_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box13283_6_gram11_run box13283_6_gram11_left_eq box13283_6_gram11_right_eq box13283_6_gram12_checked box13283_6_gram13_checked

def box13283_6_gram9 : Tree 12 := .split 1 0x4285 4 6 (-136507749586644) box13283_6_gram10 box13283_6_gram11
private theorem box13283_6_gram9_checked : box13283_6_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_6_gram9_run box13283_6_gram9_left_eq box13283_6_gram9_right_eq box13283_6_gram10_checked box13283_6_gram11_checked

def box13283_6_gram5 : Tree 12 := .split 0 0x0 4 5 (43352836386111) box13283_6_gram6 box13283_6_gram9
private theorem box13283_6_gram5_checked : box13283_6_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_6_gram5_run box13283_6_gram5_left_eq box13283_6_gram5_right_eq box13283_6_gram6_checked box13283_6_gram9_checked

def box13283_6_gram3 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box13283_6_gram4 box13283_6_gram5
private theorem box13283_6_gram3_checked : box13283_6_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_6_gram3_run box13283_6_gram3_left_eq box13283_6_gram3_right_eq box13283_6_gram4_checked box13283_6_gram5_checked

private def box13283_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284914393424280431040828492428584654265))).map Grid.toRows)
private def box13283_6_gram14_run0 : Option (Grid 12) := box13283_6_gram14_run0Rows.map Grid.ofRows
private theorem box13283_6_gram14_run0_eq : (box13283_6_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284914393424280431040828492428584654265)) = box13283_6_gram14_run0 := by decide +kernel

private theorem box13283_6_gram14_run : box13283_6_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284914393424280431040828492428584654265) = box13283_6_gram14_run0 :=
  box13283_6_gram14_run0_eq

def box13283_6_gram14 : Tree 12 := .close 12 0x321021943284914393424280431040828492428584654265
private theorem box13283_6_gram14_checked : box13283_6_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box13283_6_gram14_run (by decide +kernel)

def box13283_6_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (66641564686244) box13283_6_gram3 box13283_6_gram14
private theorem box13283_6_gram2_checked : box13283_6_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_6_gram2_run box13283_6_gram2_left_eq box13283_6_gram2_right_eq box13283_6_gram3_checked box13283_6_gram14_checked

private theorem box13283_6_gram15_run : box13283_6_gram1_right.bind (run row13283Orientation.signs 0 0x0) = box13283_6_gram1_right :=
  run_from_zero row13283Orientation.signs 0 box13283_6_gram1_right

private def box13283_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram1_right 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box13283_6_gram15_left : Option (Grid 12) := box13283_6_gram15_leftRows.map Grid.ofRows
private theorem box13283_6_gram15_left_eq : splitChild? row13283Orientation.signs box13283_6_gram1_right 0 0 4 6 (-66641564686245) false = box13283_6_gram15_left := by decide +kernel

private def box13283_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram1_right 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box13283_6_gram15_right : Option (Grid 12) := box13283_6_gram15_rightRows.map Grid.ofRows
private theorem box13283_6_gram15_right_eq : splitChild? row13283Orientation.signs box13283_6_gram1_right 0 0 4 6 (-66641564686245) true = box13283_6_gram15_right := by decide +kernel

private def box13283_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram15_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_6_gram16_run0 : Option (Grid 12) := box13283_6_gram16_run0Rows.map Grid.ofRows
private theorem box13283_6_gram16_run0_eq : (box13283_6_gram15_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_6_gram16_run0 := by decide +kernel

private theorem box13283_6_gram16_run : box13283_6_gram15_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_6_gram16_run0 :=
  box13283_6_gram16_run0_eq

private def box13283_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram16_run0 0 0 4 5 (66641564686244) false).map Grid.toRows)
private def box13283_6_gram16_left : Option (Grid 12) := box13283_6_gram16_leftRows.map Grid.ofRows
private theorem box13283_6_gram16_left_eq : splitChild? row13283Orientation.signs box13283_6_gram16_run0 0 0 4 5 (66641564686244) false = box13283_6_gram16_left := by decide +kernel

private def box13283_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram16_run0 0 0 4 5 (66641564686244) true).map Grid.toRows)
private def box13283_6_gram16_right : Option (Grid 12) := box13283_6_gram16_rightRows.map Grid.ofRows
private theorem box13283_6_gram16_right_eq : splitChild? row13283Orientation.signs box13283_6_gram16_run0 0 0 4 5 (66641564686244) true = box13283_6_gram16_right := by decide +kernel

private theorem box13283_6_gram17_run : box13283_6_gram16_left.bind (run row13283Orientation.signs 0 0x0) = box13283_6_gram16_left :=
  run_from_zero row13283Orientation.signs 0 box13283_6_gram16_left

private def box13283_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram16_left 0 0 4 5 (43352836386111) false).map Grid.toRows)
private def box13283_6_gram17_left : Option (Grid 12) := box13283_6_gram17_leftRows.map Grid.ofRows
private theorem box13283_6_gram17_left_eq : splitChild? row13283Orientation.signs box13283_6_gram16_left 0 0 4 5 (43352836386111) false = box13283_6_gram17_left := by decide +kernel

private def box13283_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram16_left 0 0 4 5 (43352836386111) true).map Grid.toRows)
private def box13283_6_gram17_right : Option (Grid 12) := box13283_6_gram17_rightRows.map Grid.ofRows
private theorem box13283_6_gram17_right_eq : splitChild? row13283Orientation.signs box13283_6_gram16_left 0 0 4 5 (43352836386111) true = box13283_6_gram17_right := by decide +kernel

private def box13283_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram17_left.bind (run row13283Orientation.signs 26 0x652050986085906586948654605450626052904140318450431060549062506260526054504240314310405250424031426595a4))).map Grid.toRows)
private def box13283_6_gram18_run0 : Option (Grid 12) := box13283_6_gram18_run0Rows.map Grid.ofRows
private theorem box13283_6_gram18_run0_eq : (box13283_6_gram17_left.bind (run row13283Orientation.signs 26 0x652050986085906586948654605450626052904140318450431060549062506260526054504240314310405250424031426595a4)) = box13283_6_gram18_run0 := by decide +kernel

private theorem box13283_6_gram18_run : box13283_6_gram17_left.bind (run row13283Orientation.signs 26 0x652050986085906586948654605450626052904140318450431060549062506260526054504240314310405250424031426595a4) = box13283_6_gram18_run0 :=
  box13283_6_gram18_run0_eq

def box13283_6_gram18 : Tree 12 := .close 26 0x652050986085906586948654605450626052904140318450431060549062506260526054504240314310405250424031426595a4
private theorem box13283_6_gram18_checked : box13283_6_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box13283_6_gram18_run (by decide +kernel)

private def box13283_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram17_right.bind (run row13283Orientation.signs 3 0x428551a4ba54))).map Grid.toRows)
private def box13283_6_gram19_run0 : Option (Grid 12) := box13283_6_gram19_run0Rows.map Grid.ofRows
private theorem box13283_6_gram19_run0_eq : (box13283_6_gram17_right.bind (run row13283Orientation.signs 3 0x428551a4ba54)) = box13283_6_gram19_run0 := by decide +kernel

private theorem box13283_6_gram19_run : box13283_6_gram17_right.bind (run row13283Orientation.signs 3 0x428551a4ba54) = box13283_6_gram19_run0 :=
  box13283_6_gram19_run0_eq

private def box13283_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram19_run0 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box13283_6_gram19_left : Option (Grid 12) := box13283_6_gram19_leftRows.map Grid.ofRows
private theorem box13283_6_gram19_left_eq : splitChild? row13283Orientation.signs box13283_6_gram19_run0 0 0 4 6 (-89930292986378) false = box13283_6_gram19_left := by decide +kernel

private def box13283_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram19_run0 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box13283_6_gram19_right : Option (Grid 12) := box13283_6_gram19_rightRows.map Grid.ofRows
private theorem box13283_6_gram19_right_eq : splitChild? row13283Orientation.signs box13283_6_gram19_run0 0 0 4 6 (-89930292986378) true = box13283_6_gram19_right := by decide +kernel

private def box13283_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram19_left.bind (run row13283Orientation.signs 32 0x639463549382534282314321428021308120321084968165216551a4a1946194865461545142403143212130321021b9b1a791b4b9a4ba64b254b1545142ba964265a964))).map Grid.toRows)
private def box13283_6_gram20_run0 : Option (Grid 12) := box13283_6_gram20_run0Rows.map Grid.ofRows
private theorem box13283_6_gram20_run0_eq : (box13283_6_gram19_left.bind (run row13283Orientation.signs 32 0x639463549382534282314321428021308120321084968165216551a4a1946194865461545142403143212130321021b9b1a791b4b9a4ba64b254b1545142ba964265a964)) = box13283_6_gram20_run0 := by decide +kernel

private def box13283_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram20_run0.bind (run row13283Orientation.signs 2 0x63946354))).map Grid.toRows)
private def box13283_6_gram20_run32 : Option (Grid 12) := box13283_6_gram20_run32Rows.map Grid.ofRows
private theorem box13283_6_gram20_run32_eq : (box13283_6_gram20_run0.bind (run row13283Orientation.signs 2 0x63946354)) = box13283_6_gram20_run32 := by decide +kernel

private theorem box13283_6_gram20_run : box13283_6_gram19_left.bind (run row13283Orientation.signs 34 0x639463549382534282314321428021308120321084968165216551a4a1946194865461545142403143212130321021b9b1a791b4b9a4ba64b254b1545142ba964265a964) = box13283_6_gram20_run32 :=
  run_from_eq row13283Orientation.signs 32 2 0x639463549382534282314321428021308120321084968165216551a4a1946194865461545142403143212130321021b9b1a791b4b9a4ba64b254b1545142ba964265a964 box13283_6_gram20_run0_eq (box13283_6_gram20_run32_eq)

def box13283_6_gram20 : Tree 12 := .close 34 0x639463549382534282314321428021308120321084968165216551a4a1946194865461545142403143212130321021b9b1a791b4b9a4ba64b254b1545142ba964265a964
private theorem box13283_6_gram20_checked : box13283_6_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box13283_6_gram20_run (by decide +kernel)

private def box13283_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram19_right.bind (run row13283Orientation.signs 20 0x5096908590626052504290414031431091b4b9a4ba649564b154405251424031ba96426595a4a964))).map Grid.toRows)
private def box13283_6_gram21_run0 : Option (Grid 12) := box13283_6_gram21_run0Rows.map Grid.ofRows
private theorem box13283_6_gram21_run0_eq : (box13283_6_gram19_right.bind (run row13283Orientation.signs 20 0x5096908590626052504290414031431091b4b9a4ba649564b154405251424031ba96426595a4a964)) = box13283_6_gram21_run0 := by decide +kernel

private theorem box13283_6_gram21_run : box13283_6_gram19_right.bind (run row13283Orientation.signs 20 0x5096908590626052504290414031431091b4b9a4ba649564b154405251424031ba96426595a4a964) = box13283_6_gram21_run0 :=
  box13283_6_gram21_run0_eq

def box13283_6_gram21 : Tree 12 := .close 20 0x5096908590626052504290414031431091b4b9a4ba649564b154405251424031ba96426595a4a964
private theorem box13283_6_gram21_checked : box13283_6_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box13283_6_gram21_run (by decide +kernel)

def box13283_6_gram19 : Tree 12 := .split 3 0x428551a4ba54 4 6 (-89930292986378) box13283_6_gram20 box13283_6_gram21
private theorem box13283_6_gram19_checked : box13283_6_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box13283_6_gram19_run box13283_6_gram19_left_eq box13283_6_gram19_right_eq box13283_6_gram20_checked box13283_6_gram21_checked

def box13283_6_gram17 : Tree 12 := .split 0 0x0 4 5 (43352836386111) box13283_6_gram18 box13283_6_gram19
private theorem box13283_6_gram17_checked : box13283_6_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box13283_6_gram17_run box13283_6_gram17_left_eq box13283_6_gram17_right_eq box13283_6_gram18_checked box13283_6_gram19_checked

private def box13283_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram16_right.bind (run row13283Orientation.signs 3 0x4031428551a4))).map Grid.toRows)
private def box13283_6_gram22_run0 : Option (Grid 12) := box13283_6_gram22_run0Rows.map Grid.ofRows
private theorem box13283_6_gram22_run0_eq : (box13283_6_gram16_right.bind (run row13283Orientation.signs 3 0x4031428551a4)) = box13283_6_gram22_run0 := by decide +kernel

private theorem box13283_6_gram22_run : box13283_6_gram16_right.bind (run row13283Orientation.signs 3 0x4031428551a4) = box13283_6_gram22_run0 :=
  box13283_6_gram22_run0_eq

private def box13283_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram22_run0 0 0 4 5 (89930292986377) false).map Grid.toRows)
private def box13283_6_gram22_left : Option (Grid 12) := box13283_6_gram22_leftRows.map Grid.ofRows
private theorem box13283_6_gram22_left_eq : splitChild? row13283Orientation.signs box13283_6_gram22_run0 0 0 4 5 (89930292986377) false = box13283_6_gram22_left := by decide +kernel

private def box13283_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram22_run0 0 0 4 5 (89930292986377) true).map Grid.toRows)
private def box13283_6_gram22_right : Option (Grid 12) := box13283_6_gram22_rightRows.map Grid.ofRows
private theorem box13283_6_gram22_right_eq : splitChild? row13283Orientation.signs box13283_6_gram22_run0 0 0 4 5 (89930292986377) true = box13283_6_gram22_right := by decide +kernel

private theorem box13283_6_gram23_run : box13283_6_gram22_left.bind (run row13283Orientation.signs 0 0x0) = box13283_6_gram22_left :=
  run_from_zero row13283Orientation.signs 0 box13283_6_gram22_left

private def box13283_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram22_left 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box13283_6_gram23_left : Option (Grid 12) := box13283_6_gram23_leftRows.map Grid.ofRows
private theorem box13283_6_gram23_left_eq : splitChild? row13283Orientation.signs box13283_6_gram22_left 0 0 4 6 (-89930292986378) false = box13283_6_gram23_left := by decide +kernel

private def box13283_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram22_left 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box13283_6_gram23_right : Option (Grid 12) := box13283_6_gram23_rightRows.map Grid.ofRows
private theorem box13283_6_gram23_right_eq : splitChild? row13283Orientation.signs box13283_6_gram22_left 0 0 4 6 (-89930292986378) true = box13283_6_gram23_right := by decide +kernel

private def box13283_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram23_left.bind (run row13283Orientation.signs 4 0xba968496a9648654))).map Grid.toRows)
private def box13283_6_gram24_run0 : Option (Grid 12) := box13283_6_gram24_run0Rows.map Grid.ofRows
private theorem box13283_6_gram24_run0_eq : (box13283_6_gram23_left.bind (run row13283Orientation.signs 4 0xba968496a9648654)) = box13283_6_gram24_run0 := by decide +kernel

private theorem box13283_6_gram24_run : box13283_6_gram23_left.bind (run row13283Orientation.signs 4 0xba968496a9648654) = box13283_6_gram24_run0 :=
  box13283_6_gram24_run0_eq

private def box13283_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram24_run0 0 0 4 5 (78285928836310) false).map Grid.toRows)
private def box13283_6_gram24_left : Option (Grid 12) := box13283_6_gram24_leftRows.map Grid.ofRows
private theorem box13283_6_gram24_left_eq : splitChild? row13283Orientation.signs box13283_6_gram24_run0 0 0 4 5 (78285928836310) false = box13283_6_gram24_left := by decide +kernel

private def box13283_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram24_run0 0 0 4 5 (78285928836310) true).map Grid.toRows)
private def box13283_6_gram24_right : Option (Grid 12) := box13283_6_gram24_rightRows.map Grid.ofRows
private theorem box13283_6_gram24_right_eq : splitChild? row13283Orientation.signs box13283_6_gram24_run0 0 0 4 5 (78285928836310) true = box13283_6_gram24_right := by decide +kernel

private def box13283_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram24_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265))).map Grid.toRows)
private def box13283_6_gram25_run0 : Option (Grid 12) := box13283_6_gram25_run0Rows.map Grid.ofRows
private theorem box13283_6_gram25_run0_eq : (box13283_6_gram24_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265)) = box13283_6_gram25_run0 := by decide +kernel

private theorem box13283_6_gram25_run : box13283_6_gram24_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265) = box13283_6_gram25_run0 :=
  box13283_6_gram25_run0_eq

def box13283_6_gram25 : Tree 12 := .close 7 0x8065869460525042428084204265
private theorem box13283_6_gram25_checked : box13283_6_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box13283_6_gram25_run (by decide +kernel)

private def box13283_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram24_right.bind (run row13283Orientation.signs 17 0x8420421021b991b4b254b154408251424031b1a7849643a542854265b9a4ba548654))).map Grid.toRows)
private def box13283_6_gram26_run0 : Option (Grid 12) := box13283_6_gram26_run0Rows.map Grid.ofRows
private theorem box13283_6_gram26_run0_eq : (box13283_6_gram24_right.bind (run row13283Orientation.signs 17 0x8420421021b991b4b254b154408251424031b1a7849643a542854265b9a4ba548654)) = box13283_6_gram26_run0 := by decide +kernel

private theorem box13283_6_gram26_run : box13283_6_gram24_right.bind (run row13283Orientation.signs 17 0x8420421021b991b4b254b154408251424031b1a7849643a542854265b9a4ba548654) = box13283_6_gram26_run0 :=
  box13283_6_gram26_run0_eq

def box13283_6_gram26 : Tree 12 := .close 17 0x8420421021b991b4b254b154408251424031b1a7849643a542854265b9a4ba548654
private theorem box13283_6_gram26_checked : box13283_6_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box13283_6_gram26_run (by decide +kernel)

def box13283_6_gram24 : Tree 12 := .split 4 0xba968496a9648654 4 5 (78285928836310) box13283_6_gram25 box13283_6_gram26
private theorem box13283_6_gram24_checked : box13283_6_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box13283_6_gram24_run box13283_6_gram24_left_eq box13283_6_gram24_right_eq box13283_6_gram25_checked box13283_6_gram26_checked

private def box13283_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram23_right.bind (run row13283Orientation.signs 16 0x51b4516261525142425121303210b1a7ba5421545142ba96426561a4a964a564))).map Grid.toRows)
private def box13283_6_gram27_run0 : Option (Grid 12) := box13283_6_gram27_run0Rows.map Grid.ofRows
private theorem box13283_6_gram27_run0_eq : (box13283_6_gram23_right.bind (run row13283Orientation.signs 16 0x51b4516261525142425121303210b1a7ba5421545142ba96426561a4a964a564)) = box13283_6_gram27_run0 := by decide +kernel

private theorem box13283_6_gram27_run : box13283_6_gram23_right.bind (run row13283Orientation.signs 16 0x51b4516261525142425121303210b1a7ba5421545142ba96426561a4a964a564) = box13283_6_gram27_run0 :=
  box13283_6_gram27_run0_eq

def box13283_6_gram27 : Tree 12 := .close 16 0x51b4516261525142425121303210b1a7ba5421545142ba96426561a4a964a564
private theorem box13283_6_gram27_checked : box13283_6_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box13283_6_gram27_run (by decide +kernel)

def box13283_6_gram23 : Tree 12 := .split 0 0x0 4 6 (-89930292986378) box13283_6_gram24 box13283_6_gram27
private theorem box13283_6_gram23_checked : box13283_6_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box13283_6_gram23_run box13283_6_gram23_left_eq box13283_6_gram23_right_eq box13283_6_gram24_checked box13283_6_gram27_checked

private def box13283_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram22_right.bind (run row13283Orientation.signs 6 0xb2545142403143a542854265))).map Grid.toRows)
private def box13283_6_gram28_run0 : Option (Grid 12) := box13283_6_gram28_run0Rows.map Grid.ofRows
private theorem box13283_6_gram28_run0_eq : (box13283_6_gram22_right.bind (run row13283Orientation.signs 6 0xb2545142403143a542854265)) = box13283_6_gram28_run0 := by decide +kernel

private theorem box13283_6_gram28_run : box13283_6_gram22_right.bind (run row13283Orientation.signs 6 0xb2545142403143a542854265) = box13283_6_gram28_run0 :=
  box13283_6_gram28_run0_eq

private def box13283_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram28_run0 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box13283_6_gram28_left : Option (Grid 12) := box13283_6_gram28_leftRows.map Grid.ofRows
private theorem box13283_6_gram28_left_eq : splitChild? row13283Orientation.signs box13283_6_gram28_run0 0 0 4 6 (-89930292986378) false = box13283_6_gram28_left := by decide +kernel

private def box13283_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram28_run0 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box13283_6_gram28_right : Option (Grid 12) := box13283_6_gram28_rightRows.map Grid.ofRows
private theorem box13283_6_gram28_right_eq : splitChild? row13283Orientation.signs box13283_6_gram28_run0 0 0 4 6 (-89930292986378) true = box13283_6_gram28_right := by decide +kernel

private def box13283_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram28_left.bind (run row13283Orientation.signs 7 0x4082428084208496826542658654))).map Grid.toRows)
private def box13283_6_gram29_run0 : Option (Grid 12) := box13283_6_gram29_run0Rows.map Grid.ofRows
private theorem box13283_6_gram29_run0_eq : (box13283_6_gram28_left.bind (run row13283Orientation.signs 7 0x4082428084208496826542658654)) = box13283_6_gram29_run0 := by decide +kernel

private theorem box13283_6_gram29_run : box13283_6_gram28_left.bind (run row13283Orientation.signs 7 0x4082428084208496826542658654) = box13283_6_gram29_run0 :=
  box13283_6_gram29_run0_eq

def box13283_6_gram29 : Tree 12 := .close 7 0x4082428084208496826542658654
private theorem box13283_6_gram29_checked : box13283_6_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box13283_6_gram29_run (by decide +kernel)

private def box13283_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram28_right.bind (run row13283Orientation.signs 30 0x21544293938251626152425143212130321021b991a66194b15491b26152514221303210b1542154514221303210215451b4b1a7b9a4ba64ba96a964))).map Grid.toRows)
private def box13283_6_gram30_run0 : Option (Grid 12) := box13283_6_gram30_run0Rows.map Grid.ofRows
private theorem box13283_6_gram30_run0_eq : (box13283_6_gram28_right.bind (run row13283Orientation.signs 30 0x21544293938251626152425143212130321021b991a66194b15491b26152514221303210b1542154514221303210215451b4b1a7b9a4ba64ba96a964)) = box13283_6_gram30_run0 := by decide +kernel

private theorem box13283_6_gram30_run : box13283_6_gram28_right.bind (run row13283Orientation.signs 30 0x21544293938251626152425143212130321021b991a66194b15491b26152514221303210b1542154514221303210215451b4b1a7b9a4ba64ba96a964) = box13283_6_gram30_run0 :=
  box13283_6_gram30_run0_eq

def box13283_6_gram30 : Tree 12 := .close 30 0x21544293938251626152425143212130321021b991a66194b15491b26152514221303210b1542154514221303210215451b4b1a7b9a4ba64ba96a964
private theorem box13283_6_gram30_checked : box13283_6_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box13283_6_gram30_run (by decide +kernel)

def box13283_6_gram28 : Tree 12 := .split 6 0xb2545142403143a542854265 4 6 (-89930292986378) box13283_6_gram29 box13283_6_gram30
private theorem box13283_6_gram28_checked : box13283_6_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box13283_6_gram28_run box13283_6_gram28_left_eq box13283_6_gram28_right_eq box13283_6_gram29_checked box13283_6_gram30_checked

def box13283_6_gram22 : Tree 12 := .split 3 0x4031428551a4 4 5 (89930292986377) box13283_6_gram23 box13283_6_gram28
private theorem box13283_6_gram22_checked : box13283_6_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box13283_6_gram22_run box13283_6_gram22_left_eq box13283_6_gram22_right_eq box13283_6_gram23_checked box13283_6_gram28_checked

def box13283_6_gram16 : Tree 12 := .split 1 0xa964 4 5 (66641564686244) box13283_6_gram17 box13283_6_gram22
private theorem box13283_6_gram16_checked : box13283_6_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box13283_6_gram16_run box13283_6_gram16_left_eq box13283_6_gram16_right_eq box13283_6_gram17_checked box13283_6_gram22_checked

private def box13283_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram15_right.bind (run row13283Orientation.signs 32 0x61b4516464a942a9b1a7a1b461b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a964b16464a9b1a7ba64a96464a94265a96464a9ba96429661a4a964))).map Grid.toRows)
private def box13283_6_gram31_run0 : Option (Grid 12) := box13283_6_gram31_run0Rows.map Grid.ofRows
private theorem box13283_6_gram31_run0_eq : (box13283_6_gram15_right.bind (run row13283Orientation.signs 32 0x61b4516464a942a9b1a7a1b461b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a964b16464a9b1a7ba64a96464a94265a96464a9ba96429661a4a964)) = box13283_6_gram31_run0 := by decide +kernel

private def box13283_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram31_run0.bind (run row13283Orientation.signs 22 0x61b4516464a942a9b1a7a1b461b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4))).map Grid.toRows)
private def box13283_6_gram31_run32 : Option (Grid 12) := box13283_6_gram31_run32Rows.map Grid.ofRows
private theorem box13283_6_gram31_run32_eq : (box13283_6_gram31_run0.bind (run row13283Orientation.signs 22 0x61b4516464a942a9b1a7a1b461b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4)) = box13283_6_gram31_run32 := by decide +kernel

private theorem box13283_6_gram31_run : box13283_6_gram15_right.bind (run row13283Orientation.signs 54 0x61b4516464a942a9b1a7a1b461b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a964b16464a9b1a7ba64a96464a94265a96464a9ba96429661a4a964) = box13283_6_gram31_run32 :=
  run_from_eq row13283Orientation.signs 32 22 0x61b4516464a942a9b1a7a1b461b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a964b16464a9b1a7ba64a96464a94265a96464a9ba96429661a4a964 box13283_6_gram31_run0_eq (box13283_6_gram31_run32_eq)

private def box13283_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram31_run32 0 0 4 5 (66641564686244) false).map Grid.toRows)
private def box13283_6_gram31_left : Option (Grid 12) := box13283_6_gram31_leftRows.map Grid.ofRows
private theorem box13283_6_gram31_left_eq : splitChild? row13283Orientation.signs box13283_6_gram31_run32 0 0 4 5 (66641564686244) false = box13283_6_gram31_left := by decide +kernel

private def box13283_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_6_gram31_run32 0 0 4 5 (66641564686244) true).map Grid.toRows)
private def box13283_6_gram31_right : Option (Grid 12) := box13283_6_gram31_rightRows.map Grid.ofRows
private theorem box13283_6_gram31_right_eq : splitChild? row13283Orientation.signs box13283_6_gram31_run32 0 0 4 5 (66641564686244) true = box13283_6_gram31_right := by decide +kernel

private def box13283_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram31_left.bind (run row13283Orientation.signs 9 0x654242512130321042652165516461525142))).map Grid.toRows)
private def box13283_6_gram32_run0 : Option (Grid 12) := box13283_6_gram32_run0Rows.map Grid.ofRows
private theorem box13283_6_gram32_run0_eq : (box13283_6_gram31_left.bind (run row13283Orientation.signs 9 0x654242512130321042652165516461525142)) = box13283_6_gram32_run0 := by decide +kernel

private theorem box13283_6_gram32_run : box13283_6_gram31_left.bind (run row13283Orientation.signs 9 0x654242512130321042652165516461525142) = box13283_6_gram32_run0 :=
  box13283_6_gram32_run0_eq

def box13283_6_gram32 : Tree 12 := .close 9 0x654242512130321042652165516461525142
private theorem box13283_6_gram32_checked : box13283_6_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box13283_6_gram32_run (by decide +kernel)

private def box13283_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram31_right.bind (run row13283Orientation.signs 13 0x514242512130321021a8a8964265816551b4a2648654a8925142))).map Grid.toRows)
private def box13283_6_gram33_run0 : Option (Grid 12) := box13283_6_gram33_run0Rows.map Grid.ofRows
private theorem box13283_6_gram33_run0_eq : (box13283_6_gram31_right.bind (run row13283Orientation.signs 13 0x514242512130321021a8a8964265816551b4a2648654a8925142)) = box13283_6_gram33_run0 := by decide +kernel

private theorem box13283_6_gram33_run : box13283_6_gram31_right.bind (run row13283Orientation.signs 13 0x514242512130321021a8a8964265816551b4a2648654a8925142) = box13283_6_gram33_run0 :=
  box13283_6_gram33_run0_eq

def box13283_6_gram33 : Tree 12 := .close 13 0x514242512130321021a8a8964265816551b4a2648654a8925142
private theorem box13283_6_gram33_checked : box13283_6_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box13283_6_gram33_run (by decide +kernel)

def box13283_6_gram31 : Tree 12 := .split 54 0x61b4516464a942a9b1a7a1b461b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4b1a7a1b4ba64a96464a9b1a7a1b4ba64a96464a9b1a7a1b4ba64a964b16464a9b1a7ba64a96464a94265a96464a9ba96429661a4a964 4 5 (66641564686244) box13283_6_gram32 box13283_6_gram33
private theorem box13283_6_gram31_checked : box13283_6_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box13283_6_gram31_run box13283_6_gram31_left_eq box13283_6_gram31_right_eq box13283_6_gram32_checked box13283_6_gram33_checked

def box13283_6_gram15 : Tree 12 := .split 0 0x0 4 6 (-66641564686245) box13283_6_gram16 box13283_6_gram31
private theorem box13283_6_gram15_checked : box13283_6_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_6_gram15_run box13283_6_gram15_left_eq box13283_6_gram15_right_eq box13283_6_gram16_checked box13283_6_gram31_checked

def box13283_6_gram1 : Tree 12 := .split 0 0x0 4 6 (-113219021286511) box13283_6_gram2 box13283_6_gram15
private theorem box13283_6_gram1_checked : box13283_6_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_6_gram1_run box13283_6_gram1_left_eq box13283_6_gram1_right_eq box13283_6_gram2_checked box13283_6_gram15_checked

private def box13283_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram0_right.bind (run row13283Orientation.signs 32 0xa5212130321021a5a152514242a1a251a24142802130321051a821a881a2a2414031428021304320321021a8a2414031213043203241428084a5403154a8a89643a5428551a4a954a8548654))).map Grid.toRows)
private def box13283_6_gram34_run0 : Option (Grid 12) := box13283_6_gram34_run0Rows.map Grid.ofRows
private theorem box13283_6_gram34_run0_eq : (box13283_6_gram0_right.bind (run row13283Orientation.signs 32 0xa5212130321021a5a152514242a1a251a24142802130321051a821a881a2a2414031428021304320321021a8a2414031213043203241428084a5403154a8a89643a5428551a4a954a8548654)) = box13283_6_gram34_run0 := by decide +kernel

private def box13283_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_6_gram34_run0.bind (run row13283Orientation.signs 6 0xa5212130321021a5a1525142))).map Grid.toRows)
private def box13283_6_gram34_run32 : Option (Grid 12) := box13283_6_gram34_run32Rows.map Grid.ofRows
private theorem box13283_6_gram34_run32_eq : (box13283_6_gram34_run0.bind (run row13283Orientation.signs 6 0xa5212130321021a5a1525142)) = box13283_6_gram34_run32 := by decide +kernel

private theorem box13283_6_gram34_run : box13283_6_gram0_right.bind (run row13283Orientation.signs 38 0xa5212130321021a5a152514242a1a251a24142802130321051a821a881a2a2414031428021304320321021a8a2414031213043203241428084a5403154a8a89643a5428551a4a954a8548654) = box13283_6_gram34_run32 :=
  run_from_eq row13283Orientation.signs 32 6 0xa5212130321021a5a152514242a1a251a24142802130321051a821a881a2a2414031428021304320321021a8a2414031213043203241428084a5403154a8a89643a5428551a4a954a8548654 box13283_6_gram34_run0_eq (box13283_6_gram34_run32_eq)

def box13283_6_gram34 : Tree 12 := .close 38 0xa5212130321021a5a152514242a1a251a24142802130321051a821a881a2a2414031428021304320321021a8a2414031213043203241428084a5403154a8a89643a5428551a4a954a8548654
private theorem box13283_6_gram34_checked : box13283_6_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_6_gram34_run (by decide +kernel)

def box13283_6_gram0 : Tree 12 := .split 18 0x61205062605221303210506260522130321021303210213032102130321043a542859582 4 5 (113219021286510) box13283_6_gram1 box13283_6_gram34
private theorem box13283_6_gram0_checked : box13283_6_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_6_start = true :=
  Tree.checkToFrom_split_eq box13283_6_gram0_run box13283_6_gram0_left_eq box13283_6_gram0_right_eq box13283_6_gram1_checked box13283_6_gram34_checked

def box13283_6 : CoherenceTree 12 := .box box13283_6_gram0

theorem box13283_6_checked : box13283_6.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box13283_6_gram0)
    box13283_6_start_eq box13283_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
