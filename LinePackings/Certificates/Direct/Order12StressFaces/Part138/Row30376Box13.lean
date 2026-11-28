module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30376_13_start : Option (Grid 12) := box30376_13_startRows.map Grid.ofRows
private theorem box30376_13_start_eq : (some (angleStart row30376Pattern row30376Cuts (209329421742506, 209698857649439))) = box30376_13_start := by decide +kernel

private def box30376_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_13_start.bind (run row30376Orientation.signs 10 0x80636082826372638063706363a76397a0836082))).map Grid.toRows)
private def box30376_13_gram0_run0 : Option (Grid 12) := box30376_13_gram0_run0Rows.map Grid.ofRows
private theorem box30376_13_gram0_run0_eq : (box30376_13_start.bind (run row30376Orientation.signs 10 0x80636082826372638063706363a76397a0836082)) = box30376_13_gram0_run0 := by decide +kernel

private theorem box30376_13_gram0_run : box30376_13_start.bind (run row30376Orientation.signs 10 0x80636082826372638063706363a76397a0836082) = box30376_13_gram0_run0 :=
  box30376_13_gram0_run0_eq

private def box30376_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_13_gram0_run0 0 0 5 6 (87917980999821) false).map Grid.toRows)
private def box30376_13_gram0_left : Option (Grid 12) := box30376_13_gram0_leftRows.map Grid.ofRows
private theorem box30376_13_gram0_left_eq : splitChild? row30376Orientation.signs box30376_13_gram0_run0 0 0 5 6 (87917980999821) false = box30376_13_gram0_left := by decide +kernel

private def box30376_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_13_gram0_run0 0 0 5 6 (87917980999821) true).map Grid.toRows)
private def box30376_13_gram0_right : Option (Grid 12) := box30376_13_gram0_rightRows.map Grid.ofRows
private theorem box30376_13_gram0_right_eq : splitChild? row30376Orientation.signs box30376_13_gram0_run0 0 0 5 6 (87917980999821) true = box30376_13_gram0_right := by decide +kernel

private theorem box30376_13_gram1_run : box30376_13_gram0_left.bind (run row30376Orientation.signs 0 0x0) = box30376_13_gram0_left :=
  run_from_zero row30376Orientation.signs 0 box30376_13_gram0_left

private def box30376_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_13_gram0_left 0 0 5 6 (59996089023377) false).map Grid.toRows)
private def box30376_13_gram1_left : Option (Grid 12) := box30376_13_gram1_leftRows.map Grid.ofRows
private theorem box30376_13_gram1_left_eq : splitChild? row30376Orientation.signs box30376_13_gram0_left 0 0 5 6 (59996089023377) false = box30376_13_gram1_left := by decide +kernel

private def box30376_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_13_gram0_left 0 0 5 6 (59996089023377) true).map Grid.toRows)
private def box30376_13_gram1_right : Option (Grid 12) := box30376_13_gram1_rightRows.map Grid.ofRows
private theorem box30376_13_gram1_right_eq : splitChild? row30376Orientation.signs box30376_13_gram0_left 0 0 5 6 (59996089023377) true = box30376_13_gram1_right := by decide +kernel

private def box30376_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_13_gram1_left.bind (run row30376Orientation.signs 1 0xb652))).map Grid.toRows)
private def box30376_13_gram2_run0 : Option (Grid 12) := box30376_13_gram2_run0Rows.map Grid.ofRows
private theorem box30376_13_gram2_run0_eq : (box30376_13_gram1_left.bind (run row30376Orientation.signs 1 0xb652)) = box30376_13_gram2_run0 := by decide +kernel

private theorem box30376_13_gram2_run : box30376_13_gram1_left.bind (run row30376Orientation.signs 1 0xb652) = box30376_13_gram2_run0 :=
  box30376_13_gram2_run0_eq

def box30376_13_gram2 : Tree 12 := .close 1 0xb652
private theorem box30376_13_gram2_checked : box30376_13_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box30376_13_gram2_run (by decide +kernel)

private def box30376_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_13_gram1_right.bind (run row30376Orientation.signs 10 0x712095b770a3a063215050a8a586758653867286))).map Grid.toRows)
private def box30376_13_gram3_run0 : Option (Grid 12) := box30376_13_gram3_run0Rows.map Grid.ofRows
private theorem box30376_13_gram3_run0_eq : (box30376_13_gram1_right.bind (run row30376Orientation.signs 10 0x712095b770a3a063215050a8a586758653867286)) = box30376_13_gram3_run0 := by decide +kernel

private theorem box30376_13_gram3_run : box30376_13_gram1_right.bind (run row30376Orientation.signs 10 0x712095b770a3a063215050a8a586758653867286) = box30376_13_gram3_run0 :=
  box30376_13_gram3_run0_eq

private def box30376_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_13_gram3_run0 0 0 5 6 (73957035011599) false).map Grid.toRows)
private def box30376_13_gram3_left : Option (Grid 12) := box30376_13_gram3_leftRows.map Grid.ofRows
private theorem box30376_13_gram3_left_eq : splitChild? row30376Orientation.signs box30376_13_gram3_run0 0 0 5 6 (73957035011599) false = box30376_13_gram3_left := by decide +kernel

private def box30376_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_13_gram3_run0 0 0 5 6 (73957035011599) true).map Grid.toRows)
private def box30376_13_gram3_right : Option (Grid 12) := box30376_13_gram3_rightRows.map Grid.ofRows
private theorem box30376_13_gram3_right_eq : splitChild? row30376Orientation.signs box30376_13_gram3_run0 0 0 5 6 (73957035011599) true = box30376_13_gram3_right := by decide +kernel

private def box30376_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_13_gram3_left.bind (run row30376Orientation.signs 3 0xb26565b2b265))).map Grid.toRows)
private def box30376_13_gram4_run0 : Option (Grid 12) := box30376_13_gram4_run0Rows.map Grid.ofRows
private theorem box30376_13_gram4_run0_eq : (box30376_13_gram3_left.bind (run row30376Orientation.signs 3 0xb26565b2b265)) = box30376_13_gram4_run0 := by decide +kernel

private theorem box30376_13_gram4_run : box30376_13_gram3_left.bind (run row30376Orientation.signs 3 0xb26565b2b265) = box30376_13_gram4_run0 :=
  box30376_13_gram4_run0_eq

def box30376_13_gram4 : Tree 12 := .close 3 0xb26565b2b265
private theorem box30376_13_gram4_checked : box30376_13_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box30376_13_gram4_run (by decide +kernel)

private def box30376_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_13_gram3_right.bind (run row30376Orientation.signs 32 0x31b931a5917591a4a194a953a120712095b791b7a276b765b365a06397536082b362215075a895b7a5867586538672863286b765b26582655073a56397535062))).map Grid.toRows)
private def box30376_13_gram5_run0 : Option (Grid 12) := box30376_13_gram5_run0Rows.map Grid.ofRows
private theorem box30376_13_gram5_run0_eq : (box30376_13_gram3_right.bind (run row30376Orientation.signs 32 0x31b931a5917591a4a194a953a120712095b791b7a276b765b365a06397536082b362215075a895b7a5867586538672863286b765b26582655073a56397535062)) = box30376_13_gram5_run0 := by decide +kernel

private theorem box30376_13_gram5_run : box30376_13_gram3_right.bind (run row30376Orientation.signs 32 0x31b931a5917591a4a194a953a120712095b791b7a276b765b365a06397536082b362215075a895b7a5867586538672863286b765b26582655073a56397535062) = box30376_13_gram5_run0 :=
  box30376_13_gram5_run0_eq

def box30376_13_gram5 : Tree 12 := .close 32 0x31b931a5917591a4a194a953a120712095b791b7a276b765b365a06397536082b362215075a895b7a5867586538672863286b765b26582655073a56397535062
private theorem box30376_13_gram5_checked : box30376_13_gram5.checkToFrom row30376Orientation.signs (fun _ => false) box30376_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box30376_13_gram5_run (by decide +kernel)

def box30376_13_gram3 : Tree 12 := .split 10 0x712095b770a3a063215050a8a586758653867286 5 6 (73957035011599) box30376_13_gram4 box30376_13_gram5
private theorem box30376_13_gram3_checked : box30376_13_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30376_13_gram3_run box30376_13_gram3_left_eq box30376_13_gram3_right_eq box30376_13_gram4_checked box30376_13_gram5_checked

def box30376_13_gram1 : Tree 12 := .split 0 0x0 5 6 (59996089023377) box30376_13_gram2 box30376_13_gram3
private theorem box30376_13_gram1_checked : box30376_13_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30376_13_gram1_run box30376_13_gram1_left_eq box30376_13_gram1_right_eq box30376_13_gram2_checked box30376_13_gram3_checked

private def box30376_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_13_gram0_right.bind (run row30376Orientation.signs 10 0x6583712053622150728670a36583a06360825062))).map Grid.toRows)
private def box30376_13_gram6_run0 : Option (Grid 12) := box30376_13_gram6_run0Rows.map Grid.ofRows
private theorem box30376_13_gram6_run0_eq : (box30376_13_gram0_right.bind (run row30376Orientation.signs 10 0x6583712053622150728670a36583a06360825062)) = box30376_13_gram6_run0 := by decide +kernel

private theorem box30376_13_gram6_run : box30376_13_gram0_right.bind (run row30376Orientation.signs 10 0x6583712053622150728670a36583a06360825062) = box30376_13_gram6_run0 :=
  box30376_13_gram6_run0_eq

private def box30376_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_13_gram6_run0 0 0 5 6 (112582815322572) false).map Grid.toRows)
private def box30376_13_gram6_left : Option (Grid 12) := box30376_13_gram6_leftRows.map Grid.ofRows
private theorem box30376_13_gram6_left_eq : splitChild? row30376Orientation.signs box30376_13_gram6_run0 0 0 5 6 (112582815322572) false = box30376_13_gram6_left := by decide +kernel

private def box30376_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_13_gram6_run0 0 0 5 6 (112582815322572) true).map Grid.toRows)
private def box30376_13_gram6_right : Option (Grid 12) := box30376_13_gram6_rightRows.map Grid.ofRows
private theorem box30376_13_gram6_right_eq : splitChild? row30376Orientation.signs box30376_13_gram6_run0 0 0 5 6 (112582815322572) true = box30376_13_gram6_right := by decide +kernel

private def box30376_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_13_gram6_left.bind (run row30376Orientation.signs 3 0x758675835386))).map Grid.toRows)
private def box30376_13_gram7_run0 : Option (Grid 12) := box30376_13_gram7_run0Rows.map Grid.ofRows
private theorem box30376_13_gram7_run0_eq : (box30376_13_gram6_left.bind (run row30376Orientation.signs 3 0x758675835386)) = box30376_13_gram7_run0 := by decide +kernel

private theorem box30376_13_gram7_run : box30376_13_gram6_left.bind (run row30376Orientation.signs 3 0x758675835386) = box30376_13_gram7_run0 :=
  box30376_13_gram7_run0_eq

private def box30376_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_13_gram7_run0 0 0 5 6 (100250398161196) false).map Grid.toRows)
private def box30376_13_gram7_left : Option (Grid 12) := box30376_13_gram7_leftRows.map Grid.ofRows
private theorem box30376_13_gram7_left_eq : splitChild? row30376Orientation.signs box30376_13_gram7_run0 0 0 5 6 (100250398161196) false = box30376_13_gram7_left := by decide +kernel

private def box30376_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_13_gram7_run0 0 0 5 6 (100250398161196) true).map Grid.toRows)
private def box30376_13_gram7_right : Option (Grid 12) := box30376_13_gram7_rightRows.map Grid.ofRows
private theorem box30376_13_gram7_right_eq : splitChild? row30376Orientation.signs box30376_13_gram7_run0 0 0 5 6 (100250398161196) true = box30376_13_gram7_right := by decide +kernel

private def box30376_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_13_gram7_left.bind (run row30376Orientation.signs 23 0x6531613031b991b791a4a194a163a95397536082b36295b791b7a5867586538632866175b765b265826531656152))).map Grid.toRows)
private def box30376_13_gram8_run0 : Option (Grid 12) := box30376_13_gram8_run0Rows.map Grid.ofRows
private theorem box30376_13_gram8_run0_eq : (box30376_13_gram7_left.bind (run row30376Orientation.signs 23 0x6531613031b991b791a4a194a163a95397536082b36295b791b7a5867586538632866175b765b265826531656152)) = box30376_13_gram8_run0 := by decide +kernel

private theorem box30376_13_gram8_run : box30376_13_gram7_left.bind (run row30376Orientation.signs 23 0x6531613031b991b791a4a194a163a95397536082b36295b791b7a5867586538632866175b765b265826531656152) = box30376_13_gram8_run0 :=
  box30376_13_gram8_run0_eq

def box30376_13_gram8 : Tree 12 := .close 23 0x6531613031b991b791a4a194a163a95397536082b36295b791b7a5867586538632866175b765b265826531656152
private theorem box30376_13_gram8_checked : box30376_13_gram8.checkToFrom row30376Orientation.signs (fun _ => false) box30376_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box30376_13_gram8_run (by decide +kernel)

private def box30376_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_13_gram7_right.bind (run row30376Orientation.signs 17 0x31b9316591a4a163a9536153b36295b7758653863286b765b26582653165a5636152))).map Grid.toRows)
private def box30376_13_gram9_run0 : Option (Grid 12) := box30376_13_gram9_run0Rows.map Grid.ofRows
private theorem box30376_13_gram9_run0_eq : (box30376_13_gram7_right.bind (run row30376Orientation.signs 17 0x31b9316591a4a163a9536153b36295b7758653863286b765b26582653165a5636152)) = box30376_13_gram9_run0 := by decide +kernel

private theorem box30376_13_gram9_run : box30376_13_gram7_right.bind (run row30376Orientation.signs 17 0x31b9316591a4a163a9536153b36295b7758653863286b765b26582653165a5636152) = box30376_13_gram9_run0 :=
  box30376_13_gram9_run0_eq

def box30376_13_gram9 : Tree 12 := .close 17 0x31b9316591a4a163a9536153b36295b7758653863286b765b26582653165a5636152
private theorem box30376_13_gram9_checked : box30376_13_gram9.checkToFrom row30376Orientation.signs (fun _ => false) box30376_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box30376_13_gram9_run (by decide +kernel)

def box30376_13_gram7 : Tree 12 := .split 3 0x758675835386 5 6 (100250398161196) box30376_13_gram8 box30376_13_gram9
private theorem box30376_13_gram7_checked : box30376_13_gram7.checkToFrom row30376Orientation.signs (fun _ => false) box30376_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box30376_13_gram7_run box30376_13_gram7_left_eq box30376_13_gram7_right_eq box30376_13_gram8_checked box30376_13_gram9_checked

private def box30376_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_13_gram6_right.bind (run row30376Orientation.signs 19 0x31b93185b365b16591a46583a163a9536153536195b7a5865386318661858165816375626152))).map Grid.toRows)
private def box30376_13_gram10_run0 : Option (Grid 12) := box30376_13_gram10_run0Rows.map Grid.ofRows
private theorem box30376_13_gram10_run0_eq : (box30376_13_gram6_right.bind (run row30376Orientation.signs 19 0x31b93185b365b16591a46583a163a9536153536195b7a5865386318661858165816375626152)) = box30376_13_gram10_run0 := by decide +kernel

private theorem box30376_13_gram10_run : box30376_13_gram6_right.bind (run row30376Orientation.signs 19 0x31b93185b365b16591a46583a163a9536153536195b7a5865386318661858165816375626152) = box30376_13_gram10_run0 :=
  box30376_13_gram10_run0_eq

def box30376_13_gram10 : Tree 12 := .close 19 0x31b93185b365b16591a46583a163a9536153536195b7a5865386318661858165816375626152
private theorem box30376_13_gram10_checked : box30376_13_gram10.checkToFrom row30376Orientation.signs (fun _ => false) box30376_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box30376_13_gram10_run (by decide +kernel)

def box30376_13_gram6 : Tree 12 := .split 10 0x6583712053622150728670a36583a06360825062 5 6 (112582815322572) box30376_13_gram7 box30376_13_gram10
private theorem box30376_13_gram6_checked : box30376_13_gram6.checkToFrom row30376Orientation.signs (fun _ => false) box30376_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_13_gram6_run box30376_13_gram6_left_eq box30376_13_gram6_right_eq box30376_13_gram7_checked box30376_13_gram10_checked

def box30376_13_gram0 : Tree 12 := .split 10 0x80636082826372638063706363a76397a0836082 5 6 (87917980999821) box30376_13_gram1 box30376_13_gram6
private theorem box30376_13_gram0_checked : box30376_13_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_13_start = true :=
  Tree.checkToFrom_split_eq box30376_13_gram0_run box30376_13_gram0_left_eq box30376_13_gram0_right_eq box30376_13_gram1_checked box30376_13_gram6_checked

def box30376_13 : CoherenceTree 12 := .box box30376_13_gram0

theorem box30376_13_checked : box30376_13.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30376_13_gram0)
    box30376_13_start_eq box30376_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
