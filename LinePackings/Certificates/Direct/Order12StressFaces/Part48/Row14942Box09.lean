module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14942 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14942_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14942Pattern row14942Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box14942_9_start : Option (Grid 12) := box14942_9_startRows.map Grid.ofRows
private theorem box14942_9_start_eq : (some (angleStart row14942Pattern row14942Cuts (207112806300908, 207482242207841))) = box14942_9_start := by decide +kernel

private def box14942_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_start.bind (run row14942Orientation.signs 9 0x321021303210b9874253b871b07172302130))).map Grid.toRows)
private def box14942_9_gram0_run0 : Option (Grid 12) := box14942_9_gram0_run0Rows.map Grid.ofRows
private theorem box14942_9_gram0_run0_eq : (box14942_9_start.bind (run row14942Orientation.signs 9 0x321021303210b9874253b871b07172302130)) = box14942_9_gram0_run0 := by decide +kernel

private theorem box14942_9_gram0_run : box14942_9_start.bind (run row14942Orientation.signs 9 0x321021303210b9874253b871b07172302130) = box14942_9_gram0_run0 :=
  box14942_9_gram0_run0_eq

private def box14942_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_9_gram0_run0 0 0 3 4 (87214302062448) false).map Grid.toRows)
private def box14942_9_gram0_left : Option (Grid 12) := box14942_9_gram0_leftRows.map Grid.ofRows
private theorem box14942_9_gram0_left_eq : splitChild? row14942Orientation.signs box14942_9_gram0_run0 0 0 3 4 (87214302062448) false = box14942_9_gram0_left := by decide +kernel

private def box14942_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_9_gram0_run0 0 0 3 4 (87214302062448) true).map Grid.toRows)
private def box14942_9_gram0_right : Option (Grid 12) := box14942_9_gram0_rightRows.map Grid.ofRows
private theorem box14942_9_gram0_right_eq : splitChild? row14942Orientation.signs box14942_9_gram0_run0 0 0 3 4 (87214302062448) true = box14942_9_gram0_right := by decide +kernel

private theorem box14942_9_gram1_run : box14942_9_gram0_left.bind (run row14942Orientation.signs 0 0x0) = box14942_9_gram0_left :=
  run_from_zero row14942Orientation.signs 0 box14942_9_gram0_left

private def box14942_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_9_gram0_left 0 0 3 4 (55265854462181) false).map Grid.toRows)
private def box14942_9_gram1_left : Option (Grid 12) := box14942_9_gram1_leftRows.map Grid.ofRows
private theorem box14942_9_gram1_left_eq : splitChild? row14942Orientation.signs box14942_9_gram0_left 0 0 3 4 (55265854462181) false = box14942_9_gram1_left := by decide +kernel

private def box14942_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_9_gram0_left 0 0 3 4 (55265854462181) true).map Grid.toRows)
private def box14942_9_gram1_right : Option (Grid 12) := box14942_9_gram1_rightRows.map Grid.ofRows
private theorem box14942_9_gram1_right_eq : splitChild? row14942Orientation.signs box14942_9_gram0_left 0 0 3 4 (55265854462181) true = box14942_9_gram1_right := by decide +kernel

private def box14942_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_gram1_left.bind (run row14942Orientation.signs 1 0xa143))).map Grid.toRows)
private def box14942_9_gram2_run0 : Option (Grid 12) := box14942_9_gram2_run0Rows.map Grid.ofRows
private theorem box14942_9_gram2_run0_eq : (box14942_9_gram1_left.bind (run row14942Orientation.signs 1 0xa143)) = box14942_9_gram2_run0 := by decide +kernel

private theorem box14942_9_gram2_run : box14942_9_gram1_left.bind (run row14942Orientation.signs 1 0xa143) = box14942_9_gram2_run0 :=
  box14942_9_gram2_run0_eq

private def box14942_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_9_gram2_run0 0 0 1 7 (49134406954624) false).map Grid.toRows)
private def box14942_9_gram2_left : Option (Grid 12) := box14942_9_gram2_leftRows.map Grid.ofRows
private theorem box14942_9_gram2_left_eq : splitChild? row14942Orientation.signs box14942_9_gram2_run0 0 0 1 7 (49134406954624) false = box14942_9_gram2_left := by decide +kernel

private def box14942_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_9_gram2_run0 0 0 1 7 (49134406954624) true).map Grid.toRows)
private def box14942_9_gram2_right : Option (Grid 12) := box14942_9_gram2_rightRows.map Grid.ofRows
private theorem box14942_9_gram2_right_eq : splitChild? row14942Orientation.signs box14942_9_gram2_run0 0 0 1 7 (49134406954624) true = box14942_9_gram2_right := by decide +kernel

private def box14942_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_gram2_left.bind (run row14942Orientation.signs 10 0xb38794b1b081b971b87181939173907380737031))).map Grid.toRows)
private def box14942_9_gram3_run0 : Option (Grid 12) := box14942_9_gram3_run0Rows.map Grid.ofRows
private theorem box14942_9_gram3_run0_eq : (box14942_9_gram2_left.bind (run row14942Orientation.signs 10 0xb38794b1b081b971b87181939173907380737031)) = box14942_9_gram3_run0 := by decide +kernel

private theorem box14942_9_gram3_run : box14942_9_gram2_left.bind (run row14942Orientation.signs 10 0xb38794b1b081b971b87181939173907380737031) = box14942_9_gram3_run0 :=
  box14942_9_gram3_run0_eq

private def box14942_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_9_gram3_run0 0 0 3 4 (39291630662047) false).map Grid.toRows)
private def box14942_9_gram3_left : Option (Grid 12) := box14942_9_gram3_leftRows.map Grid.ofRows
private theorem box14942_9_gram3_left_eq : splitChild? row14942Orientation.signs box14942_9_gram3_run0 0 0 3 4 (39291630662047) false = box14942_9_gram3_left := by decide +kernel

private def box14942_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_9_gram3_run0 0 0 3 4 (39291630662047) true).map Grid.toRows)
private def box14942_9_gram3_right : Option (Grid 12) := box14942_9_gram3_rightRows.map Grid.ofRows
private theorem box14942_9_gram3_right_eq : splitChild? row14942Orientation.signs box14942_9_gram3_run0 0 0 3 4 (39291630662047) true = box14942_9_gram3_right := by decide +kernel

private def box14942_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_gram3_left.bind (run row14942Orientation.signs 32 0xb387b8a5ba85b3a4b58484b38493b543a54394a0a890a398a097a7b4b3a47493a081a89094baa0b8a398b9a4ba81a89094baa0b8a197b9a4ba81a781a08194a0a890a0b8a197a781a081a890a0b8a081a890a0b8a193a890a0b8a7b4a3b4ba81a081a890a893a193a043a0417430a3b4ba53b543a143a341943174314031))).map Grid.toRows)
private def box14942_9_gram4_run0 : Option (Grid 12) := box14942_9_gram4_run0Rows.map Grid.ofRows
private theorem box14942_9_gram4_run0_eq : (box14942_9_gram3_left.bind (run row14942Orientation.signs 32 0xb387b8a5ba85b3a4b58484b38493b543a54394a0a890a398a097a7b4b3a47493a081a89094baa0b8a398b9a4ba81a89094baa0b8a197b9a4ba81a781a08194a0a890a0b8a197a781a081a890a0b8a081a890a0b8a193a890a0b8a7b4a3b4ba81a081a890a893a193a043a0417430a3b4ba53b543a143a341943174314031)) = box14942_9_gram4_run0 := by decide +kernel

private def box14942_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_gram4_run0.bind (run row14942Orientation.signs 31 0xb387b8a5ba85b3a4b58484b38493b543a54394a0a890a398a097a7b4b3a47493a081a89094baa0b8a398b9a4ba81a89094baa0b8a197b9a4ba81a781a081))).map Grid.toRows)
private def box14942_9_gram4_run32 : Option (Grid 12) := box14942_9_gram4_run32Rows.map Grid.ofRows
private theorem box14942_9_gram4_run32_eq : (box14942_9_gram4_run0.bind (run row14942Orientation.signs 31 0xb387b8a5ba85b3a4b58484b38493b543a54394a0a890a398a097a7b4b3a47493a081a89094baa0b8a398b9a4ba81a89094baa0b8a197b9a4ba81a781a081)) = box14942_9_gram4_run32 := by decide +kernel

private theorem box14942_9_gram4_run : box14942_9_gram3_left.bind (run row14942Orientation.signs 63 0xb387b8a5ba85b3a4b58484b38493b543a54394a0a890a398a097a7b4b3a47493a081a89094baa0b8a398b9a4ba81a89094baa0b8a197b9a4ba81a781a08194a0a890a0b8a197a781a081a890a0b8a081a890a0b8a193a890a0b8a7b4a3b4ba81a081a890a893a193a043a0417430a3b4ba53b543a143a341943174314031) = box14942_9_gram4_run32 :=
  run_from_eq row14942Orientation.signs 32 31 0xb387b8a5ba85b3a4b58484b38493b543a54394a0a890a398a097a7b4b3a47493a081a89094baa0b8a398b9a4ba81a89094baa0b8a197b9a4ba81a781a08194a0a890a0b8a197a781a081a890a0b8a081a890a0b8a193a890a0b8a7b4a3b4ba81a081a890a893a193a043a0417430a3b4ba53b543a143a341943174314031 box14942_9_gram4_run0_eq (box14942_9_gram4_run32_eq)

def box14942_9_gram4 : Tree 12 := .close 63 0xb387b8a5ba85b3a4b58484b38493b543a54394a0a890a398a097a7b4b3a47493a081a89094baa0b8a398b9a4ba81a89094baa0b8a197b9a4ba81a781a08194a0a890a0b8a197a781a081a890a0b8a081a890a0b8a193a890a0b8a7b4a3b4ba81a081a890a893a193a043a0417430a3b4ba53b543a143a341943174314031
private theorem box14942_9_gram4_checked : box14942_9_gram4.checkToFrom row14942Orientation.signs (fun _ => false) box14942_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box14942_9_gram4_run (by decide +kernel)

private def box14942_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_gram3_right.bind (run row14942Orientation.signs 32 0xb2a6ba95b9a49483b543a243ba425342b971b271b341a24132418431723142313240214021304320321095b894b7b897b197b9a4a394ba5494834253b5439543943140313240214074304320421042534031))).map Grid.toRows)
private def box14942_9_gram5_run0 : Option (Grid 12) := box14942_9_gram5_run0Rows.map Grid.ofRows
private theorem box14942_9_gram5_run0_eq : (box14942_9_gram3_right.bind (run row14942Orientation.signs 32 0xb2a6ba95b9a49483b543a243ba425342b971b271b341a24132418431723142313240214021304320321095b894b7b897b197b9a4a394ba5494834253b5439543943140313240214074304320421042534031)) = box14942_9_gram5_run0 := by decide +kernel

private def box14942_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_gram5_run0.bind (run row14942Orientation.signs 9 0xb2a6ba95b9a49483b543a243ba425342b971))).map Grid.toRows)
private def box14942_9_gram5_run32 : Option (Grid 12) := box14942_9_gram5_run32Rows.map Grid.ofRows
private theorem box14942_9_gram5_run32_eq : (box14942_9_gram5_run0.bind (run row14942Orientation.signs 9 0xb2a6ba95b9a49483b543a243ba425342b971)) = box14942_9_gram5_run32 := by decide +kernel

private theorem box14942_9_gram5_run : box14942_9_gram3_right.bind (run row14942Orientation.signs 41 0xb2a6ba95b9a49483b543a243ba425342b971b271b341a24132418431723142313240214021304320321095b894b7b897b197b9a4a394ba5494834253b5439543943140313240214074304320421042534031) = box14942_9_gram5_run32 :=
  run_from_eq row14942Orientation.signs 32 9 0xb2a6ba95b9a49483b543a243ba425342b971b271b341a24132418431723142313240214021304320321095b894b7b897b197b9a4a394ba5494834253b5439543943140313240214074304320421042534031 box14942_9_gram5_run0_eq (box14942_9_gram5_run32_eq)

def box14942_9_gram5 : Tree 12 := .close 41 0xb2a6ba95b9a49483b543a243ba425342b971b271b341a24132418431723142313240214021304320321095b894b7b897b197b9a4a394ba5494834253b5439543943140313240214074304320421042534031
private theorem box14942_9_gram5_checked : box14942_9_gram5.checkToFrom row14942Orientation.signs (fun _ => false) box14942_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box14942_9_gram5_run (by decide +kernel)

def box14942_9_gram3 : Tree 12 := .split 10 0xb38794b1b081b971b87181939173907380737031 3 4 (39291630662047) box14942_9_gram4 box14942_9_gram5
private theorem box14942_9_gram3_checked : box14942_9_gram3.checkToFrom row14942Orientation.signs (fun _ => false) box14942_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box14942_9_gram3_run box14942_9_gram3_left_eq box14942_9_gram3_right_eq box14942_9_gram4_checked box14942_9_gram5_checked

private def box14942_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_gram2_right.bind (run row14942Orientation.signs 11 0xba42b230b381b081b971b87181939173907380737031))).map Grid.toRows)
private def box14942_9_gram6_run0 : Option (Grid 12) := box14942_9_gram6_run0Rows.map Grid.ofRows
private theorem box14942_9_gram6_run0_eq : (box14942_9_gram2_right.bind (run row14942Orientation.signs 11 0xba42b230b381b081b971b87181939173907380737031)) = box14942_9_gram6_run0 := by decide +kernel

private theorem box14942_9_gram6_run : box14942_9_gram2_right.bind (run row14942Orientation.signs 11 0xba42b230b381b081b971b87181939173907380737031) = box14942_9_gram6_run0 :=
  box14942_9_gram6_run0_eq

private def box14942_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_9_gram6_run0 0 0 3 4 (39291630662047) false).map Grid.toRows)
private def box14942_9_gram6_left : Option (Grid 12) := box14942_9_gram6_leftRows.map Grid.ofRows
private theorem box14942_9_gram6_left_eq : splitChild? row14942Orientation.signs box14942_9_gram6_run0 0 0 3 4 (39291630662047) false = box14942_9_gram6_left := by decide +kernel

private def box14942_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_9_gram6_run0 0 0 3 4 (39291630662047) true).map Grid.toRows)
private def box14942_9_gram6_right : Option (Grid 12) := box14942_9_gram6_rightRows.map Grid.ofRows
private theorem box14942_9_gram6_right_eq : splitChild? row14942Orientation.signs box14942_9_gram6_run0 0 0 3 4 (39291630662047) true = box14942_9_gram6_right := by decide +kernel

private def box14942_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_gram6_left.bind (run row14942Orientation.signs 25 0x83a9a397a387a7b47493ba81a78194a0a890a097a7b4a791ba81a081a041a197a7b47493a143ba81a8419431843174314031))).map Grid.toRows)
private def box14942_9_gram7_run0 : Option (Grid 12) := box14942_9_gram7_run0Rows.map Grid.ofRows
private theorem box14942_9_gram7_run0_eq : (box14942_9_gram6_left.bind (run row14942Orientation.signs 25 0x83a9a397a387a7b47493ba81a78194a0a890a097a7b4a791ba81a081a041a197a7b47493a143ba81a8419431843174314031)) = box14942_9_gram7_run0 := by decide +kernel

private theorem box14942_9_gram7_run : box14942_9_gram6_left.bind (run row14942Orientation.signs 25 0x83a9a397a387a7b47493ba81a78194a0a890a097a7b4a791ba81a081a041a197a7b47493a143ba81a8419431843174314031) = box14942_9_gram7_run0 :=
  box14942_9_gram7_run0_eq

def box14942_9_gram7 : Tree 12 := .close 25 0x83a9a397a387a7b47493ba81a78194a0a890a097a7b4a791ba81a081a041a197a7b47493a143ba81a8419431843174314031
private theorem box14942_9_gram7_checked : box14942_9_gram7.checkToFrom row14942Orientation.signs (fun _ => false) box14942_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box14942_9_gram7_run (by decide +kernel)

private def box14942_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_gram6_right.bind (run row14942Orientation.signs 4 0x91b7b197b9a49431))).map Grid.toRows)
private def box14942_9_gram8_run0 : Option (Grid 12) := box14942_9_gram8_run0Rows.map Grid.ofRows
private theorem box14942_9_gram8_run0_eq : (box14942_9_gram6_right.bind (run row14942Orientation.signs 4 0x91b7b197b9a49431)) = box14942_9_gram8_run0 := by decide +kernel

private theorem box14942_9_gram8_run : box14942_9_gram6_right.bind (run row14942Orientation.signs 4 0x91b7b197b9a49431) = box14942_9_gram8_run0 :=
  box14942_9_gram8_run0_eq

def box14942_9_gram8 : Tree 12 := .close 4 0x91b7b197b9a49431
private theorem box14942_9_gram8_checked : box14942_9_gram8.checkToFrom row14942Orientation.signs (fun _ => false) box14942_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box14942_9_gram8_run (by decide +kernel)

def box14942_9_gram6 : Tree 12 := .split 11 0xba42b230b381b081b971b87181939173907380737031 3 4 (39291630662047) box14942_9_gram7 box14942_9_gram8
private theorem box14942_9_gram6_checked : box14942_9_gram6.checkToFrom row14942Orientation.signs (fun _ => false) box14942_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box14942_9_gram6_run box14942_9_gram6_left_eq box14942_9_gram6_right_eq box14942_9_gram7_checked box14942_9_gram8_checked

def box14942_9_gram2 : Tree 12 := .split 1 0xa143 1 7 (49134406954624) box14942_9_gram3 box14942_9_gram6
private theorem box14942_9_gram2_checked : box14942_9_gram2.checkToFrom row14942Orientation.signs (fun _ => false) box14942_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box14942_9_gram2_run box14942_9_gram2_left_eq box14942_9_gram2_right_eq box14942_9_gram3_checked box14942_9_gram6_checked

private def box14942_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_gram1_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_9_gram9_run0 : Option (Grid 12) := box14942_9_gram9_run0Rows.map Grid.ofRows
private theorem box14942_9_gram9_run0_eq : (box14942_9_gram1_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_9_gram9_run0 := by decide +kernel

private theorem box14942_9_gram9_run : box14942_9_gram1_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_9_gram9_run0 :=
  box14942_9_gram9_run0_eq

def box14942_9_gram9 : Tree 12 := .close 2 0x43204031
private theorem box14942_9_gram9_checked : box14942_9_gram9.checkToFrom row14942Orientation.signs (fun _ => false) box14942_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box14942_9_gram9_run (by decide +kernel)

def box14942_9_gram1 : Tree 12 := .split 0 0x0 3 4 (55265854462181) box14942_9_gram2 box14942_9_gram9
private theorem box14942_9_gram1_checked : box14942_9_gram1.checkToFrom row14942Orientation.signs (fun _ => false) box14942_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box14942_9_gram1_run box14942_9_gram1_left_eq box14942_9_gram1_right_eq box14942_9_gram2_checked box14942_9_gram9_checked

private def box14942_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_9_gram0_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_9_gram10_run0 : Option (Grid 12) := box14942_9_gram10_run0Rows.map Grid.ofRows
private theorem box14942_9_gram10_run0_eq : (box14942_9_gram0_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_9_gram10_run0 := by decide +kernel

private theorem box14942_9_gram10_run : box14942_9_gram0_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_9_gram10_run0 :=
  box14942_9_gram10_run0_eq

def box14942_9_gram10 : Tree 12 := .close 2 0x43204031
private theorem box14942_9_gram10_checked : box14942_9_gram10.checkToFrom row14942Orientation.signs (fun _ => false) box14942_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box14942_9_gram10_run (by decide +kernel)

def box14942_9_gram0 : Tree 12 := .split 9 0x321021303210b9874253b871b07172302130 3 4 (87214302062448) box14942_9_gram1 box14942_9_gram10
private theorem box14942_9_gram0_checked : box14942_9_gram0.checkToFrom row14942Orientation.signs (fun _ => false) box14942_9_start = true :=
  Tree.checkToFrom_split_eq box14942_9_gram0_run box14942_9_gram0_left_eq box14942_9_gram0_right_eq box14942_9_gram1_checked box14942_9_gram10_checked

def box14942_9 : CoherenceTree 12 := .box box14942_9_gram0

theorem box14942_9_checked : box14942_9.withAngles row14942Pattern row14942Orientation.signs row14942Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14942Pattern) (s := row14942Orientation.signs) (cuts := row14942Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box14942_9_gram0)
    box14942_9_start_eq box14942_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
