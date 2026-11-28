module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14457 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14457_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14457Pattern row14457Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box14457_9_start : Option (Grid 12) := box14457_9_startRows.map Grid.ofRows
private theorem box14457_9_start_eq : (some (angleStart row14457Pattern row14457Cuts (207112806300908, 207482242207841))) = box14457_9_start := by decide +kernel

private def box14457_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_start.bind (run row14457Orientation.signs 15 0x4081804384904310b0974081b0418490b697b197b093a073438140817230))).map Grid.toRows)
private def box14457_9_gram0_run0 : Option (Grid 12) := box14457_9_gram0_run0Rows.map Grid.ofRows
private theorem box14457_9_gram0_run0_eq : (box14457_9_start.bind (run row14457Orientation.signs 15 0x4081804384904310b0974081b0418490b697b197b093a073438140817230)) = box14457_9_gram0_run0 := by decide +kernel

private theorem box14457_9_gram0_run : box14457_9_start.bind (run row14457Orientation.signs 15 0x4081804384904310b0974081b0418490b697b197b093a073438140817230) = box14457_9_gram0_run0 :=
  box14457_9_gram0_run0_eq

private def box14457_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram0_run0 0 0 4 7 (-111061771821412) false).map Grid.toRows)
private def box14457_9_gram0_left : Option (Grid 12) := box14457_9_gram0_leftRows.map Grid.ofRows
private theorem box14457_9_gram0_left_eq : splitChild? row14457Orientation.signs box14457_9_gram0_run0 0 0 4 7 (-111061771821412) false = box14457_9_gram0_left := by decide +kernel

private def box14457_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram0_run0 0 0 4 7 (-111061771821412) true).map Grid.toRows)
private def box14457_9_gram0_right : Option (Grid 12) := box14457_9_gram0_rightRows.map Grid.ofRows
private theorem box14457_9_gram0_right_eq : splitChild? row14457Orientation.signs box14457_9_gram0_run0 0 0 4 7 (-111061771821412) true = box14457_9_gram0_right := by decide +kernel

private def box14457_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram0_left.bind (run row14457Orientation.signs 7 0xa8b7649776a4ba746493b8407430))).map Grid.toRows)
private def box14457_9_gram1_run0 : Option (Grid 12) := box14457_9_gram1_run0Rows.map Grid.ofRows
private theorem box14457_9_gram1_run0_eq : (box14457_9_gram0_left.bind (run row14457Orientation.signs 7 0xa8b7649776a4ba746493b8407430)) = box14457_9_gram1_run0 := by decide +kernel

private theorem box14457_9_gram1_run : box14457_9_gram0_left.bind (run row14457Orientation.signs 7 0xa8b7649776a4ba746493b8407430) = box14457_9_gram1_run0 :=
  box14457_9_gram1_run0_eq

private def box14457_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram1_run0 0 0 3 4 (82511900084570) false).map Grid.toRows)
private def box14457_9_gram1_left : Option (Grid 12) := box14457_9_gram1_leftRows.map Grid.ofRows
private theorem box14457_9_gram1_left_eq : splitChild? row14457Orientation.signs box14457_9_gram1_run0 0 0 3 4 (82511900084570) false = box14457_9_gram1_left := by decide +kernel

private def box14457_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram1_run0 0 0 3 4 (82511900084570) true).map Grid.toRows)
private def box14457_9_gram1_right : Option (Grid 12) := box14457_9_gram1_rightRows.map Grid.ofRows
private theorem box14457_9_gram1_right_eq : splitChild? row14457Orientation.signs box14457_9_gram1_run0 0 0 3 4 (82511900084570) true = box14457_9_gram1_right := by decide +kernel

private def box14457_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram1_left.bind (run row14457Orientation.signs 32 0xa184a8714210a184a871849061802130b097a1847483603243814081a871849032606098a184649381938643914390438043603243814081819391434381a8718490326060986194649381938643914390438043))).map Grid.toRows)
private def box14457_9_gram2_run0 : Option (Grid 12) := box14457_9_gram2_run0Rows.map Grid.ofRows
private theorem box14457_9_gram2_run0_eq : (box14457_9_gram1_left.bind (run row14457Orientation.signs 32 0xa184a8714210a184a871849061802130b097a1847483603243814081a871849032606098a184649381938643914390438043603243814081819391434381a8718490326060986194649381938643914390438043)) = box14457_9_gram2_run0 := by decide +kernel

private def box14457_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram2_run0.bind (run row14457Orientation.signs 10 0xa184a8714210a184a871849061802130b097a184))).map Grid.toRows)
private def box14457_9_gram2_run32 : Option (Grid 12) := box14457_9_gram2_run32Rows.map Grid.ofRows
private theorem box14457_9_gram2_run32_eq : (box14457_9_gram2_run0.bind (run row14457Orientation.signs 10 0xa184a8714210a184a871849061802130b097a184)) = box14457_9_gram2_run32 := by decide +kernel

private theorem box14457_9_gram2_run : box14457_9_gram1_left.bind (run row14457Orientation.signs 42 0xa184a8714210a184a871849061802130b097a1847483603243814081a871849032606098a184649381938643914390438043603243814081819391434381a8718490326060986194649381938643914390438043) = box14457_9_gram2_run32 :=
  run_from_eq row14457Orientation.signs 32 10 0xa184a8714210a184a871849061802130b097a1847483603243814081a871849032606098a184649381938643914390438043603243814081819391434381a8718490326060986194649381938643914390438043 box14457_9_gram2_run0_eq (box14457_9_gram2_run32_eq)

private def box14457_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram2_run32 0 0 4 7 (-135517401943421) false).map Grid.toRows)
private def box14457_9_gram2_left : Option (Grid 12) := box14457_9_gram2_leftRows.map Grid.ofRows
private theorem box14457_9_gram2_left_eq : splitChild? row14457Orientation.signs box14457_9_gram2_run32 0 0 4 7 (-135517401943421) false = box14457_9_gram2_left := by decide +kernel

private def box14457_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram2_run32 0 0 4 7 (-135517401943421) true).map Grid.toRows)
private def box14457_9_gram2_right : Option (Grid 12) := box14457_9_gram2_rightRows.map Grid.ofRows
private theorem box14457_9_gram2_right_eq : splitChild? row14457Orientation.signs box14457_9_gram2_run32 0 0 4 7 (-135517401943421) true = box14457_9_gram2_right := by decide +kernel

private def box14457_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram2_left.bind (run row14457Orientation.signs 32 0xb6323241b6a042902130321021b9b0a792b642a6b285a0b470b4b3a4b1a4a184a084b0626032a8b08290a260b940b8403240b1402130b6204210a2b9a3b7b09792b692a642a6a896b285a0b470b4b3a4b0626032a97182403240a23021304210a3b742a6b285a3b4b3a4a184a084a87182403240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a871b8403240a230a3b7b3a742a6a896a3b4b6a46094a184a0848643a971a871b041a230a9b7b3a7b1a76497a896a3b4b3a4a184a084ba74a974a971a871))).map Grid.toRows)
private def box14457_9_gram3_run0 : Option (Grid 12) := box14457_9_gram3_run0Rows.map Grid.ofRows
private theorem box14457_9_gram3_run0_eq : (box14457_9_gram2_left.bind (run row14457Orientation.signs 32 0xb6323241b6a042902130321021b9b0a792b642a6b285a0b470b4b3a4b1a4a184a084b0626032a8b08290a260b940b8403240b1402130b6204210a2b9a3b7b09792b692a642a6a896b285a0b470b4b3a4b0626032a97182403240a23021304210a3b742a6b285a3b4b3a4a184a084a87182403240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a871b8403240a230a3b7b3a742a6a896a3b4b6a46094a184a0848643a971a871b041a230a9b7b3a7b1a76497a896a3b4b3a4a184a084ba74a974a971a871)) = box14457_9_gram3_run0 := by decide +kernel

private def box14457_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram3_run0.bind (run row14457Orientation.signs 32 0xb6323241b6a042902130321021b9b0a792b642a6b285a0b470b4b3a4b1a4a184a084b0626032a8b08290a260b940b8403240b1402130b6204210a2b9a3b7b09792b692a642a6a896b285a0b470b4b3a4b0626032a97182403240a23021304210a3b742a6b285a3b4b3a4a184a084a87182403240a2302130a3b7b3a742a6a896a3b4b3a4a184a084))).map Grid.toRows)
private def box14457_9_gram3_run32 : Option (Grid 12) := box14457_9_gram3_run32Rows.map Grid.ofRows
private theorem box14457_9_gram3_run32_eq : (box14457_9_gram3_run0.bind (run row14457Orientation.signs 32 0xb6323241b6a042902130321021b9b0a792b642a6b285a0b470b4b3a4b1a4a184a084b0626032a8b08290a260b940b8403240b1402130b6204210a2b9a3b7b09792b692a642a6a896b285a0b470b4b3a4b0626032a97182403240a23021304210a3b742a6b285a3b4b3a4a184a084a87182403240a2302130a3b7b3a742a6a896a3b4b3a4a184a084)) = box14457_9_gram3_run32 := by decide +kernel

private def box14457_9_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram3_run32.bind (run row14457Orientation.signs 32 0xb6323241b6a042902130321021b9b0a792b642a6b285a0b470b4b3a4b1a4a184a084b0626032a8b08290a260b940b8403240b1402130b6204210a2b9a3b7b09792b692a642a6a896))).map Grid.toRows)
private def box14457_9_gram3_run64 : Option (Grid 12) := box14457_9_gram3_run64Rows.map Grid.ofRows
private theorem box14457_9_gram3_run64_eq : (box14457_9_gram3_run32.bind (run row14457Orientation.signs 32 0xb6323241b6a042902130321021b9b0a792b642a6b285a0b470b4b3a4b1a4a184a084b0626032a8b08290a260b940b8403240b1402130b6204210a2b9a3b7b09792b692a642a6a896)) = box14457_9_gram3_run64 := by decide +kernel

private def box14457_9_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram3_run64.bind (run row14457Orientation.signs 4 0xb6323241b6a04290))).map Grid.toRows)
private def box14457_9_gram3_run96 : Option (Grid 12) := box14457_9_gram3_run96Rows.map Grid.ofRows
private theorem box14457_9_gram3_run96_eq : (box14457_9_gram3_run64.bind (run row14457Orientation.signs 4 0xb6323241b6a04290)) = box14457_9_gram3_run96 := by decide +kernel

private theorem box14457_9_gram3_run : box14457_9_gram2_left.bind (run row14457Orientation.signs 100 0xb6323241b6a042902130321021b9b0a792b642a6b285a0b470b4b3a4b1a4a184a084b0626032a8b08290a260b940b8403240b1402130b6204210a2b9a3b7b09792b692a642a6a896b285a0b470b4b3a4b0626032a97182403240a23021304210a3b742a6b285a3b4b3a4a184a084a87182403240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a871b8403240a230a3b7b3a742a6a896a3b4b6a46094a184a0848643a971a871b041a230a9b7b3a7b1a76497a896a3b4b3a4a184a084ba74a974a971a871) = box14457_9_gram3_run96 :=
  run_from_eq row14457Orientation.signs 32 68 0xb6323241b6a042902130321021b9b0a792b642a6b285a0b470b4b3a4b1a4a184a084b0626032a8b08290a260b940b8403240b1402130b6204210a2b9a3b7b09792b692a642a6a896b285a0b470b4b3a4b0626032a97182403240a23021304210a3b742a6b285a3b4b3a4a184a084a87182403240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a871b8403240a230a3b7b3a742a6a896a3b4b6a46094a184a0848643a971a871b041a230a9b7b3a7b1a76497a896a3b4b3a4a184a084ba74a974a971a871 box14457_9_gram3_run0_eq (run_from_eq row14457Orientation.signs 32 36 0xb6323241b6a042902130321021b9b0a792b642a6b285a0b470b4b3a4b1a4a184a084b0626032a8b08290a260b940b8403240b1402130b6204210a2b9a3b7b09792b692a642a6a896b285a0b470b4b3a4b0626032a97182403240a23021304210a3b742a6b285a3b4b3a4a184a084a87182403240a2302130a3b7b3a742a6a896a3b4b3a4a184a084 box14457_9_gram3_run32_eq (run_from_eq row14457Orientation.signs 32 4 0xb6323241b6a042902130321021b9b0a792b642a6b285a0b470b4b3a4b1a4a184a084b0626032a8b08290a260b940b8403240b1402130b6204210a2b9a3b7b09792b692a642a6a896 box14457_9_gram3_run64_eq (box14457_9_gram3_run96_eq)))

def box14457_9_gram3 : Tree 12 := .close 100 0xb6323241b6a042902130321021b9b0a792b642a6b285a0b470b4b3a4b1a4a184a084b0626032a8b08290a260b940b8403240b1402130b6204210a2b9a3b7b09792b692a642a6a896b285a0b470b4b3a4b0626032a97182403240a23021304210a3b742a6b285a3b4b3a4a184a084a87182403240a2302130a3b7b3a742a6a896a3b4b3a4a184a084a971a871b8403240a230a3b7b3a742a6a896a3b4b6a46094a184a0848643a971a871b041a230a9b7b3a7b1a76497a896a3b4b3a4a184a084ba74a974a971a871
private theorem box14457_9_gram3_checked : box14457_9_gram3.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box14457_9_gram3_run (by decide +kernel)

private theorem box14457_9_gram4_run : box14457_9_gram2_right.bind (run row14457Orientation.signs 0 0x0) = box14457_9_gram2_right :=
  run_from_zero row14457Orientation.signs 0 box14457_9_gram2_right

private def box14457_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram2_right 0 0 4 7 (-123289586882417) false).map Grid.toRows)
private def box14457_9_gram4_left : Option (Grid 12) := box14457_9_gram4_leftRows.map Grid.ofRows
private theorem box14457_9_gram4_left_eq : splitChild? row14457Orientation.signs box14457_9_gram2_right 0 0 4 7 (-123289586882417) false = box14457_9_gram4_left := by decide +kernel

private def box14457_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram2_right 0 0 4 7 (-123289586882417) true).map Grid.toRows)
private def box14457_9_gram4_right : Option (Grid 12) := box14457_9_gram4_rightRows.map Grid.ofRows
private theorem box14457_9_gram4_right_eq : splitChild? row14457Orientation.signs box14457_9_gram2_right 0 0 4 7 (-123289586882417) true = box14457_9_gram4_right := by decide +kernel

private def box14457_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram4_left.bind (run row14457Orientation.signs 18 0xb96292b0b62092b692a6b285824042a6b940b840a230a9b7a3b4b6a4a084ba74a874b074))).map Grid.toRows)
private def box14457_9_gram5_run0 : Option (Grid 12) := box14457_9_gram5_run0Rows.map Grid.ofRows
private theorem box14457_9_gram5_run0_eq : (box14457_9_gram4_left.bind (run row14457Orientation.signs 18 0xb96292b0b62092b692a6b285824042a6b940b840a230a9b7a3b4b6a4a084ba74a874b074)) = box14457_9_gram5_run0 := by decide +kernel

private theorem box14457_9_gram5_run : box14457_9_gram4_left.bind (run row14457Orientation.signs 18 0xb96292b0b62092b692a6b285824042a6b940b840a230a9b7a3b4b6a4a084ba74a874b074) = box14457_9_gram5_run0 :=
  box14457_9_gram5_run0_eq

def box14457_9_gram5 : Tree 12 := .close 18 0xb96292b0b62092b692a6b285824042a6b940b840a230a9b7a3b4b6a4a084ba74a874b074
private theorem box14457_9_gram5_checked : box14457_9_gram5.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box14457_9_gram5_run (by decide +kernel)

private def box14457_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram4_right.bind (run row14457Orientation.signs 32 0x976276a192b072909720612072b96197219792b6b285b9a4a9747263603276a182403240a9b792a642a6a1b4b1744281a971a260b940a230b1a782b5a0b4b8a4b6a4a384a184ba74a874b074))).map Grid.toRows)
private def box14457_9_gram6_run0 : Option (Grid 12) := box14457_9_gram6_run0Rows.map Grid.ofRows
private theorem box14457_9_gram6_run0_eq : (box14457_9_gram4_right.bind (run row14457Orientation.signs 32 0x976276a192b072909720612072b96197219792b6b285b9a4a9747263603276a182403240a9b792a642a6a1b4b1744281a971a260b940a230b1a782b5a0b4b8a4b6a4a384a184ba74a874b074)) = box14457_9_gram6_run0 := by decide +kernel

private def box14457_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram6_run0.bind (run row14457Orientation.signs 6 0x976276a192b0729097206120))).map Grid.toRows)
private def box14457_9_gram6_run32 : Option (Grid 12) := box14457_9_gram6_run32Rows.map Grid.ofRows
private theorem box14457_9_gram6_run32_eq : (box14457_9_gram6_run0.bind (run row14457Orientation.signs 6 0x976276a192b0729097206120)) = box14457_9_gram6_run32 := by decide +kernel

private theorem box14457_9_gram6_run : box14457_9_gram4_right.bind (run row14457Orientation.signs 38 0x976276a192b072909720612072b96197219792b6b285b9a4a9747263603276a182403240a9b792a642a6a1b4b1744281a971a260b940a230b1a782b5a0b4b8a4b6a4a384a184ba74a874b074) = box14457_9_gram6_run32 :=
  run_from_eq row14457Orientation.signs 32 6 0x976276a192b072909720612072b96197219792b6b285b9a4a9747263603276a182403240a9b792a642a6a1b4b1744281a971a260b940a230b1a782b5a0b4b8a4b6a4a384a184ba74a874b074 box14457_9_gram6_run0_eq (box14457_9_gram6_run32_eq)

def box14457_9_gram6 : Tree 12 := .close 38 0x976276a192b072909720612072b96197219792b6b285b9a4a9747263603276a182403240a9b792a642a6a1b4b1744281a971a260b940a230b1a782b5a0b4b8a4b6a4a384a184ba74a874b074
private theorem box14457_9_gram6_checked : box14457_9_gram6.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box14457_9_gram6_run (by decide +kernel)

def box14457_9_gram4 : Tree 12 := .split 0 0x0 4 7 (-123289586882417) box14457_9_gram5 box14457_9_gram6
private theorem box14457_9_gram4_checked : box14457_9_gram4.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box14457_9_gram4_run box14457_9_gram4_left_eq box14457_9_gram4_right_eq box14457_9_gram5_checked box14457_9_gram6_checked

def box14457_9_gram2 : Tree 12 := .split 42 0xa184a8714210a184a871849061802130b097a1847483603243814081a871849032606098a184649381938643914390438043603243814081819391434381a8718490326060986194649381938643914390438043 4 7 (-135517401943421) box14457_9_gram3 box14457_9_gram4
private theorem box14457_9_gram2_checked : box14457_9_gram2.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box14457_9_gram2_run box14457_9_gram2_left_eq box14457_9_gram2_right_eq box14457_9_gram3_checked box14457_9_gram4_checked

private def box14457_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram1_right.bind (run row14457Orientation.signs 20 0x60948193914380436032408184903260431060948193914380436032408184904310819391438043))).map Grid.toRows)
private def box14457_9_gram7_run0 : Option (Grid 12) := box14457_9_gram7_run0Rows.map Grid.ofRows
private theorem box14457_9_gram7_run0_eq : (box14457_9_gram1_right.bind (run row14457Orientation.signs 20 0x60948193914380436032408184903260431060948193914380436032408184904310819391438043)) = box14457_9_gram7_run0 := by decide +kernel

private theorem box14457_9_gram7_run : box14457_9_gram1_right.bind (run row14457Orientation.signs 20 0x60948193914380436032408184903260431060948193914380436032408184904310819391438043) = box14457_9_gram7_run0 :=
  box14457_9_gram7_run0_eq

private def box14457_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram7_run0 0 0 4 7 (-128321293130440) false).map Grid.toRows)
private def box14457_9_gram7_left : Option (Grid 12) := box14457_9_gram7_leftRows.map Grid.ofRows
private theorem box14457_9_gram7_left_eq : splitChild? row14457Orientation.signs box14457_9_gram7_run0 0 0 4 7 (-128321293130440) false = box14457_9_gram7_left := by decide +kernel

private def box14457_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram7_run0 0 0 4 7 (-128321293130440) true).map Grid.toRows)
private def box14457_9_gram7_right : Option (Grid 12) := box14457_9_gram7_rightRows.map Grid.ofRows
private theorem box14457_9_gram7_right_eq : splitChild? row14457Orientation.signs box14457_9_gram7_run0 0 0 4 7 (-128321293130440) true = box14457_9_gram7_right := by decide +kernel

private def box14457_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram7_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_9_gram8_run0 : Option (Grid 12) := box14457_9_gram8_run0Rows.map Grid.ofRows
private theorem box14457_9_gram8_run0_eq : (box14457_9_gram7_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_9_gram8_run0 := by decide +kernel

private theorem box14457_9_gram8_run : box14457_9_gram7_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_9_gram8_run0 :=
  box14457_9_gram8_run0_eq

def box14457_9_gram8 : Tree 12 := .close 1 0x7043
private theorem box14457_9_gram8_checked : box14457_9_gram8.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box14457_9_gram8_run (by decide +kernel)

private def box14457_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram7_right.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b0748043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a37481939143804342313240408142313240a2302130431042a6a0b4a374b07481939143804340813240a230431042a6a0b4a374b0748193914380434081a2304310a0b4a374b074819391438043408143108193914380434081849043108193914380434081431042108193914380434081849021304310ba748193914380434081a871849032604310))).map Grid.toRows)
private def box14457_9_gram9_run0 : Option (Grid 12) := box14457_9_gram9_run0Rows.map Grid.ofRows
private theorem box14457_9_gram9_run0_eq : (box14457_9_gram7_right.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b0748043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a37481939143804342313240408142313240a2302130431042a6a0b4a374b07481939143804340813240a230431042a6a0b4a374b0748193914380434081a2304310a0b4a374b074819391438043408143108193914380434081849043108193914380434081431042108193914380434081849021304310ba748193914380434081a871849032604310)) = box14457_9_gram9_run0 := by decide +kernel

private def box14457_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram9_run0.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b0748043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a37481939143804342313240408142313240a2302130431042a6a0b4a374b07481939143804340813240a230431042a6a0b4a374b0748193914380434081a2304310a0b4a374b0748193))).map Grid.toRows)
private def box14457_9_gram9_run32 : Option (Grid 12) := box14457_9_gram9_run32Rows.map Grid.ofRows
private theorem box14457_9_gram9_run32_eq : (box14457_9_gram9_run0.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b0748043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a37481939143804342313240408142313240a2302130431042a6a0b4a374b07481939143804340813240a230431042a6a0b4a374b0748193914380434081a2304310a0b4a374b0748193)) = box14457_9_gram9_run32 := by decide +kernel

private def box14457_9_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram9_run32.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b0748043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a3748193914380434231))).map Grid.toRows)
private def box14457_9_gram9_run64 : Option (Grid 12) := box14457_9_gram9_run64Rows.map Grid.ofRows
private theorem box14457_9_gram9_run64_eq : (box14457_9_gram9_run32.bind (run row14457Orientation.signs 32 0x42a6a0b4a374b0748043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a3748193914380434231)) = box14457_9_gram9_run64 := by decide +kernel

private def box14457_9_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram9_run64.bind (run row14457Orientation.signs 11 0x42a6a0b4a374b0748043408142313240a23021304310))).map Grid.toRows)
private def box14457_9_gram9_run96 : Option (Grid 12) := box14457_9_gram9_run96Rows.map Grid.ofRows
private theorem box14457_9_gram9_run96_eq : (box14457_9_gram9_run64.bind (run row14457Orientation.signs 11 0x42a6a0b4a374b0748043408142313240a23021304310)) = box14457_9_gram9_run96 := by decide +kernel

private theorem box14457_9_gram9_run : box14457_9_gram7_right.bind (run row14457Orientation.signs 107 0x42a6a0b4a374b0748043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a37481939143804342313240408142313240a2302130431042a6a0b4a374b07481939143804340813240a230431042a6a0b4a374b0748193914380434081a2304310a0b4a374b074819391438043408143108193914380434081849043108193914380434081431042108193914380434081849021304310ba748193914380434081a871849032604310) = box14457_9_gram9_run96 :=
  run_from_eq row14457Orientation.signs 32 75 0x42a6a0b4a374b0748043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a37481939143804342313240408142313240a2302130431042a6a0b4a374b07481939143804340813240a230431042a6a0b4a374b0748193914380434081a2304310a0b4a374b074819391438043408143108193914380434081849043108193914380434081431042108193914380434081849021304310ba748193914380434081a871849032604310 box14457_9_gram9_run0_eq (run_from_eq row14457Orientation.signs 32 43 0x42a6a0b4a374b0748043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a37481939143804342313240408142313240a2302130431042a6a0b4a374b07481939143804340813240a230431042a6a0b4a374b0748193914380434081a2304310a0b4a374b0748193 box14457_9_gram9_run32_eq (run_from_eq row14457Orientation.signs 32 11 0x42a6a0b4a374b0748043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a3748193914380434231 box14457_9_gram9_run64_eq (box14457_9_gram9_run96_eq)))

private def box14457_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram9_run96 0 0 3 4 (95369403910750) false).map Grid.toRows)
private def box14457_9_gram9_left : Option (Grid 12) := box14457_9_gram9_leftRows.map Grid.ofRows
private theorem box14457_9_gram9_left_eq : splitChild? row14457Orientation.signs box14457_9_gram9_run96 0 0 3 4 (95369403910750) false = box14457_9_gram9_left := by decide +kernel

private def box14457_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram9_run96 0 0 3 4 (95369403910750) true).map Grid.toRows)
private def box14457_9_gram9_right : Option (Grid 12) := box14457_9_gram9_rightRows.map Grid.ofRows
private theorem box14457_9_gram9_right_eq : splitChild? row14457Orientation.signs box14457_9_gram9_run96 0 0 3 4 (95369403910750) true = box14457_9_gram9_right := by decide +kernel

private def box14457_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram9_left.bind (run row14457Orientation.signs 32 0xb92092b6b285b6a4b63264324231b940b84082403240213042a6b285b8a4b074a843b043904340814231b84082403240a230213042a6a084a874b374a374b07484938193a8439143b04380434231403184903240a2302130))).map Grid.toRows)
private def box14457_9_gram10_run0 : Option (Grid 12) := box14457_9_gram10_run0Rows.map Grid.ofRows
private theorem box14457_9_gram10_run0_eq : (box14457_9_gram9_left.bind (run row14457Orientation.signs 32 0xb92092b6b285b6a4b63264324231b940b84082403240213042a6b285b8a4b074a843b043904340814231b84082403240a230213042a6a084a874b374a374b07484938193a8439143b04380434231403184903240a2302130)) = box14457_9_gram10_run0 := by decide +kernel

private def box14457_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram10_run0.bind (run row14457Orientation.signs 12 0xb92092b6b285b6a4b63264324231b940b840824032402130))).map Grid.toRows)
private def box14457_9_gram10_run32 : Option (Grid 12) := box14457_9_gram10_run32Rows.map Grid.ofRows
private theorem box14457_9_gram10_run32_eq : (box14457_9_gram10_run0.bind (run row14457Orientation.signs 12 0xb92092b6b285b6a4b63264324231b940b840824032402130)) = box14457_9_gram10_run32 := by decide +kernel

private theorem box14457_9_gram10_run : box14457_9_gram9_left.bind (run row14457Orientation.signs 44 0xb92092b6b285b6a4b63264324231b940b84082403240213042a6b285b8a4b074a843b043904340814231b84082403240a230213042a6a084a874b374a374b07484938193a8439143b04380434231403184903240a2302130) = box14457_9_gram10_run32 :=
  run_from_eq row14457Orientation.signs 32 12 0xb92092b6b285b6a4b63264324231b940b84082403240213042a6b285b8a4b074a843b043904340814231b84082403240a230213042a6a084a874b374a374b07484938193a8439143b04380434231403184903240a2302130 box14457_9_gram10_run0_eq (box14457_9_gram10_run32_eq)

def box14457_9_gram10 : Tree 12 := .close 44 0xb92092b6b285b6a4b63264324231b940b84082403240213042a6b285b8a4b074a843b043904340814231b84082403240a230213042a6a084a874b374a374b07484938193a8439143b04380434231403184903240a2302130
private theorem box14457_9_gram10_checked : box14457_9_gram10.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box14457_9_gram10_run (by decide +kernel)

private def box14457_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram9_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_9_gram11_run0 : Option (Grid 12) := box14457_9_gram11_run0Rows.map Grid.ofRows
private theorem box14457_9_gram11_run0_eq : (box14457_9_gram9_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_9_gram11_run0 := by decide +kernel

private theorem box14457_9_gram11_run : box14457_9_gram9_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_9_gram11_run0 :=
  box14457_9_gram11_run0_eq

def box14457_9_gram11 : Tree 12 := .close 1 0x7043
private theorem box14457_9_gram11_checked : box14457_9_gram11.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box14457_9_gram11_run (by decide +kernel)

def box14457_9_gram9 : Tree 12 := .split 107 0x42a6a0b4a374b0748043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a0b4a374b074819391438043408142313240a2302130431042a6a37481939143804342313240408142313240a2302130431042a6a0b4a374b07481939143804340813240a230431042a6a0b4a374b0748193914380434081a2304310a0b4a374b074819391438043408143108193914380434081849043108193914380434081431042108193914380434081849021304310ba748193914380434081a871849032604310 3 4 (95369403910750) box14457_9_gram10 box14457_9_gram11
private theorem box14457_9_gram9_checked : box14457_9_gram9.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box14457_9_gram9_run box14457_9_gram9_left_eq box14457_9_gram9_right_eq box14457_9_gram10_checked box14457_9_gram11_checked

def box14457_9_gram7 : Tree 12 := .split 20 0x60948193914380436032408184903260431060948193914380436032408184904310819391438043 4 7 (-128321293130440) box14457_9_gram8 box14457_9_gram9
private theorem box14457_9_gram7_checked : box14457_9_gram7.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box14457_9_gram7_run box14457_9_gram7_left_eq box14457_9_gram7_right_eq box14457_9_gram8_checked box14457_9_gram9_checked

def box14457_9_gram1 : Tree 12 := .split 7 0xa8b7649776a4ba746493b8407430 3 4 (82511900084570) box14457_9_gram2 box14457_9_gram7
private theorem box14457_9_gram1_checked : box14457_9_gram1.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box14457_9_gram1_run box14457_9_gram1_left_eq box14457_9_gram1_right_eq box14457_9_gram2_checked box14457_9_gram7_checked

private def box14457_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram0_right.bind (run row14457Orientation.signs 10 0x60324081a87184903260a8b7ba7464936032b840))).map Grid.toRows)
private def box14457_9_gram12_run0 : Option (Grid 12) := box14457_9_gram12_run0Rows.map Grid.ofRows
private theorem box14457_9_gram12_run0_eq : (box14457_9_gram0_right.bind (run row14457Orientation.signs 10 0x60324081a87184903260a8b7ba7464936032b840)) = box14457_9_gram12_run0 := by decide +kernel

private theorem box14457_9_gram12_run : box14457_9_gram0_right.bind (run row14457Orientation.signs 10 0x60324081a87184903260a8b7ba7464936032b840) = box14457_9_gram12_run0 :=
  box14457_9_gram12_run0_eq

private def box14457_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram12_run0 0 0 3 4 (82511900084570) false).map Grid.toRows)
private def box14457_9_gram12_left : Option (Grid 12) := box14457_9_gram12_leftRows.map Grid.ofRows
private theorem box14457_9_gram12_left_eq : splitChild? row14457Orientation.signs box14457_9_gram12_run0 0 0 3 4 (82511900084570) false = box14457_9_gram12_left := by decide +kernel

private def box14457_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram12_run0 0 0 3 4 (82511900084570) true).map Grid.toRows)
private def box14457_9_gram12_right : Option (Grid 12) := box14457_9_gram12_rightRows.map Grid.ofRows
private theorem box14457_9_gram12_right_eq : splitChild? row14457Orientation.signs box14457_9_gram12_run0 0 0 3 4 (82511900084570) true = box14457_9_gram12_right := by decide +kernel

private def box14457_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram12_left.bind (run row14457Orientation.signs 32 0x307470437062729072b992b6b285b6a4726376a16180b840824032404210619792a642a6b074649390438043603276a143814081849061803260a23021306098a296a1b4b9a4a3946194a084a974a874b174649381938643914390438043603243814081849032606098a9b7b1a7ba7464938193768374838643914390438043))).map Grid.toRows)
private def box14457_9_gram13_run0 : Option (Grid 12) := box14457_9_gram13_run0Rows.map Grid.ofRows
private theorem box14457_9_gram13_run0_eq : (box14457_9_gram12_left.bind (run row14457Orientation.signs 32 0x307470437062729072b992b6b285b6a4726376a16180b840824032404210619792a642a6b074649390438043603276a143814081849061803260a23021306098a296a1b4b9a4a3946194a084a974a874b174649381938643914390438043603243814081849032606098a9b7b1a7ba7464938193768374838643914390438043)) = box14457_9_gram13_run0 := by decide +kernel

private def box14457_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram13_run0.bind (run row14457Orientation.signs 32 0x307470437062729072b992b6b285b6a4726376a16180b840824032404210619792a642a6b074649390438043603276a143814081849061803260a23021306098))).map Grid.toRows)
private def box14457_9_gram13_run32 : Option (Grid 12) := box14457_9_gram13_run32Rows.map Grid.ofRows
private theorem box14457_9_gram13_run32_eq : (box14457_9_gram13_run0.bind (run row14457Orientation.signs 32 0x307470437062729072b992b6b285b6a4726376a16180b840824032404210619792a642a6b074649390438043603276a143814081849061803260a23021306098)) = box14457_9_gram13_run32 := by decide +kernel

private theorem box14457_9_gram13_run : box14457_9_gram12_left.bind (run row14457Orientation.signs 64 0x307470437062729072b992b6b285b6a4726376a16180b840824032404210619792a642a6b074649390438043603276a143814081849061803260a23021306098a296a1b4b9a4a3946194a084a974a874b174649381938643914390438043603243814081849032606098a9b7b1a7ba7464938193768374838643914390438043) = box14457_9_gram13_run32 :=
  run_from_eq row14457Orientation.signs 32 32 0x307470437062729072b992b6b285b6a4726376a16180b840824032404210619792a642a6b074649390438043603276a143814081849061803260a23021306098a296a1b4b9a4a3946194a084a974a874b174649381938643914390438043603243814081849032606098a9b7b1a7ba7464938193768374838643914390438043 box14457_9_gram13_run0_eq (box14457_9_gram13_run32_eq)

def box14457_9_gram13 : Tree 12 := .close 64 0x307470437062729072b992b6b285b6a4726376a16180b840824032404210619792a642a6b074649390438043603276a143814081849061803260a23021306098a296a1b4b9a4a3946194a084a974a874b174649381938643914390438043603243814081849032606098a9b7b1a7ba7464938193768374838643914390438043
private theorem box14457_9_gram13_checked : box14457_9_gram13.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box14457_9_gram13_run (by decide +kernel)

private def box14457_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram12_right.bind (run row14457Orientation.signs 16 0x4081849081939143804343104081849081939143804343104081819391438043))).map Grid.toRows)
private def box14457_9_gram14_run0 : Option (Grid 12) := box14457_9_gram14_run0Rows.map Grid.ofRows
private theorem box14457_9_gram14_run0_eq : (box14457_9_gram12_right.bind (run row14457Orientation.signs 16 0x4081849081939143804343104081849081939143804343104081819391438043)) = box14457_9_gram14_run0 := by decide +kernel

private theorem box14457_9_gram14_run : box14457_9_gram12_right.bind (run row14457Orientation.signs 16 0x4081849081939143804343104081849081939143804343104081819391438043) = box14457_9_gram14_run0 :=
  box14457_9_gram14_run0_eq

private def box14457_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram14_run0 0 0 4 7 (-85247937590375) false).map Grid.toRows)
private def box14457_9_gram14_left : Option (Grid 12) := box14457_9_gram14_leftRows.map Grid.ofRows
private theorem box14457_9_gram14_left_eq : splitChild? row14457Orientation.signs box14457_9_gram14_run0 0 0 4 7 (-85247937590375) false = box14457_9_gram14_left := by decide +kernel

private def box14457_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram14_run0 0 0 4 7 (-85247937590375) true).map Grid.toRows)
private def box14457_9_gram14_right : Option (Grid 12) := box14457_9_gram14_rightRows.map Grid.ofRows
private theorem box14457_9_gram14_right_eq : splitChild? row14457Orientation.signs box14457_9_gram14_run0 0 0 4 7 (-85247937590375) true = box14457_9_gram14_right := by decide +kernel

private def box14457_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram14_left.bind (run row14457Orientation.signs 3 0xb1a7a9b7ba74))).map Grid.toRows)
private def box14457_9_gram15_run0 : Option (Grid 12) := box14457_9_gram15_run0Rows.map Grid.ofRows
private theorem box14457_9_gram15_run0_eq : (box14457_9_gram14_left.bind (run row14457Orientation.signs 3 0xb1a7a9b7ba74)) = box14457_9_gram15_run0 := by decide +kernel

private theorem box14457_9_gram15_run : box14457_9_gram14_left.bind (run row14457Orientation.signs 3 0xb1a7a9b7ba74) = box14457_9_gram15_run0 :=
  box14457_9_gram15_run0_eq

private def box14457_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram15_run0 0 0 4 7 (-98154854705894) false).map Grid.toRows)
private def box14457_9_gram15_left : Option (Grid 12) := box14457_9_gram15_leftRows.map Grid.ofRows
private theorem box14457_9_gram15_left_eq : splitChild? row14457Orientation.signs box14457_9_gram15_run0 0 0 4 7 (-98154854705894) false = box14457_9_gram15_left := by decide +kernel

private def box14457_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_9_gram15_run0 0 0 4 7 (-98154854705894) true).map Grid.toRows)
private def box14457_9_gram15_right : Option (Grid 12) := box14457_9_gram15_rightRows.map Grid.ofRows
private theorem box14457_9_gram15_right_eq : splitChild? row14457Orientation.signs box14457_9_gram15_run0 0 0 4 7 (-98154854705894) true = box14457_9_gram15_right := by decide +kernel

private def box14457_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram15_left.bind (run row14457Orientation.signs 23 0x312021a8329882b5b2908290b84092a6a874b074804340818490a2304310a296a1b4b9a4a394a094ba74a974b174))).map Grid.toRows)
private def box14457_9_gram16_run0 : Option (Grid 12) := box14457_9_gram16_run0Rows.map Grid.ofRows
private theorem box14457_9_gram16_run0_eq : (box14457_9_gram15_left.bind (run row14457Orientation.signs 23 0x312021a8329882b5b2908290b84092a6a874b074804340818490a2304310a296a1b4b9a4a394a094ba74a974b174)) = box14457_9_gram16_run0 := by decide +kernel

private theorem box14457_9_gram16_run : box14457_9_gram15_left.bind (run row14457Orientation.signs 23 0x312021a8329882b5b2908290b84092a6a874b074804340818490a2304310a296a1b4b9a4a394a094ba74a974b174) = box14457_9_gram16_run0 :=
  box14457_9_gram16_run0_eq

def box14457_9_gram16 : Tree 12 := .close 23 0x312021a8329882b5b2908290b84092a6a874b074804340818490a2304310a296a1b4b9a4a394a094ba74a974b174
private theorem box14457_9_gram16_checked : box14457_9_gram16.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box14457_9_gram16_run (by decide +kernel)

private def box14457_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram15_right.bind (run row14457Orientation.signs 18 0x40929042423142b0b290213042103210219792a6b074a230213072b9b9a4a394a094a974))).map Grid.toRows)
private def box14457_9_gram17_run0 : Option (Grid 12) := box14457_9_gram17_run0Rows.map Grid.ofRows
private theorem box14457_9_gram17_run0_eq : (box14457_9_gram15_right.bind (run row14457Orientation.signs 18 0x40929042423142b0b290213042103210219792a6b074a230213072b9b9a4a394a094a974)) = box14457_9_gram17_run0 := by decide +kernel

private theorem box14457_9_gram17_run : box14457_9_gram15_right.bind (run row14457Orientation.signs 18 0x40929042423142b0b290213042103210219792a6b074a230213072b9b9a4a394a094a974) = box14457_9_gram17_run0 :=
  box14457_9_gram17_run0_eq

def box14457_9_gram17 : Tree 12 := .close 18 0x40929042423142b0b290213042103210219792a6b074a230213072b9b9a4a394a094a974
private theorem box14457_9_gram17_checked : box14457_9_gram17.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box14457_9_gram17_run (by decide +kernel)

def box14457_9_gram15 : Tree 12 := .split 3 0xb1a7a9b7ba74 4 7 (-98154854705894) box14457_9_gram16 box14457_9_gram17
private theorem box14457_9_gram15_checked : box14457_9_gram15.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box14457_9_gram15_run box14457_9_gram15_left_eq box14457_9_gram15_right_eq box14457_9_gram16_checked box14457_9_gram17_checked

private def box14457_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_9_gram14_right.bind (run row14457Orientation.signs 5 0x84738743874184904310))).map Grid.toRows)
private def box14457_9_gram18_run0 : Option (Grid 12) := box14457_9_gram18_run0Rows.map Grid.ofRows
private theorem box14457_9_gram18_run0_eq : (box14457_9_gram14_right.bind (run row14457Orientation.signs 5 0x84738743874184904310)) = box14457_9_gram18_run0 := by decide +kernel

private theorem box14457_9_gram18_run : box14457_9_gram14_right.bind (run row14457Orientation.signs 5 0x84738743874184904310) = box14457_9_gram18_run0 :=
  box14457_9_gram18_run0_eq

def box14457_9_gram18 : Tree 12 := .close 5 0x84738743874184904310
private theorem box14457_9_gram18_checked : box14457_9_gram18.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box14457_9_gram18_run (by decide +kernel)

def box14457_9_gram14 : Tree 12 := .split 16 0x4081849081939143804343104081849081939143804343104081819391438043 4 7 (-85247937590375) box14457_9_gram15 box14457_9_gram18
private theorem box14457_9_gram14_checked : box14457_9_gram14.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box14457_9_gram14_run box14457_9_gram14_left_eq box14457_9_gram14_right_eq box14457_9_gram15_checked box14457_9_gram18_checked

def box14457_9_gram12 : Tree 12 := .split 10 0x60324081a87184903260a8b7ba7464936032b840 3 4 (82511900084570) box14457_9_gram13 box14457_9_gram14
private theorem box14457_9_gram12_checked : box14457_9_gram12.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box14457_9_gram12_run box14457_9_gram12_left_eq box14457_9_gram12_right_eq box14457_9_gram13_checked box14457_9_gram14_checked

def box14457_9_gram0 : Tree 12 := .split 15 0x4081804384904310b0974081b0418490b697b197b093a073438140817230 4 7 (-111061771821412) box14457_9_gram1 box14457_9_gram12
private theorem box14457_9_gram0_checked : box14457_9_gram0.checkToFrom row14457Orientation.signs (fun _ => false) box14457_9_start = true :=
  Tree.checkToFrom_split_eq box14457_9_gram0_run box14457_9_gram0_left_eq box14457_9_gram0_right_eq box14457_9_gram1_checked box14457_9_gram12_checked

def box14457_9 : CoherenceTree 12 := .box box14457_9_gram0

theorem box14457_9_checked : box14457_9.withAngles row14457Pattern row14457Orientation.signs row14457Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14457Pattern) (s := row14457Orientation.signs) (cuts := row14457Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box14457_9_gram0)
    box14457_9_start_eq box14457_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
