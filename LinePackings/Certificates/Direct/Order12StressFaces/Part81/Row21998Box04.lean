module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21998_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box21998_4_start : Option (Grid 12) := box21998_4_startRows.map Grid.ofRows
private theorem box21998_4_start_eq : (some (angleStart row21998Pattern row21998Cuts (205265626766245, 205635062673177))) = box21998_4_start := by decide +kernel

private def box21998_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_start.bind (run row21998Orientation.signs 21 0x213032102153b13221303210215321303210b253215321303210215321303210b0932153853121303210))).map Grid.toRows)
private def box21998_4_gram0_run0 : Option (Grid 12) := box21998_4_gram0_run0Rows.map Grid.ofRows
private theorem box21998_4_gram0_run0_eq : (box21998_4_start.bind (run row21998Orientation.signs 21 0x213032102153b13221303210215321303210b253215321303210215321303210b0932153853121303210)) = box21998_4_gram0_run0 := by decide +kernel

private theorem box21998_4_gram0_run : box21998_4_start.bind (run row21998Orientation.signs 21 0x213032102153b13221303210215321303210b253215321303210215321303210b0932153853121303210) = box21998_4_gram0_run0 :=
  box21998_4_gram0_run0_eq

private def box21998_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram0_run0 0 0 0 8 (114965608081730) false).map Grid.toRows)
private def box21998_4_gram0_left : Option (Grid 12) := box21998_4_gram0_leftRows.map Grid.ofRows
private theorem box21998_4_gram0_left_eq : splitChild? row21998Orientation.signs box21998_4_gram0_run0 0 0 0 8 (114965608081730) false = box21998_4_gram0_left := by decide +kernel

private def box21998_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram0_run0 0 0 0 8 (114965608081730) true).map Grid.toRows)
private def box21998_4_gram0_right : Option (Grid 12) := box21998_4_gram0_rightRows.map Grid.ofRows
private theorem box21998_4_gram0_right_eq : splitChild? row21998Orientation.signs box21998_4_gram0_run0 0 0 0 8 (114965608081730) true = box21998_4_gram0_right := by decide +kernel

private def box21998_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram0_left.bind (run row21998Orientation.signs 14 0xb051b150b198b0989083b832b13280323251b0515021918021808230))).map Grid.toRows)
private def box21998_4_gram1_run0 : Option (Grid 12) := box21998_4_gram1_run0Rows.map Grid.ofRows
private theorem box21998_4_gram1_run0_eq : (box21998_4_gram0_left.bind (run row21998Orientation.signs 14 0xb051b150b198b0989083b832b13280323251b0515021918021808230)) = box21998_4_gram1_run0 := by decide +kernel

private theorem box21998_4_gram1_run : box21998_4_gram0_left.bind (run row21998Orientation.signs 14 0xb051b150b198b0989083b832b13280323251b0515021918021808230) = box21998_4_gram1_run0 :=
  box21998_4_gram1_run0_eq

def box21998_4_gram1 : Tree 12 := .close 14 0xb051b150b198b0989083b832b13280323251b0515021918021808230
private theorem box21998_4_gram1_checked : box21998_4_gram1.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box21998_4_gram1_run (by decide +kernel)

private def box21998_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram0_right.bind (run row21998Orientation.signs 19 0xb0517120b132502121303210b253215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21998_4_gram2_run0 : Option (Grid 12) := box21998_4_gram2_run0Rows.map Grid.ofRows
private theorem box21998_4_gram2_run0_eq : (box21998_4_gram0_right.bind (run row21998Orientation.signs 19 0xb0517120b132502121303210b253215321303210215321303210215321303210215321303210)) = box21998_4_gram2_run0 := by decide +kernel

private theorem box21998_4_gram2_run : box21998_4_gram0_right.bind (run row21998Orientation.signs 19 0xb0517120b132502121303210b253215321303210215321303210215321303210215321303210) = box21998_4_gram2_run0 :=
  box21998_4_gram2_run0_eq

private def box21998_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram2_run0 0 0 2 8 (107972431485677) false).map Grid.toRows)
private def box21998_4_gram2_left : Option (Grid 12) := box21998_4_gram2_leftRows.map Grid.ofRows
private theorem box21998_4_gram2_left_eq : splitChild? row21998Orientation.signs box21998_4_gram2_run0 0 0 2 8 (107972431485677) false = box21998_4_gram2_left := by decide +kernel

private def box21998_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram2_run0 0 0 2 8 (107972431485677) true).map Grid.toRows)
private def box21998_4_gram2_right : Option (Grid 12) := box21998_4_gram2_rightRows.map Grid.ofRows
private theorem box21998_4_gram2_right_eq : splitChild? row21998Orientation.signs box21998_4_gram2_run0 0 0 2 8 (107972431485677) true = box21998_4_gram2_right := by decide +kernel

private def box21998_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram2_left.bind (run row21998Orientation.signs 1 0xb832))).map Grid.toRows)
private def box21998_4_gram3_run0 : Option (Grid 12) := box21998_4_gram3_run0Rows.map Grid.ofRows
private theorem box21998_4_gram3_run0_eq : (box21998_4_gram2_left.bind (run row21998Orientation.signs 1 0xb832)) = box21998_4_gram3_run0 := by decide +kernel

private theorem box21998_4_gram3_run : box21998_4_gram2_left.bind (run row21998Orientation.signs 1 0xb832) = box21998_4_gram3_run0 :=
  box21998_4_gram3_run0_eq

private def box21998_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram3_run0 0 0 0 8 (160300335377453) false).map Grid.toRows)
private def box21998_4_gram3_left : Option (Grid 12) := box21998_4_gram3_leftRows.map Grid.ofRows
private theorem box21998_4_gram3_left_eq : splitChild? row21998Orientation.signs box21998_4_gram3_run0 0 0 0 8 (160300335377453) false = box21998_4_gram3_left := by decide +kernel

private def box21998_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram3_run0 0 0 0 8 (160300335377453) true).map Grid.toRows)
private def box21998_4_gram3_right : Option (Grid 12) := box21998_4_gram3_rightRows.map Grid.ofRows
private theorem box21998_4_gram3_right_eq : splitChild? row21998Orientation.signs box21998_4_gram3_run0 0 0 0 8 (160300335377453) true = box21998_4_gram3_right := by decide +kernel

private def box21998_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram3_left.bind (run row21998Orientation.signs 17 0xb051b198b890b051b198b890b051b198b8907385b05194608510b198b09390838130))).map Grid.toRows)
private def box21998_4_gram4_run0 : Option (Grid 12) := box21998_4_gram4_run0Rows.map Grid.ofRows
private theorem box21998_4_gram4_run0_eq : (box21998_4_gram3_left.bind (run row21998Orientation.signs 17 0xb051b198b890b051b198b890b051b198b8907385b05194608510b198b09390838130)) = box21998_4_gram4_run0 := by decide +kernel

private theorem box21998_4_gram4_run : box21998_4_gram3_left.bind (run row21998Orientation.signs 17 0xb051b198b890b051b198b890b051b198b8907385b05194608510b198b09390838130) = box21998_4_gram4_run0 :=
  box21998_4_gram4_run0_eq

private def box21998_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram4_run0 0 0 2 8 (62938685706793) false).map Grid.toRows)
private def box21998_4_gram4_left : Option (Grid 12) := box21998_4_gram4_leftRows.map Grid.ofRows
private theorem box21998_4_gram4_left_eq : splitChild? row21998Orientation.signs box21998_4_gram4_run0 0 0 2 8 (62938685706793) false = box21998_4_gram4_left := by decide +kernel

private def box21998_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram4_run0 0 0 2 8 (62938685706793) true).map Grid.toRows)
private def box21998_4_gram4_right : Option (Grid 12) := box21998_4_gram4_rightRows.map Grid.ofRows
private theorem box21998_4_gram4_right_eq : splitChild? row21998Orientation.signs box21998_4_gram4_run0 0 0 2 8 (62938685706793) true = box21998_4_gram4_right := by decide +kernel

private def box21998_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram4_left.bind (run row21998Orientation.signs 20 0x74bab7327490b46094607398978360b2b682b69073989783b0517398b19897837382b1827082b832))).map Grid.toRows)
private def box21998_4_gram5_run0 : Option (Grid 12) := box21998_4_gram5_run0Rows.map Grid.ofRows
private theorem box21998_4_gram5_run0_eq : (box21998_4_gram4_left.bind (run row21998Orientation.signs 20 0x74bab7327490b46094607398978360b2b682b69073989783b0517398b19897837382b1827082b832)) = box21998_4_gram5_run0 := by decide +kernel

private theorem box21998_4_gram5_run : box21998_4_gram4_left.bind (run row21998Orientation.signs 20 0x74bab7327490b46094607398978360b2b682b69073989783b0517398b19897837382b1827082b832) = box21998_4_gram5_run0 :=
  box21998_4_gram5_run0_eq

def box21998_4_gram5 : Tree 12 := .close 20 0x74bab7327490b46094607398978360b2b682b69073989783b0517398b19897837382b1827082b832
private theorem box21998_4_gram5_checked : box21998_4_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box21998_4_gram5_run (by decide +kernel)

private def box21998_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram4_right.bind (run row21998Orientation.signs 32 0x907470939783739274909780974074ba7398709497839283b732b4909740321074ba739870949783b25321537382b732b0519740321074bab75373827082b132b4902180))).map Grid.toRows)
private def box21998_4_gram6_run0 : Option (Grid 12) := box21998_4_gram6_run0Rows.map Grid.ofRows
private theorem box21998_4_gram6_run0_eq : (box21998_4_gram4_right.bind (run row21998Orientation.signs 32 0x907470939783739274909780974074ba7398709497839283b732b4909740321074ba739870949783b25321537382b732b0519740321074bab75373827082b132b4902180)) = box21998_4_gram6_run0 := by decide +kernel

private def box21998_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram6_run0.bind (run row21998Orientation.signs 2 0x90747093))).map Grid.toRows)
private def box21998_4_gram6_run32 : Option (Grid 12) := box21998_4_gram6_run32Rows.map Grid.ofRows
private theorem box21998_4_gram6_run32_eq : (box21998_4_gram6_run0.bind (run row21998Orientation.signs 2 0x90747093)) = box21998_4_gram6_run32 := by decide +kernel

private theorem box21998_4_gram6_run : box21998_4_gram4_right.bind (run row21998Orientation.signs 34 0x907470939783739274909780974074ba7398709497839283b732b4909740321074ba739870949783b25321537382b732b0519740321074bab75373827082b132b4902180) = box21998_4_gram6_run32 :=
  run_from_eq row21998Orientation.signs 32 2 0x907470939783739274909780974074ba7398709497839283b732b4909740321074ba739870949783b25321537382b732b0519740321074bab75373827082b132b4902180 box21998_4_gram6_run0_eq (box21998_4_gram6_run32_eq)

def box21998_4_gram6 : Tree 12 := .close 34 0x907470939783739274909780974074ba7398709497839283b732b4909740321074ba739870949783b25321537382b732b0519740321074bab75373827082b132b4902180
private theorem box21998_4_gram6_checked : box21998_4_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box21998_4_gram6_run (by decide +kernel)

def box21998_4_gram4 : Tree 12 := .split 17 0xb051b198b890b051b198b890b051b198b8907385b05194608510b198b09390838130 2 8 (62938685706793) box21998_4_gram5 box21998_4_gram6
private theorem box21998_4_gram4_checked : box21998_4_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box21998_4_gram4_run box21998_4_gram4_left_eq box21998_4_gram4_right_eq box21998_4_gram5_checked box21998_4_gram6_checked

private def box21998_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram3_right.bind (run row21998Orientation.signs 2 0x82308410))).map Grid.toRows)
private def box21998_4_gram7_run0 : Option (Grid 12) := box21998_4_gram7_run0Rows.map Grid.ofRows
private theorem box21998_4_gram7_run0_eq : (box21998_4_gram3_right.bind (run row21998Orientation.signs 2 0x82308410)) = box21998_4_gram7_run0 := by decide +kernel

private theorem box21998_4_gram7_run : box21998_4_gram3_right.bind (run row21998Orientation.signs 2 0x82308410) = box21998_4_gram7_run0 :=
  box21998_4_gram7_run0_eq

private def box21998_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram7_run0 0 0 2 8 (67703075052658) false).map Grid.toRows)
private def box21998_4_gram7_left : Option (Grid 12) := box21998_4_gram7_leftRows.map Grid.ofRows
private theorem box21998_4_gram7_left_eq : splitChild? row21998Orientation.signs box21998_4_gram7_run0 0 0 2 8 (67703075052658) false = box21998_4_gram7_left := by decide +kernel

private def box21998_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram7_run0 0 0 2 8 (67703075052658) true).map Grid.toRows)
private def box21998_4_gram7_right : Option (Grid 12) := box21998_4_gram7_rightRows.map Grid.ofRows
private theorem box21998_4_gram7_right_eq : splitChild? row21998Orientation.signs box21998_4_gram7_run0 0 0 2 8 (67703075052658) true = box21998_4_gram7_right := by decide +kernel

private def box21998_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram7_left.bind (run row21998Orientation.signs 32 0x4091946040919781719094607398409197817190946040919781719094604091978194604091719094604091913097839180946084608130908373827082b8328032))).map Grid.toRows)
private def box21998_4_gram8_run0 : Option (Grid 12) := box21998_4_gram8_run0Rows.map Grid.ofRows
private theorem box21998_4_gram8_run0_eq : (box21998_4_gram7_left.bind (run row21998Orientation.signs 32 0x4091946040919781719094607398409197817190946040919781719094604091978194604091719094604091913097839180946084608130908373827082b8328032)) = box21998_4_gram8_run0 := by decide +kernel

private def box21998_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram8_run0.bind (run row21998Orientation.signs 1 0x4091))).map Grid.toRows)
private def box21998_4_gram8_run32 : Option (Grid 12) := box21998_4_gram8_run32Rows.map Grid.ofRows
private theorem box21998_4_gram8_run32_eq : (box21998_4_gram8_run0.bind (run row21998Orientation.signs 1 0x4091)) = box21998_4_gram8_run32 := by decide +kernel

private theorem box21998_4_gram8_run : box21998_4_gram7_left.bind (run row21998Orientation.signs 33 0x4091946040919781719094607398409197817190946040919781719094604091978194604091719094604091913097839180946084608130908373827082b8328032) = box21998_4_gram8_run32 :=
  run_from_eq row21998Orientation.signs 32 1 0x4091946040919781719094607398409197817190946040919781719094604091978194604091719094604091913097839180946084608130908373827082b8328032 box21998_4_gram8_run0_eq (box21998_4_gram8_run32_eq)

private def box21998_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram8_run32 0 0 2 8 (47568396836149) false).map Grid.toRows)
private def box21998_4_gram8_left : Option (Grid 12) := box21998_4_gram8_leftRows.map Grid.ofRows
private theorem box21998_4_gram8_left_eq : splitChild? row21998Orientation.signs box21998_4_gram8_run32 0 0 2 8 (47568396836149) false = box21998_4_gram8_left := by decide +kernel

private def box21998_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram8_run32 0 0 2 8 (47568396836149) true).map Grid.toRows)
private def box21998_4_gram8_right : Option (Grid 12) := box21998_4_gram8_rightRows.map Grid.ofRows
private theorem box21998_4_gram8_right_eq : splitChild? row21998Orientation.signs box21998_4_gram8_run32 0 0 2 8 (47568396836149) true = box21998_4_gram8_right := by decide +kernel

private def box21998_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram8_left.bind (run row21998Orientation.signs 7 0x32b9b29892b39283b253b382b832))).map Grid.toRows)
private def box21998_4_gram9_run0 : Option (Grid 12) := box21998_4_gram9_run0Rows.map Grid.ofRows
private theorem box21998_4_gram9_run0_eq : (box21998_4_gram8_left.bind (run row21998Orientation.signs 7 0x32b9b29892b39283b253b382b832)) = box21998_4_gram9_run0 := by decide +kernel

private theorem box21998_4_gram9_run : box21998_4_gram8_left.bind (run row21998Orientation.signs 7 0x32b9b29892b39283b253b382b832) = box21998_4_gram9_run0 :=
  box21998_4_gram9_run0_eq

def box21998_4_gram9 : Tree 12 := .close 7 0x32b9b29892b39283b253b382b832
private theorem box21998_4_gram9_checked : box21998_4_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box21998_4_gram9_run (by decide +kernel)

private def box21998_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram8_right.bind (run row21998Orientation.signs 32 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b4824091978142b07490946074bab4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a7b482b732849140919781b05174907190946074ba7398b1984286b482b732849140919781719094609130813042964286b09392839083738270828032849140919460))).map Grid.toRows)
private def box21998_4_gram10_run0 : Option (Grid 12) := box21998_4_gram10_run0Rows.map Grid.ofRows
private theorem box21998_4_gram10_run0_eq : (box21998_4_gram8_right.bind (run row21998Orientation.signs 32 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b4824091978142b07490946074bab4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a7b482b732849140919781b05174907190946074ba7398b1984286b482b732849140919781719094609130813042964286b09392839083738270828032849140919460)) = box21998_4_gram10_run0 := by decide +kernel

private def box21998_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram10_run0.bind (run row21998Orientation.signs 32 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b4824091978142b07490946074bab4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a7b482))).map Grid.toRows)
private def box21998_4_gram10_run32 : Option (Grid 12) := box21998_4_gram10_run32Rows.map Grid.ofRows
private theorem box21998_4_gram10_run32_eq : (box21998_4_gram10_run0.bind (run row21998Orientation.signs 32 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b4824091978142b07490946074bab4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a7b482)) = box21998_4_gram10_run32 := by decide +kernel

private def box21998_4_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram10_run32.bind (run row21998Orientation.signs 32 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b4824091978142b07490946074bab4a784a7a8977194b482b73284914091978142b0749071909460))).map Grid.toRows)
private def box21998_4_gram10_run64 : Option (Grid 12) := box21998_4_gram10_run64Rows.map Grid.ofRows
private theorem box21998_4_gram10_run64_eq : (box21998_4_gram10_run32.bind (run row21998Orientation.signs 32 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b4824091978142b07490946074bab4a784a7a8977194b482b73284914091978142b0749071909460)) = box21998_4_gram10_run64 := by decide +kernel

private def box21998_4_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram10_run64.bind (run row21998Orientation.signs 32 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b7328491))).map Grid.toRows)
private def box21998_4_gram10_run96 : Option (Grid 12) := box21998_4_gram10_run96Rows.map Grid.ofRows
private theorem box21998_4_gram10_run96_eq : (box21998_4_gram10_run64.bind (run row21998Orientation.signs 32 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b7328491)) = box21998_4_gram10_run96 := by decide +kernel

private def box21998_4_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram10_run96.bind (run row21998Orientation.signs 29 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a897))).map Grid.toRows)
private def box21998_4_gram10_run128 : Option (Grid 12) := box21998_4_gram10_run128Rows.map Grid.ofRows
private theorem box21998_4_gram10_run128_eq : (box21998_4_gram10_run96.bind (run row21998Orientation.signs 29 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a897)) = box21998_4_gram10_run128 := by decide +kernel

private theorem box21998_4_gram10_run : box21998_4_gram8_right.bind (run row21998Orientation.signs 157 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b4824091978142b07490946074bab4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a7b482b732849140919781b05174907190946074ba7398b1984286b482b732849140919781719094609130813042964286b09392839083738270828032849140919460) = box21998_4_gram10_run128 :=
  run_from_eq row21998Orientation.signs 32 125 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b4824091978142b07490946074bab4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a7b482b732849140919781b05174907190946074ba7398b1984286b482b732849140919781719094609130813042964286b09392839083738270828032849140919460 box21998_4_gram10_run0_eq (run_from_eq row21998Orientation.signs 32 93 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b4824091978142b07490946074bab4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a7b482 box21998_4_gram10_run32_eq (run_from_eq row21998Orientation.signs 32 61 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b4824091978142b07490946074bab4a784a7a8977194b482b73284914091978142b0749071909460 box21998_4_gram10_run64_eq (run_from_eq row21998Orientation.signs 32 29 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b7328491 box21998_4_gram10_run96_eq (box21998_4_gram10_run128_eq))))

private def box21998_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram10_run128 0 0 0 8 (178375536485720) false).map Grid.toRows)
private def box21998_4_gram10_left : Option (Grid 12) := box21998_4_gram10_leftRows.map Grid.ofRows
private theorem box21998_4_gram10_left_eq : splitChild? row21998Orientation.signs box21998_4_gram10_run128 0 0 0 8 (178375536485720) false = box21998_4_gram10_left := by decide +kernel

private def box21998_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram10_run128 0 0 0 8 (178375536485720) true).map Grid.toRows)
private def box21998_4_gram10_right : Option (Grid 12) := box21998_4_gram10_rightRows.map Grid.ofRows
private theorem box21998_4_gram10_right_eq : splitChild? row21998Orientation.signs box21998_4_gram10_run128 0 0 0 8 (178375536485720) true = box21998_4_gram10_right := by decide +kernel

private def box21998_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram10_left.bind (run row21998Orientation.signs 2 0x97417190))).map Grid.toRows)
private def box21998_4_gram11_run0 : Option (Grid 12) := box21998_4_gram11_run0Rows.map Grid.ofRows
private theorem box21998_4_gram11_run0_eq : (box21998_4_gram10_left.bind (run row21998Orientation.signs 2 0x97417190)) = box21998_4_gram11_run0 := by decide +kernel

private theorem box21998_4_gram11_run : box21998_4_gram10_left.bind (run row21998Orientation.signs 2 0x97417190) = box21998_4_gram11_run0 :=
  box21998_4_gram11_run0_eq

def box21998_4_gram11 : Tree 12 := .close 2 0x97417190
private theorem box21998_4_gram11_checked : box21998_4_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box21998_4_gram11_run (by decide +kernel)

private def box21998_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram10_right.bind (run row21998Orientation.signs 2 0x97417190))).map Grid.toRows)
private def box21998_4_gram12_run0 : Option (Grid 12) := box21998_4_gram12_run0Rows.map Grid.ofRows
private theorem box21998_4_gram12_run0_eq : (box21998_4_gram10_right.bind (run row21998Orientation.signs 2 0x97417190)) = box21998_4_gram12_run0 := by decide +kernel

private theorem box21998_4_gram12_run : box21998_4_gram10_right.bind (run row21998Orientation.signs 2 0x97417190) = box21998_4_gram12_run0 :=
  box21998_4_gram12_run0_eq

def box21998_4_gram12 : Tree 12 := .close 2 0x97417190
private theorem box21998_4_gram12_checked : box21998_4_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box21998_4_gram12_run (by decide +kernel)

def box21998_4_gram10 : Tree 12 := .split 157 0x74ba7194b482b73270919781947142b0719074ba7398b4a784a7a8974286b7a47194b482b73284917491978142b0719074ba7398b4a784a7a8977194b482b732978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a8977194b4824091978142b07490946074bab4a784a7a8977194b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a784a7a897b482b73284914091978142b074907190946074ba7398b4a7b482b732849140919781b05174907190946074ba7398b1984286b482b732849140919781719094609130813042964286b09392839083738270828032849140919460 0 8 (178375536485720) box21998_4_gram11 box21998_4_gram12
private theorem box21998_4_gram10_checked : box21998_4_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box21998_4_gram10_run box21998_4_gram10_left_eq box21998_4_gram10_right_eq box21998_4_gram11_checked box21998_4_gram12_checked

def box21998_4_gram8 : Tree 12 := .split 33 0x4091946040919781719094607398409197817190946040919781719094604091978194604091719094604091913097839180946084608130908373827082b8328032 2 8 (47568396836149) box21998_4_gram9 box21998_4_gram10
private theorem box21998_4_gram8_checked : box21998_4_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box21998_4_gram8_run box21998_4_gram8_left_eq box21998_4_gram8_right_eq box21998_4_gram9_checked box21998_4_gram10_checked

private def box21998_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram7_right.bind (run row21998Orientation.signs 4 0x97839283b7537382))).map Grid.toRows)
private def box21998_4_gram13_run0 : Option (Grid 12) := box21998_4_gram13_run0Rows.map Grid.ofRows
private theorem box21998_4_gram13_run0_eq : (box21998_4_gram7_right.bind (run row21998Orientation.signs 4 0x97839283b7537382)) = box21998_4_gram13_run0 := by decide +kernel

private theorem box21998_4_gram13_run : box21998_4_gram7_right.bind (run row21998Orientation.signs 4 0x97839283b7537382) = box21998_4_gram13_run0 :=
  box21998_4_gram13_run0_eq

private def box21998_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram13_run0 0 0 0 8 (182967699025315) false).map Grid.toRows)
private def box21998_4_gram13_left : Option (Grid 12) := box21998_4_gram13_leftRows.map Grid.ofRows
private theorem box21998_4_gram13_left_eq : splitChild? row21998Orientation.signs box21998_4_gram13_run0 0 0 0 8 (182967699025315) false = box21998_4_gram13_left := by decide +kernel

private def box21998_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram13_run0 0 0 0 8 (182967699025315) true).map Grid.toRows)
private def box21998_4_gram13_right : Option (Grid 12) := box21998_4_gram13_rightRows.map Grid.ofRows
private theorem box21998_4_gram13_right_eq : splitChild? row21998Orientation.signs box21998_4_gram13_run0 0 0 0 8 (182967699025315) true = box21998_4_gram13_right := by decide +kernel

private def box21998_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram13_left.bind (run row21998Orientation.signs 23 0x91877194749071909460974074ba40919781b490719094604091b051946091309720b198b0939083708291808130))).map Grid.toRows)
private def box21998_4_gram14_run0 : Option (Grid 12) := box21998_4_gram14_run0Rows.map Grid.ofRows
private theorem box21998_4_gram14_run0_eq : (box21998_4_gram13_left.bind (run row21998Orientation.signs 23 0x91877194749071909460974074ba40919781b490719094604091b051946091309720b198b0939083708291808130)) = box21998_4_gram14_run0 := by decide +kernel

private theorem box21998_4_gram14_run : box21998_4_gram13_left.bind (run row21998Orientation.signs 23 0x91877194749071909460974074ba40919781b490719094604091b051946091309720b198b0939083708291808130) = box21998_4_gram14_run0 :=
  box21998_4_gram14_run0_eq

def box21998_4_gram14 : Tree 12 := .close 23 0x91877194749071909460974074ba40919781b490719094604091b051946091309720b198b0939083708291808130
private theorem box21998_4_gram14_checked : box21998_4_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box21998_4_gram14_run (by decide +kernel)

private def box21998_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram13_right.bind (run row21998Orientation.signs 6 0x719091309083708291808130))).map Grid.toRows)
private def box21998_4_gram15_run0 : Option (Grid 12) := box21998_4_gram15_run0Rows.map Grid.ofRows
private theorem box21998_4_gram15_run0_eq : (box21998_4_gram13_right.bind (run row21998Orientation.signs 6 0x719091309083708291808130)) = box21998_4_gram15_run0 := by decide +kernel

private theorem box21998_4_gram15_run : box21998_4_gram13_right.bind (run row21998Orientation.signs 6 0x719091309083708291808130) = box21998_4_gram15_run0 :=
  box21998_4_gram15_run0_eq

private def box21998_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram15_run0 0 0 2 8 (87837753269167) false).map Grid.toRows)
private def box21998_4_gram15_left : Option (Grid 12) := box21998_4_gram15_leftRows.map Grid.ofRows
private theorem box21998_4_gram15_left_eq : splitChild? row21998Orientation.signs box21998_4_gram15_run0 0 0 2 8 (87837753269167) false = box21998_4_gram15_left := by decide +kernel

private def box21998_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram15_run0 0 0 2 8 (87837753269167) true).map Grid.toRows)
private def box21998_4_gram15_right : Option (Grid 12) := box21998_4_gram15_rightRows.map Grid.ofRows
private theorem box21998_4_gram15_right_eq : splitChild? row21998Orientation.signs box21998_4_gram15_run0 0 0 2 8 (87837753269167) true = box21998_4_gram15_right := by decide +kernel

private def box21998_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram15_left.bind (run row21998Orientation.signs 32 0xb421b2402130b4203210b198b4a7428721874276b7a47194b8328491749197819471b4907190946074bab4a77194b732749140919781b49071909460321074bab25373826072b73240919781b051b4907190946021303210b19876827382b83240919781b05176907190946021303210b198409197817190946021303210b2537182b8324091978171909460213032102183b25371827082409132809460))).map Grid.toRows)
private def box21998_4_gram16_run0 : Option (Grid 12) := box21998_4_gram16_run0Rows.map Grid.ofRows
private theorem box21998_4_gram16_run0_eq : (box21998_4_gram15_left.bind (run row21998Orientation.signs 32 0xb421b2402130b4203210b198b4a7428721874276b7a47194b8328491749197819471b4907190946074bab4a77194b732749140919781b49071909460321074bab25373826072b73240919781b051b4907190946021303210b19876827382b83240919781b05176907190946021303210b198409197817190946021303210b2537182b8324091978171909460213032102183b25371827082409132809460)) = box21998_4_gram16_run0 := by decide +kernel

private def box21998_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram16_run0.bind (run row21998Orientation.signs 32 0xb421b2402130b4203210b198b4a7428721874276b7a47194b8328491749197819471b4907190946074bab4a77194b732749140919781b49071909460321074bab25373826072b73240919781b051b4907190946021303210b19876827382))).map Grid.toRows)
private def box21998_4_gram16_run32 : Option (Grid 12) := box21998_4_gram16_run32Rows.map Grid.ofRows
private theorem box21998_4_gram16_run32_eq : (box21998_4_gram16_run0.bind (run row21998Orientation.signs 32 0xb421b2402130b4203210b198b4a7428721874276b7a47194b8328491749197819471b4907190946074bab4a77194b732749140919781b49071909460321074bab25373826072b73240919781b051b4907190946021303210b19876827382)) = box21998_4_gram16_run32 := by decide +kernel

private def box21998_4_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram16_run32.bind (run row21998Orientation.signs 15 0xb421b2402130b4203210b198b4a7428721874276b7a47194b83284917491))).map Grid.toRows)
private def box21998_4_gram16_run64 : Option (Grid 12) := box21998_4_gram16_run64Rows.map Grid.ofRows
private theorem box21998_4_gram16_run64_eq : (box21998_4_gram16_run32.bind (run row21998Orientation.signs 15 0xb421b2402130b4203210b198b4a7428721874276b7a47194b83284917491)) = box21998_4_gram16_run64 := by decide +kernel

private theorem box21998_4_gram16_run : box21998_4_gram15_left.bind (run row21998Orientation.signs 79 0xb421b2402130b4203210b198b4a7428721874276b7a47194b8328491749197819471b4907190946074bab4a77194b732749140919781b49071909460321074bab25373826072b73240919781b051b4907190946021303210b19876827382b83240919781b05176907190946021303210b198409197817190946021303210b2537182b8324091978171909460213032102183b25371827082409132809460) = box21998_4_gram16_run64 :=
  run_from_eq row21998Orientation.signs 32 47 0xb421b2402130b4203210b198b4a7428721874276b7a47194b8328491749197819471b4907190946074bab4a77194b732749140919781b49071909460321074bab25373826072b73240919781b051b4907190946021303210b19876827382b83240919781b05176907190946021303210b198409197817190946021303210b2537182b8324091978171909460213032102183b25371827082409132809460 box21998_4_gram16_run0_eq (run_from_eq row21998Orientation.signs 32 15 0xb421b2402130b4203210b198b4a7428721874276b7a47194b8328491749197819471b4907190946074bab4a77194b732749140919781b49071909460321074bab25373826072b73240919781b051b4907190946021303210b19876827382 box21998_4_gram16_run32_eq (box21998_4_gram16_run64_eq))

def box21998_4_gram16 : Tree 12 := .close 79 0xb421b2402130b4203210b198b4a7428721874276b7a47194b8328491749197819471b4907190946074bab4a77194b732749140919781b49071909460321074bab25373826072b73240919781b051b4907190946021303210b19876827382b83240919781b05176907190946021303210b198409197817190946021303210b2537182b8324091978171909460213032102183b25371827082409132809460
private theorem box21998_4_gram16_checked : box21998_4_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box21998_4_gram16_run (by decide +kernel)

private def box21998_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram15_right.bind (run row21998Orientation.signs 30 0xb490719094604091978194604091946040919460409194604091b05171909460b198b8324091978171909460b2537682738271827082409132809460))).map Grid.toRows)
private def box21998_4_gram17_run0 : Option (Grid 12) := box21998_4_gram17_run0Rows.map Grid.ofRows
private theorem box21998_4_gram17_run0_eq : (box21998_4_gram15_right.bind (run row21998Orientation.signs 30 0xb490719094604091978194604091946040919460409194604091b05171909460b198b8324091978171909460b2537682738271827082409132809460)) = box21998_4_gram17_run0 := by decide +kernel

private theorem box21998_4_gram17_run : box21998_4_gram15_right.bind (run row21998Orientation.signs 30 0xb490719094604091978194604091946040919460409194604091b05171909460b198b8324091978171909460b2537682738271827082409132809460) = box21998_4_gram17_run0 :=
  box21998_4_gram17_run0_eq

private def box21998_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram17_run0 0 0 0 8 (194301380849246) false).map Grid.toRows)
private def box21998_4_gram17_left : Option (Grid 12) := box21998_4_gram17_leftRows.map Grid.ofRows
private theorem box21998_4_gram17_left_eq : splitChild? row21998Orientation.signs box21998_4_gram17_run0 0 0 0 8 (194301380849246) false = box21998_4_gram17_left := by decide +kernel

private def box21998_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram17_run0 0 0 0 8 (194301380849246) true).map Grid.toRows)
private def box21998_4_gram17_right : Option (Grid 12) := box21998_4_gram17_rightRows.map Grid.ofRows
private theorem box21998_4_gram17_right_eq : splitChild? row21998Orientation.signs box21998_4_gram17_run0 0 0 0 8 (194301380849246) true = box21998_4_gram17_right := by decide +kernel

private def box21998_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram17_left.bind (run row21998Orientation.signs 11 0x74bab49074909460b09390837082b732978132808130))).map Grid.toRows)
private def box21998_4_gram18_run0 : Option (Grid 12) := box21998_4_gram18_run0Rows.map Grid.ofRows
private theorem box21998_4_gram18_run0_eq : (box21998_4_gram17_left.bind (run row21998Orientation.signs 11 0x74bab49074909460b09390837082b732978132808130)) = box21998_4_gram18_run0 := by decide +kernel

private theorem box21998_4_gram18_run : box21998_4_gram17_left.bind (run row21998Orientation.signs 11 0x74bab49074909460b09390837082b732978132808130) = box21998_4_gram18_run0 :=
  box21998_4_gram18_run0_eq

def box21998_4_gram18 : Tree 12 := .close 11 0x74bab49074909460b09390837082b732978132808130
private theorem box21998_4_gram18_checked : box21998_4_gram18.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box21998_4_gram18_run (by decide +kernel)

private def box21998_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram17_right.bind (run row21998Orientation.signs 32 0xb4a7b49797b5b7a474919781b49071909460951074bab4a771946072b73275327691749140919781b0515021b4907190619094609130213074bab19891839083b25373827082b832b732978132808130))).map Grid.toRows)
private def box21998_4_gram19_run0 : Option (Grid 12) := box21998_4_gram19_run0Rows.map Grid.ofRows
private theorem box21998_4_gram19_run0_eq : (box21998_4_gram17_right.bind (run row21998Orientation.signs 32 0xb4a7b49797b5b7a474919781b49071909460951074bab4a771946072b73275327691749140919781b0515021b4907190619094609130213074bab19891839083b25373827082b832b732978132808130)) = box21998_4_gram19_run0 := by decide +kernel

private def box21998_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram19_run0.bind (run row21998Orientation.signs 8 0xb4a7b49797b5b7a474919781b4907190))).map Grid.toRows)
private def box21998_4_gram19_run32 : Option (Grid 12) := box21998_4_gram19_run32Rows.map Grid.ofRows
private theorem box21998_4_gram19_run32_eq : (box21998_4_gram19_run0.bind (run row21998Orientation.signs 8 0xb4a7b49797b5b7a474919781b4907190)) = box21998_4_gram19_run32 := by decide +kernel

private theorem box21998_4_gram19_run : box21998_4_gram17_right.bind (run row21998Orientation.signs 40 0xb4a7b49797b5b7a474919781b49071909460951074bab4a771946072b73275327691749140919781b0515021b4907190619094609130213074bab19891839083b25373827082b832b732978132808130) = box21998_4_gram19_run32 :=
  run_from_eq row21998Orientation.signs 32 8 0xb4a7b49797b5b7a474919781b49071909460951074bab4a771946072b73275327691749140919781b0515021b4907190619094609130213074bab19891839083b25373827082b832b732978132808130 box21998_4_gram19_run0_eq (box21998_4_gram19_run32_eq)

def box21998_4_gram19 : Tree 12 := .close 40 0xb4a7b49797b5b7a474919781b49071909460951074bab4a771946072b73275327691749140919781b0515021b4907190619094609130213074bab19891839083b25373827082b832b732978132808130
private theorem box21998_4_gram19_checked : box21998_4_gram19.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box21998_4_gram19_run (by decide +kernel)

def box21998_4_gram17 : Tree 12 := .split 30 0xb490719094604091978194604091946040919460409194604091b05171909460b198b8324091978171909460b2537682738271827082409132809460 0 8 (194301380849246) box21998_4_gram18 box21998_4_gram19
private theorem box21998_4_gram17_checked : box21998_4_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box21998_4_gram17_run box21998_4_gram17_left_eq box21998_4_gram17_right_eq box21998_4_gram18_checked box21998_4_gram19_checked

def box21998_4_gram15 : Tree 12 := .split 6 0x719091309083708291808130 2 8 (87837753269167) box21998_4_gram16 box21998_4_gram17
private theorem box21998_4_gram15_checked : box21998_4_gram15.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box21998_4_gram15_run box21998_4_gram15_left_eq box21998_4_gram15_right_eq box21998_4_gram16_checked box21998_4_gram17_checked

def box21998_4_gram13 : Tree 12 := .split 4 0x97839283b7537382 0 8 (182967699025315) box21998_4_gram14 box21998_4_gram15
private theorem box21998_4_gram13_checked : box21998_4_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box21998_4_gram13_run box21998_4_gram13_left_eq box21998_4_gram13_right_eq box21998_4_gram14_checked box21998_4_gram15_checked

def box21998_4_gram7 : Tree 12 := .split 2 0x82308410 2 8 (67703075052658) box21998_4_gram8 box21998_4_gram13
private theorem box21998_4_gram7_checked : box21998_4_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_4_gram7_run box21998_4_gram7_left_eq box21998_4_gram7_right_eq box21998_4_gram8_checked box21998_4_gram13_checked

def box21998_4_gram3 : Tree 12 := .split 1 0xb832 0 8 (160300335377453) box21998_4_gram4 box21998_4_gram7
private theorem box21998_4_gram3_checked : box21998_4_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_4_gram3_run box21998_4_gram3_left_eq box21998_4_gram3_right_eq box21998_4_gram4_checked box21998_4_gram7_checked

private def box21998_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram2_right.bind (run row21998Orientation.signs 1 0x91b2))).map Grid.toRows)
private def box21998_4_gram20_run0 : Option (Grid 12) := box21998_4_gram20_run0Rows.map Grid.ofRows
private theorem box21998_4_gram20_run0_eq : (box21998_4_gram2_right.bind (run row21998Orientation.signs 1 0x91b2)) = box21998_4_gram20_run0 := by decide +kernel

private theorem box21998_4_gram20_run : box21998_4_gram2_right.bind (run row21998Orientation.signs 1 0x91b2) = box21998_4_gram20_run0 :=
  box21998_4_gram20_run0_eq

private def box21998_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram20_run0 0 0 0 8 (160300335377453) false).map Grid.toRows)
private def box21998_4_gram20_left : Option (Grid 12) := box21998_4_gram20_leftRows.map Grid.ofRows
private theorem box21998_4_gram20_left_eq : splitChild? row21998Orientation.signs box21998_4_gram20_run0 0 0 0 8 (160300335377453) false = box21998_4_gram20_left := by decide +kernel

private def box21998_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram20_run0 0 0 0 8 (160300335377453) true).map Grid.toRows)
private def box21998_4_gram20_right : Option (Grid 12) := box21998_4_gram20_rightRows.map Grid.ofRows
private theorem box21998_4_gram20_right_eq : splitChild? row21998Orientation.signs box21998_4_gram20_run0 0 0 0 8 (160300335377453) true = box21998_4_gram20_right := by decide +kernel

private def box21998_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram20_left.bind (run row21998Orientation.signs 9 0x853185212180812082102153325121808230))).map Grid.toRows)
private def box21998_4_gram21_run0 : Option (Grid 12) := box21998_4_gram21_run0Rows.map Grid.ofRows
private theorem box21998_4_gram21_run0_eq : (box21998_4_gram20_left.bind (run row21998Orientation.signs 9 0x853185212180812082102153325121808230)) = box21998_4_gram21_run0 := by decide +kernel

private theorem box21998_4_gram21_run : box21998_4_gram20_left.bind (run row21998Orientation.signs 9 0x853185212180812082102153325121808230) = box21998_4_gram21_run0 :=
  box21998_4_gram21_run0_eq

def box21998_4_gram21 : Tree 12 := .close 9 0x853185212180812082102153325121808230
private theorem box21998_4_gram21_checked : box21998_4_gram21.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box21998_4_gram21_run (by decide +kernel)

private def box21998_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram20_right.bind (run row21998Orientation.signs 2 0x81308410))).map Grid.toRows)
private def box21998_4_gram22_run0 : Option (Grid 12) := box21998_4_gram22_run0Rows.map Grid.ofRows
private theorem box21998_4_gram22_run0_eq : (box21998_4_gram20_right.bind (run row21998Orientation.signs 2 0x81308410)) = box21998_4_gram22_run0 := by decide +kernel

private theorem box21998_4_gram22_run : box21998_4_gram20_right.bind (run row21998Orientation.signs 2 0x81308410) = box21998_4_gram22_run0 :=
  box21998_4_gram22_run0_eq

private def box21998_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram22_run0 0 0 2 8 (153006177264560) false).map Grid.toRows)
private def box21998_4_gram22_left : Option (Grid 12) := box21998_4_gram22_leftRows.map Grid.ofRows
private theorem box21998_4_gram22_left_eq : splitChild? row21998Orientation.signs box21998_4_gram22_run0 0 0 2 8 (153006177264560) false = box21998_4_gram22_left := by decide +kernel

private def box21998_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram22_run0 0 0 2 8 (153006177264560) true).map Grid.toRows)
private def box21998_4_gram22_right : Option (Grid 12) := box21998_4_gram22_rightRows.map Grid.ofRows
private theorem box21998_4_gram22_right_eq : splitChild? row21998Orientation.signs box21998_4_gram22_run0 0 0 2 8 (153006177264560) true = box21998_4_gram22_right := by decide +kernel

private def box21998_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram22_left.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
private def box21998_4_gram23_run0 : Option (Grid 12) := box21998_4_gram23_run0Rows.map Grid.ofRows
private theorem box21998_4_gram23_run0_eq : (box21998_4_gram22_left.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_4_gram23_run0 := by decide +kernel

private theorem box21998_4_gram23_run : box21998_4_gram22_left.bind (run row21998Orientation.signs 2 0x97837382) = box21998_4_gram23_run0 :=
  box21998_4_gram23_run0_eq

private def box21998_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram23_run0 0 0 0 8 (182967699025315) false).map Grid.toRows)
private def box21998_4_gram23_left : Option (Grid 12) := box21998_4_gram23_leftRows.map Grid.ofRows
private theorem box21998_4_gram23_left_eq : splitChild? row21998Orientation.signs box21998_4_gram23_run0 0 0 0 8 (182967699025315) false = box21998_4_gram23_left := by decide +kernel

private def box21998_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram23_run0 0 0 0 8 (182967699025315) true).map Grid.toRows)
private def box21998_4_gram23_right : Option (Grid 12) := box21998_4_gram23_rightRows.map Grid.ofRows
private theorem box21998_4_gram23_right_eq : splitChild? row21998Orientation.signs box21998_4_gram23_run0 0 0 0 8 (182967699025315) true = box21998_4_gram23_right := by decide +kernel

private def box21998_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram23_left.bind (run row21998Orientation.signs 28 0x21877194978171902190946074ba71537382b73240919281b4907490219094609130972092103210b0939183908370829281918021808130))).map Grid.toRows)
private def box21998_4_gram24_run0 : Option (Grid 12) := box21998_4_gram24_run0Rows.map Grid.ofRows
private theorem box21998_4_gram24_run0_eq : (box21998_4_gram23_left.bind (run row21998Orientation.signs 28 0x21877194978171902190946074ba71537382b73240919281b4907490219094609130972092103210b0939183908370829281918021808130)) = box21998_4_gram24_run0 := by decide +kernel

private theorem box21998_4_gram24_run : box21998_4_gram23_left.bind (run row21998Orientation.signs 28 0x21877194978171902190946074ba71537382b73240919281b4907490219094609130972092103210b0939183908370829281918021808130) = box21998_4_gram24_run0 :=
  box21998_4_gram24_run0_eq

def box21998_4_gram24 : Tree 12 := .close 28 0x21877194978171902190946074ba71537382b73240919281b4907490219094609130972092103210b0939183908370829281918021808130
private theorem box21998_4_gram24_checked : box21998_4_gram24.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box21998_4_gram24_run (by decide +kernel)

private def box21998_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram23_right.bind (run row21998Orientation.signs 4 0x6190913090838130))).map Grid.toRows)
private def box21998_4_gram25_run0 : Option (Grid 12) := box21998_4_gram25_run0Rows.map Grid.ofRows
private theorem box21998_4_gram25_run0_eq : (box21998_4_gram23_right.bind (run row21998Orientation.signs 4 0x6190913090838130)) = box21998_4_gram25_run0 := by decide +kernel

private theorem box21998_4_gram25_run : box21998_4_gram23_right.bind (run row21998Orientation.signs 4 0x6190913090838130) = box21998_4_gram25_run0 :=
  box21998_4_gram25_run0_eq

private def box21998_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram25_run0 0 0 2 8 (130489304375118) false).map Grid.toRows)
private def box21998_4_gram25_left : Option (Grid 12) := box21998_4_gram25_leftRows.map Grid.ofRows
private theorem box21998_4_gram25_left_eq : splitChild? row21998Orientation.signs box21998_4_gram25_run0 0 0 2 8 (130489304375118) false = box21998_4_gram25_left := by decide +kernel

private def box21998_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram25_run0 0 0 2 8 (130489304375118) true).map Grid.toRows)
private def box21998_4_gram25_right : Option (Grid 12) := box21998_4_gram25_rightRows.map Grid.ofRows
private theorem box21998_4_gram25_right_eq : splitChild? row21998Orientation.signs box21998_4_gram25_run0 0 0 2 8 (130489304375118) true = box21998_4_gram25_right := by decide +kernel

private def box21998_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram25_left.bind (run row21998Orientation.signs 20 0x73824091946032104091219094604091978192819460b198b2537153738271827082b83240919460))).map Grid.toRows)
private def box21998_4_gram26_run0 : Option (Grid 12) := box21998_4_gram26_run0Rows.map Grid.ofRows
private theorem box21998_4_gram26_run0_eq : (box21998_4_gram25_left.bind (run row21998Orientation.signs 20 0x73824091946032104091219094604091978192819460b198b2537153738271827082b83240919460)) = box21998_4_gram26_run0 := by decide +kernel

private theorem box21998_4_gram26_run : box21998_4_gram25_left.bind (run row21998Orientation.signs 20 0x73824091946032104091219094604091978192819460b198b2537153738271827082b83240919460) = box21998_4_gram26_run0 :=
  box21998_4_gram26_run0_eq

private def box21998_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram26_run0 0 0 0 8 (194301380849246) false).map Grid.toRows)
private def box21998_4_gram26_left : Option (Grid 12) := box21998_4_gram26_leftRows.map Grid.ofRows
private theorem box21998_4_gram26_left_eq : splitChild? row21998Orientation.signs box21998_4_gram26_run0 0 0 0 8 (194301380849246) false = box21998_4_gram26_left := by decide +kernel

private def box21998_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_4_gram26_run0 0 0 0 8 (194301380849246) true).map Grid.toRows)
private def box21998_4_gram26_right : Option (Grid 12) := box21998_4_gram26_rightRows.map Grid.ofRows
private theorem box21998_4_gram26_right_eq : splitChild? row21998Orientation.signs box21998_4_gram26_run0 0 0 0 8 (194301380849246) true = box21998_4_gram26_right := by decide +kernel

private def box21998_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram26_left.bind (run row21998Orientation.signs 14 0x74bab732b49074909460b0939083b253738270829781b05171903280))).map Grid.toRows)
private def box21998_4_gram27_run0 : Option (Grid 12) := box21998_4_gram27_run0Rows.map Grid.ofRows
private theorem box21998_4_gram27_run0_eq : (box21998_4_gram26_left.bind (run row21998Orientation.signs 14 0x74bab732b49074909460b0939083b253738270829781b05171903280)) = box21998_4_gram27_run0 := by decide +kernel

private theorem box21998_4_gram27_run : box21998_4_gram26_left.bind (run row21998Orientation.signs 14 0x74bab732b49074909460b0939083b253738270829781b05171903280) = box21998_4_gram27_run0 :=
  box21998_4_gram27_run0_eq

def box21998_4_gram27 : Tree 12 := .close 14 0x74bab732b49074909460b0939083b253738270829781b05171903280
private theorem box21998_4_gram27_checked : box21998_4_gram27.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box21998_4_gram27_run (by decide +kernel)

private def box21998_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram26_right.bind (run row21998Orientation.signs 32 0x749094709460974074bab7a440919781b49074907190946074bab4a77185b732753240919781b051749071909460913074bab198718591839083b25373827082b832b732853275329781719032808130))).map Grid.toRows)
private def box21998_4_gram28_run0 : Option (Grid 12) := box21998_4_gram28_run0Rows.map Grid.ofRows
private theorem box21998_4_gram28_run0_eq : (box21998_4_gram26_right.bind (run row21998Orientation.signs 32 0x749094709460974074bab7a440919781b49074907190946074bab4a77185b732753240919781b051749071909460913074bab198718591839083b25373827082b832b732853275329781719032808130)) = box21998_4_gram28_run0 := by decide +kernel

private def box21998_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram28_run0.bind (run row21998Orientation.signs 8 0x749094709460974074bab7a440919781))).map Grid.toRows)
private def box21998_4_gram28_run32 : Option (Grid 12) := box21998_4_gram28_run32Rows.map Grid.ofRows
private theorem box21998_4_gram28_run32_eq : (box21998_4_gram28_run0.bind (run row21998Orientation.signs 8 0x749094709460974074bab7a440919781)) = box21998_4_gram28_run32 := by decide +kernel

private theorem box21998_4_gram28_run : box21998_4_gram26_right.bind (run row21998Orientation.signs 40 0x749094709460974074bab7a440919781b49074907190946074bab4a77185b732753240919781b051749071909460913074bab198718591839083b25373827082b832b732853275329781719032808130) = box21998_4_gram28_run32 :=
  run_from_eq row21998Orientation.signs 32 8 0x749094709460974074bab7a440919781b49074907190946074bab4a77185b732753240919781b051749071909460913074bab198718591839083b25373827082b832b732853275329781719032808130 box21998_4_gram28_run0_eq (box21998_4_gram28_run32_eq)

def box21998_4_gram28 : Tree 12 := .close 40 0x749094709460974074bab7a440919781b49074907190946074bab4a77185b732753240919781b051749071909460913074bab198718591839083b25373827082b832b732853275329781719032808130
private theorem box21998_4_gram28_checked : box21998_4_gram28.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box21998_4_gram28_run (by decide +kernel)

def box21998_4_gram26 : Tree 12 := .split 20 0x73824091946032104091219094604091978192819460b198b2537153738271827082b83240919460 0 8 (194301380849246) box21998_4_gram27 box21998_4_gram28
private theorem box21998_4_gram26_checked : box21998_4_gram26.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box21998_4_gram26_run box21998_4_gram26_left_eq box21998_4_gram26_right_eq box21998_4_gram27_checked box21998_4_gram28_checked

private def box21998_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram25_right.bind (run row21998Orientation.signs 32 0x74ba74858475b73285327532849154715321b4907490719021909460321074ba7385b2537153b0926052b73285327532709140919781658154819281b05185215321719061902190946092103210b19873852185b2537153738260527532b13284914091978165819281b85132518521532121909460b19821857153658273827182708285329281b85185212180))).map Grid.toRows)
private def box21998_4_gram29_run0 : Option (Grid 12) := box21998_4_gram29_run0Rows.map Grid.ofRows
private theorem box21998_4_gram29_run0_eq : (box21998_4_gram25_right.bind (run row21998Orientation.signs 32 0x74ba74858475b73285327532849154715321b4907490719021909460321074ba7385b2537153b0926052b73285327532709140919781658154819281b05185215321719061902190946092103210b19873852185b2537153738260527532b13284914091978165819281b85132518521532121909460b19821857153658273827182708285329281b85185212180)) = box21998_4_gram29_run0 := by decide +kernel

private def box21998_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram29_run0.bind (run row21998Orientation.signs 32 0x74ba74858475b73285327532849154715321b4907490719021909460321074ba7385b2537153b0926052b73285327532709140919781658154819281b05185215321719061902190946092103210))).map Grid.toRows)
private def box21998_4_gram29_run32 : Option (Grid 12) := box21998_4_gram29_run32Rows.map Grid.ofRows
private theorem box21998_4_gram29_run32_eq : (box21998_4_gram29_run0.bind (run row21998Orientation.signs 32 0x74ba74858475b73285327532849154715321b4907490719021909460321074ba7385b2537153b0926052b73285327532709140919781658154819281b05185215321719061902190946092103210)) = box21998_4_gram29_run32 := by decide +kernel

private def box21998_4_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram29_run32.bind (run row21998Orientation.signs 7 0x74ba74858475b732853275328491))).map Grid.toRows)
private def box21998_4_gram29_run64 : Option (Grid 12) := box21998_4_gram29_run64Rows.map Grid.ofRows
private theorem box21998_4_gram29_run64_eq : (box21998_4_gram29_run32.bind (run row21998Orientation.signs 7 0x74ba74858475b732853275328491)) = box21998_4_gram29_run64 := by decide +kernel

private theorem box21998_4_gram29_run : box21998_4_gram25_right.bind (run row21998Orientation.signs 71 0x74ba74858475b73285327532849154715321b4907490719021909460321074ba7385b2537153b0926052b73285327532709140919781658154819281b05185215321719061902190946092103210b19873852185b2537153738260527532b13284914091978165819281b85132518521532121909460b19821857153658273827182708285329281b85185212180) = box21998_4_gram29_run64 :=
  run_from_eq row21998Orientation.signs 32 39 0x74ba74858475b73285327532849154715321b4907490719021909460321074ba7385b2537153b0926052b73285327532709140919781658154819281b05185215321719061902190946092103210b19873852185b2537153738260527532b13284914091978165819281b85132518521532121909460b19821857153658273827182708285329281b85185212180 box21998_4_gram29_run0_eq (run_from_eq row21998Orientation.signs 32 7 0x74ba74858475b73285327532849154715321b4907490719021909460321074ba7385b2537153b0926052b73285327532709140919781658154819281b05185215321719061902190946092103210 box21998_4_gram29_run32_eq (box21998_4_gram29_run64_eq))

def box21998_4_gram29 : Tree 12 := .close 71 0x74ba74858475b73285327532849154715321b4907490719021909460321074ba7385b2537153b0926052b73285327532709140919781658154819281b05185215321719061902190946092103210b19873852185b2537153738260527532b13284914091978165819281b85132518521532121909460b19821857153658273827182708285329281b85185212180
private theorem box21998_4_gram29_checked : box21998_4_gram29.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box21998_4_gram29_run (by decide +kernel)

def box21998_4_gram25 : Tree 12 := .split 4 0x6190913090838130 2 8 (130489304375118) box21998_4_gram26 box21998_4_gram29
private theorem box21998_4_gram25_checked : box21998_4_gram25.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box21998_4_gram25_run box21998_4_gram25_left_eq box21998_4_gram25_right_eq box21998_4_gram26_checked box21998_4_gram29_checked

def box21998_4_gram23 : Tree 12 := .split 2 0x97837382 0 8 (182967699025315) box21998_4_gram24 box21998_4_gram25
private theorem box21998_4_gram23_checked : box21998_4_gram23.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box21998_4_gram23_run box21998_4_gram23_left_eq box21998_4_gram23_right_eq box21998_4_gram24_checked box21998_4_gram25_checked

private def box21998_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_4_gram22_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281))).map Grid.toRows)
private def box21998_4_gram30_run0 : Option (Grid 12) := box21998_4_gram30_run0Rows.map Grid.ofRows
private theorem box21998_4_gram30_run0_eq : (box21998_4_gram22_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281)) = box21998_4_gram30_run0 := by decide +kernel

private theorem box21998_4_gram30_run : box21998_4_gram22_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281) = box21998_4_gram30_run0 :=
  box21998_4_gram30_run0_eq

def box21998_4_gram30 : Tree 12 := .close 6 0x908292102185853291329281
private theorem box21998_4_gram30_checked : box21998_4_gram30.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box21998_4_gram30_run (by decide +kernel)

def box21998_4_gram22 : Tree 12 := .split 2 0x81308410 2 8 (153006177264560) box21998_4_gram23 box21998_4_gram30
private theorem box21998_4_gram22_checked : box21998_4_gram22.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box21998_4_gram22_run box21998_4_gram22_left_eq box21998_4_gram22_right_eq box21998_4_gram23_checked box21998_4_gram30_checked

def box21998_4_gram20 : Tree 12 := .split 1 0x91b2 0 8 (160300335377453) box21998_4_gram21 box21998_4_gram22
private theorem box21998_4_gram20_checked : box21998_4_gram20.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_4_gram20_run box21998_4_gram20_left_eq box21998_4_gram20_right_eq box21998_4_gram21_checked box21998_4_gram22_checked

def box21998_4_gram2 : Tree 12 := .split 19 0xb0517120b132502121303210b253215321303210215321303210215321303210215321303210 2 8 (107972431485677) box21998_4_gram3 box21998_4_gram20
private theorem box21998_4_gram2_checked : box21998_4_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_4_gram2_run box21998_4_gram2_left_eq box21998_4_gram2_right_eq box21998_4_gram3_checked box21998_4_gram20_checked

def box21998_4_gram0 : Tree 12 := .split 21 0x213032102153b13221303210215321303210b253215321303210215321303210b0932153853121303210 0 8 (114965608081730) box21998_4_gram1 box21998_4_gram2
private theorem box21998_4_gram0_checked : box21998_4_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_4_start = true :=
  Tree.checkToFrom_split_eq box21998_4_gram0_run box21998_4_gram0_left_eq box21998_4_gram0_right_eq box21998_4_gram1_checked box21998_4_gram2_checked

def box21998_4 : CoherenceTree 12 := .box box21998_4_gram0

theorem box21998_4_checked : box21998_4.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box21998_4_gram0)
    box21998_4_start_eq box21998_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
