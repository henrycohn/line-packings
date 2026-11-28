module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box10678_6_start : Option (Grid 12) := box10678_6_startRows.map Grid.ofRows
private theorem box10678_6_start_eq : (some (angleStart row10678Pattern row10678Cuts (206373934487043, 206743370393976))) = box10678_6_start := by decide +kernel

private def box10678_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_6_start.bind (run row10678Orientation.signs 8 0x213032102130321074ba908343912130))).map Grid.toRows)
private def box10678_6_gram0_run0 : Option (Grid 12) := box10678_6_gram0_run0Rows.map Grid.ofRows
private theorem box10678_6_gram0_run0_eq : (box10678_6_start.bind (run row10678Orientation.signs 8 0x213032102130321074ba908343912130)) = box10678_6_gram0_run0 := by decide +kernel

private theorem box10678_6_gram0_run : box10678_6_start.bind (run row10678Orientation.signs 8 0x213032102130321074ba908343912130) = box10678_6_gram0_run0 :=
  box10678_6_gram0_run0_eq

private def box10678_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_6_gram0_run0 0 0 4 7 (-98352620757527) false).map Grid.toRows)
private def box10678_6_gram0_left : Option (Grid 12) := box10678_6_gram0_leftRows.map Grid.ofRows
private theorem box10678_6_gram0_left_eq : splitChild? row10678Orientation.signs box10678_6_gram0_run0 0 0 4 7 (-98352620757527) false = box10678_6_gram0_left := by decide +kernel

private def box10678_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_6_gram0_run0 0 0 4 7 (-98352620757527) true).map Grid.toRows)
private def box10678_6_gram0_right : Option (Grid 12) := box10678_6_gram0_rightRows.map Grid.ofRows
private theorem box10678_6_gram0_right_eq : splitChild? row10678Orientation.signs box10678_6_gram0_run0 0 0 4 7 (-98352620757527) true = box10678_6_gram0_right := by decide +kernel

private def box10678_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_6_gram0_left.bind (run row10678Orientation.signs 32 0xb064b0546052504242b1b2514251b0415041403164b9b4a75487518742b5b985b87575b465b451b4b9a4b1a49574b174a174b0748754a1937083814374ba43b7b4a775b4a97474bab4a7978474bab4a78794))).map Grid.toRows)
private def box10678_6_gram1_run0 : Option (Grid 12) := box10678_6_gram1_run0Rows.map Grid.ofRows
private theorem box10678_6_gram1_run0_eq : (box10678_6_gram0_left.bind (run row10678Orientation.signs 32 0xb064b0546052504242b1b2514251b0415041403164b9b4a75487518742b5b985b87575b465b451b4b9a4b1a49574b174a174b0748754a1937083814374ba43b7b4a775b4a97474bab4a7978474bab4a78794)) = box10678_6_gram1_run0 := by decide +kernel

private def box10678_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_6_gram1_run0.bind (run row10678Orientation.signs 9 0xb064b0546052504242b1b2514251b0415041))).map Grid.toRows)
private def box10678_6_gram1_run32 : Option (Grid 12) := box10678_6_gram1_run32Rows.map Grid.ofRows
private theorem box10678_6_gram1_run32_eq : (box10678_6_gram1_run0.bind (run row10678Orientation.signs 9 0xb064b0546052504242b1b2514251b0415041)) = box10678_6_gram1_run32 := by decide +kernel

private theorem box10678_6_gram1_run : box10678_6_gram0_left.bind (run row10678Orientation.signs 41 0xb064b0546052504242b1b2514251b0415041403164b9b4a75487518742b5b985b87575b465b451b4b9a4b1a49574b174a174b0748754a1937083814374ba43b7b4a775b4a97474bab4a7978474bab4a78794) = box10678_6_gram1_run32 :=
  run_from_eq row10678Orientation.signs 32 9 0xb064b0546052504242b1b2514251b0415041403164b9b4a75487518742b5b985b87575b465b451b4b9a4b1a49574b174a174b0748754a1937083814374ba43b7b4a775b4a97474bab4a7978474bab4a78794 box10678_6_gram1_run0_eq (box10678_6_gram1_run32_eq)

def box10678_6_gram1 : Tree 12 := .close 41 0xb064b0546052504242b1b2514251b0415041403164b9b4a75487518742b5b985b87575b465b451b4b9a4b1a49574b174a174b0748754a1937083814374ba43b7b4a775b4a97474bab4a7978474bab4a78794
private theorem box10678_6_gram1_checked : box10678_6_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_6_gram1_run (by decide +kernel)

private def box10678_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_6_gram0_right.bind (run row10678Orientation.signs 4 0x4310403143104031))).map Grid.toRows)
private def box10678_6_gram2_run0 : Option (Grid 12) := box10678_6_gram2_run0Rows.map Grid.ofRows
private theorem box10678_6_gram2_run0_eq : (box10678_6_gram0_right.bind (run row10678Orientation.signs 4 0x4310403143104031)) = box10678_6_gram2_run0 := by decide +kernel

private theorem box10678_6_gram2_run : box10678_6_gram0_right.bind (run row10678Orientation.signs 4 0x4310403143104031) = box10678_6_gram2_run0 :=
  box10678_6_gram2_run0_eq

private def box10678_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_6_gram2_run0 0 0 3 4 (92638124808566) false).map Grid.toRows)
private def box10678_6_gram2_left : Option (Grid 12) := box10678_6_gram2_leftRows.map Grid.ofRows
private theorem box10678_6_gram2_left_eq : splitChild? row10678Orientation.signs box10678_6_gram2_run0 0 0 3 4 (92638124808566) false = box10678_6_gram2_left := by decide +kernel

private def box10678_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_6_gram2_run0 0 0 3 4 (92638124808566) true).map Grid.toRows)
private def box10678_6_gram2_right : Option (Grid 12) := box10678_6_gram2_rightRows.map Grid.ofRows
private theorem box10678_6_gram2_right_eq : splitChild? row10678Orientation.signs box10678_6_gram2_run0 0 0 3 4 (92638124808566) true = box10678_6_gram2_right := by decide +kernel

private def box10678_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_6_gram2_left.bind (run row10678Orientation.signs 7 0x75ba5183a5439084814340315384))).map Grid.toRows)
private def box10678_6_gram3_run0 : Option (Grid 12) := box10678_6_gram3_run0Rows.map Grid.ofRows
private theorem box10678_6_gram3_run0_eq : (box10678_6_gram2_left.bind (run row10678Orientation.signs 7 0x75ba5183a5439084814340315384)) = box10678_6_gram3_run0 := by decide +kernel

private theorem box10678_6_gram3_run : box10678_6_gram2_left.bind (run row10678Orientation.signs 7 0x75ba5183a5439084814340315384) = box10678_6_gram3_run0 :=
  box10678_6_gram3_run0_eq

private def box10678_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_6_gram3_run0 0 0 4 7 (-59749611115154) false).map Grid.toRows)
private def box10678_6_gram3_left : Option (Grid 12) := box10678_6_gram3_leftRows.map Grid.ofRows
private theorem box10678_6_gram3_left_eq : splitChild? row10678Orientation.signs box10678_6_gram3_run0 0 0 4 7 (-59749611115154) false = box10678_6_gram3_left := by decide +kernel

private def box10678_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_6_gram3_run0 0 0 4 7 (-59749611115154) true).map Grid.toRows)
private def box10678_6_gram3_right : Option (Grid 12) := box10678_6_gram3_rightRows.map Grid.ofRows
private theorem box10678_6_gram3_right_eq : splitChild? row10678Orientation.signs box10678_6_gram3_run0 0 0 4 7 (-59749611115154) true = box10678_6_gram3_right := by decide +kernel

private def box10678_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_6_gram3_left.bind (run row10678Orientation.signs 11 0x705470435043403143b7b35453415374517475b4b4a7))).map Grid.toRows)
private def box10678_6_gram4_run0 : Option (Grid 12) := box10678_6_gram4_run0Rows.map Grid.ofRows
private theorem box10678_6_gram4_run0_eq : (box10678_6_gram3_left.bind (run row10678Orientation.signs 11 0x705470435043403143b7b35453415374517475b4b4a7)) = box10678_6_gram4_run0 := by decide +kernel

private theorem box10678_6_gram4_run : box10678_6_gram3_left.bind (run row10678Orientation.signs 11 0x705470435043403143b7b35453415374517475b4b4a7) = box10678_6_gram4_run0 :=
  box10678_6_gram4_run0_eq

def box10678_6_gram4 : Tree 12 := .close 11 0x705470435043403143b7b35453415374517475b4b4a7
private theorem box10678_6_gram4_checked : box10678_6_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box10678_6_gram4_run (by decide +kernel)

private def box10678_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_6_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043))).map Grid.toRows)
private def box10678_6_gram5_run0 : Option (Grid 12) := box10678_6_gram5_run0Rows.map Grid.ofRows
private theorem box10678_6_gram5_run0_eq : (box10678_6_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043)) = box10678_6_gram5_run0 := by decide +kernel

private theorem box10678_6_gram5_run : box10678_6_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043) = box10678_6_gram5_run0 :=
  box10678_6_gram5_run0_eq

def box10678_6_gram5 : Tree 12 := .close 3 0x907397437043
private theorem box10678_6_gram5_checked : box10678_6_gram5.checkToFrom row10678Orientation.signs (fun _ => false) box10678_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box10678_6_gram5_run (by decide +kernel)

def box10678_6_gram3 : Tree 12 := .split 7 0x75ba5183a5439084814340315384 4 7 (-59749611115154) box10678_6_gram4 box10678_6_gram5
private theorem box10678_6_gram3_checked : box10678_6_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box10678_6_gram3_run box10678_6_gram3_left_eq box10678_6_gram3_right_eq box10678_6_gram4_checked box10678_6_gram5_checked

private def box10678_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_6_gram2_right.bind (run row10678Orientation.signs 32 0x9062923160b4b0a4938491849084b0747054814380434031431075baa5b7b4a74031a5407430431075ba50847093a04380434031a540431090845084a0438043a041403143109384a1838143403143104031))).map Grid.toRows)
private def box10678_6_gram6_run0 : Option (Grid 12) := box10678_6_gram6_run0Rows.map Grid.ofRows
private theorem box10678_6_gram6_run0_eq : (box10678_6_gram2_right.bind (run row10678Orientation.signs 32 0x9062923160b4b0a4938491849084b0747054814380434031431075baa5b7b4a74031a5407430431075ba50847093a04380434031a540431090845084a0438043a041403143109384a1838143403143104031)) = box10678_6_gram6_run0 := by decide +kernel

private def box10678_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_6_gram6_run0.bind (run row10678Orientation.signs 9 0x9062923160b4b0a4938491849084b0747054))).map Grid.toRows)
private def box10678_6_gram6_run32 : Option (Grid 12) := box10678_6_gram6_run32Rows.map Grid.ofRows
private theorem box10678_6_gram6_run32_eq : (box10678_6_gram6_run0.bind (run row10678Orientation.signs 9 0x9062923160b4b0a4938491849084b0747054)) = box10678_6_gram6_run32 := by decide +kernel

private theorem box10678_6_gram6_run : box10678_6_gram2_right.bind (run row10678Orientation.signs 41 0x9062923160b4b0a4938491849084b0747054814380434031431075baa5b7b4a74031a5407430431075ba50847093a04380434031a540431090845084a0438043a041403143109384a1838143403143104031) = box10678_6_gram6_run32 :=
  run_from_eq row10678Orientation.signs 32 9 0x9062923160b4b0a4938491849084b0747054814380434031431075baa5b7b4a74031a5407430431075ba50847093a04380434031a540431090845084a0438043a041403143109384a1838143403143104031 box10678_6_gram6_run0_eq (box10678_6_gram6_run32_eq)

def box10678_6_gram6 : Tree 12 := .close 41 0x9062923160b4b0a4938491849084b0747054814380434031431075baa5b7b4a74031a5407430431075ba50847093a04380434031a540431090845084a0438043a041403143109384a1838143403143104031
private theorem box10678_6_gram6_checked : box10678_6_gram6.checkToFrom row10678Orientation.signs (fun _ => false) box10678_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box10678_6_gram6_run (by decide +kernel)

def box10678_6_gram2 : Tree 12 := .split 4 0x4310403143104031 3 4 (92638124808566) box10678_6_gram3 box10678_6_gram6
private theorem box10678_6_gram2_checked : box10678_6_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_6_gram2_run box10678_6_gram2_left_eq box10678_6_gram2_right_eq box10678_6_gram3_checked box10678_6_gram6_checked

def box10678_6_gram0 : Tree 12 := .split 8 0x213032102130321074ba908343912130 4 7 (-98352620757527) box10678_6_gram1 box10678_6_gram2
private theorem box10678_6_gram0_checked : box10678_6_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_6_start = true :=
  Tree.checkToFrom_split_eq box10678_6_gram0_run box10678_6_gram0_left_eq box10678_6_gram0_right_eq box10678_6_gram1_checked box10678_6_gram2_checked

def box10678_6 : CoherenceTree 12 := .box box10678_6_gram0

theorem box10678_6_checked : box10678_6.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10678_6_gram0)
    box10678_6_start_eq box10678_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
