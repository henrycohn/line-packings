module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27762 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27762_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27762Pattern row27762Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27762_5_start : Option (Grid 12) := box27762_5_startRows.map Grid.ofRows
private theorem box27762_5_start_eq : (some (angleStart row27762Pattern row27762Cuts (207112806300908, 207482242207841))) = box27762_5_start := by decide +kernel

private def box27762_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_5_start.bind (run row27762Orientation.signs 11 0x213032809640a2876187b3955263604287a175a14390))).map Grid.toRows)
private def box27762_5_gram0_run0 : Option (Grid 12) := box27762_5_gram0_run0Rows.map Grid.ofRows
private theorem box27762_5_gram0_run0_eq : (box27762_5_start.bind (run row27762Orientation.signs 11 0x213032809640a2876187b3955263604287a175a14390)) = box27762_5_gram0_run0 := by decide +kernel

private theorem box27762_5_gram0_run : box27762_5_start.bind (run row27762Orientation.signs 11 0x213032809640a2876187b3955263604287a175a14390) = box27762_5_gram0_run0 :=
  box27762_5_gram0_run0_eq

private def box27762_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_5_gram0_run0 0 0 5 7 (-126982558150672) false).map Grid.toRows)
private def box27762_5_gram0_left : Option (Grid 12) := box27762_5_gram0_leftRows.map Grid.ofRows
private theorem box27762_5_gram0_left_eq : splitChild? row27762Orientation.signs box27762_5_gram0_run0 0 0 5 7 (-126982558150672) false = box27762_5_gram0_left := by decide +kernel

private def box27762_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_5_gram0_run0 0 0 5 7 (-126982558150672) true).map Grid.toRows)
private def box27762_5_gram0_right : Option (Grid 12) := box27762_5_gram0_rightRows.map Grid.ofRows
private theorem box27762_5_gram0_right_eq : splitChild? row27762Orientation.signs box27762_5_gram0_run0 0 0 5 7 (-126982558150672) true = box27762_5_gram0_right := by decide +kernel

private def box27762_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_5_gram0_left.bind (run row27762Orientation.signs 10 0x84328421432121304320847632b5b27552747654))).map Grid.toRows)
private def box27762_5_gram1_run0 : Option (Grid 12) := box27762_5_gram1_run0Rows.map Grid.ofRows
private theorem box27762_5_gram1_run0_eq : (box27762_5_gram0_left.bind (run row27762Orientation.signs 10 0x84328421432121304320847632b5b27552747654)) = box27762_5_gram1_run0 := by decide +kernel

private theorem box27762_5_gram1_run : box27762_5_gram0_left.bind (run row27762Orientation.signs 10 0x84328421432121304320847632b5b27552747654) = box27762_5_gram1_run0 :=
  box27762_5_gram1_run0_eq

def box27762_5_gram1 : Tree 12 := .close 10 0x84328421432121304320847632b5b27552747654
private theorem box27762_5_gram1_checked : box27762_5_gram1.checkToFrom row27762Orientation.signs (fun _ => false) box27762_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box27762_5_gram1_run (by decide +kernel)

private def box27762_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_5_gram0_right.bind (run row27762Orientation.signs 2 0x70949754))).map Grid.toRows)
private def box27762_5_gram2_run0 : Option (Grid 12) := box27762_5_gram2_run0Rows.map Grid.ofRows
private theorem box27762_5_gram2_run0_eq : (box27762_5_gram0_right.bind (run row27762Orientation.signs 2 0x70949754)) = box27762_5_gram2_run0 := by decide +kernel

private theorem box27762_5_gram2_run : box27762_5_gram0_right.bind (run row27762Orientation.signs 2 0x70949754) = box27762_5_gram2_run0 :=
  box27762_5_gram2_run0_eq

private def box27762_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_5_gram2_run0 0 0 6 7 (97937870873310) false).map Grid.toRows)
private def box27762_5_gram2_left : Option (Grid 12) := box27762_5_gram2_leftRows.map Grid.ofRows
private theorem box27762_5_gram2_left_eq : splitChild? row27762Orientation.signs box27762_5_gram2_run0 0 0 6 7 (97937870873310) false = box27762_5_gram2_left := by decide +kernel

private def box27762_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_5_gram2_run0 0 0 6 7 (97937870873310) true).map Grid.toRows)
private def box27762_5_gram2_right : Option (Grid 12) := box27762_5_gram2_rightRows.map Grid.ofRows
private theorem box27762_5_gram2_right_eq : splitChild? row27762Orientation.signs box27762_5_gram2_run0 0 0 6 7 (97937870873310) true = box27762_5_gram2_right := by decide +kernel

private def box27762_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_5_gram2_left.bind (run row27762Orientation.signs 1 0xb276))).map Grid.toRows)
private def box27762_5_gram3_run0 : Option (Grid 12) := box27762_5_gram3_run0Rows.map Grid.ofRows
private theorem box27762_5_gram3_run0_eq : (box27762_5_gram2_left.bind (run row27762Orientation.signs 1 0xb276)) = box27762_5_gram3_run0 := by decide +kernel

private theorem box27762_5_gram3_run : box27762_5_gram2_left.bind (run row27762Orientation.signs 1 0xb276) = box27762_5_gram3_run0 :=
  box27762_5_gram3_run0_eq

private def box27762_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_5_gram3_run0 0 0 5 7 (-87260183285011) false).map Grid.toRows)
private def box27762_5_gram3_left : Option (Grid 12) := box27762_5_gram3_leftRows.map Grid.ofRows
private theorem box27762_5_gram3_left_eq : splitChild? row27762Orientation.signs box27762_5_gram3_run0 0 0 5 7 (-87260183285011) false = box27762_5_gram3_left := by decide +kernel

private def box27762_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_5_gram3_run0 0 0 5 7 (-87260183285011) true).map Grid.toRows)
private def box27762_5_gram3_right : Option (Grid 12) := box27762_5_gram3_rightRows.map Grid.ofRows
private theorem box27762_5_gram3_right_eq : splitChild? row27762Orientation.signs box27762_5_gram3_run0 0 0 5 7 (-87260183285011) true = box27762_5_gram3_right := by decide +kernel

private def box27762_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_5_gram3_left.bind (run row27762Orientation.signs 13 0x312021b732b552b3b1a2b162a2712130321052b72187b1757154))).map Grid.toRows)
private def box27762_5_gram4_run0 : Option (Grid 12) := box27762_5_gram4_run0Rows.map Grid.ofRows
private theorem box27762_5_gram4_run0_eq : (box27762_5_gram3_left.bind (run row27762Orientation.signs 13 0x312021b732b552b3b1a2b162a2712130321052b72187b1757154)) = box27762_5_gram4_run0 := by decide +kernel

private theorem box27762_5_gram4_run : box27762_5_gram3_left.bind (run row27762Orientation.signs 13 0x312021b732b552b3b1a2b162a2712130321052b72187b1757154) = box27762_5_gram4_run0 :=
  box27762_5_gram4_run0_eq

def box27762_5_gram4 : Tree 12 := .close 13 0x312021b732b552b3b1a2b162a2712130321052b72187b1757154
private theorem box27762_5_gram4_checked : box27762_5_gram4.checkToFrom row27762Orientation.signs (fun _ => false) box27762_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27762_5_gram4_run (by decide +kernel)

private def box27762_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_5_gram3_right.bind (run row27762Orientation.signs 10 0x2054529342909240321092b7218797b597547154))).map Grid.toRows)
private def box27762_5_gram5_run0 : Option (Grid 12) := box27762_5_gram5_run0Rows.map Grid.ofRows
private theorem box27762_5_gram5_run0_eq : (box27762_5_gram3_right.bind (run row27762Orientation.signs 10 0x2054529342909240321092b7218797b597547154)) = box27762_5_gram5_run0 := by decide +kernel

private theorem box27762_5_gram5_run : box27762_5_gram3_right.bind (run row27762Orientation.signs 10 0x2054529342909240321092b7218797b597547154) = box27762_5_gram5_run0 :=
  box27762_5_gram5_run0_eq

def box27762_5_gram5 : Tree 12 := .close 10 0x2054529342909240321092b7218797b597547154
private theorem box27762_5_gram5_checked : box27762_5_gram5.checkToFrom row27762Orientation.signs (fun _ => false) box27762_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27762_5_gram5_run (by decide +kernel)

def box27762_5_gram3 : Tree 12 := .split 1 0xb276 5 7 (-87260183285011) box27762_5_gram4 box27762_5_gram5
private theorem box27762_5_gram3_checked : box27762_5_gram3.checkToFrom row27762Orientation.signs (fun _ => false) box27762_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27762_5_gram3_run box27762_5_gram3_left_eq box27762_5_gram3_right_eq box27762_5_gram4_checked box27762_5_gram5_checked

private def box27762_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_5_gram2_right.bind (run row27762Orientation.signs 25 0x7690976076b996b797b6976460727681964096b797b661a57094976460727681a6719640618761a57094a674976460727062))).map Grid.toRows)
private def box27762_5_gram6_run0 : Option (Grid 12) := box27762_5_gram6_run0Rows.map Grid.ofRows
private theorem box27762_5_gram6_run0_eq : (box27762_5_gram2_right.bind (run row27762Orientation.signs 25 0x7690976076b996b797b6976460727681964096b797b661a57094976460727681a6719640618761a57094a674976460727062)) = box27762_5_gram6_run0 := by decide +kernel

private theorem box27762_5_gram6_run : box27762_5_gram2_right.bind (run row27762Orientation.signs 25 0x7690976076b996b797b6976460727681964096b797b661a57094976460727681a6719640618761a57094a674976460727062) = box27762_5_gram6_run0 :=
  box27762_5_gram6_run0_eq

def box27762_5_gram6 : Tree 12 := .close 25 0x7690976076b996b797b6976460727681964096b797b661a57094976460727681a6719640618761a57094a674976460727062
private theorem box27762_5_gram6_checked : box27762_5_gram6.checkToFrom row27762Orientation.signs (fun _ => false) box27762_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27762_5_gram6_run (by decide +kernel)

def box27762_5_gram2 : Tree 12 := .split 2 0x70949754 6 7 (97937870873310) box27762_5_gram3 box27762_5_gram6
private theorem box27762_5_gram2_checked : box27762_5_gram2.checkToFrom row27762Orientation.signs (fun _ => false) box27762_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27762_5_gram2_run box27762_5_gram2_left_eq box27762_5_gram2_right_eq box27762_5_gram3_checked box27762_5_gram6_checked

def box27762_5_gram0 : Tree 12 := .split 11 0x213032809640a2876187b3955263604287a175a14390 5 7 (-126982558150672) box27762_5_gram1 box27762_5_gram2
private theorem box27762_5_gram0_checked : box27762_5_gram0.checkToFrom row27762Orientation.signs (fun _ => false) box27762_5_start = true :=
  Tree.checkToFrom_split_eq box27762_5_gram0_run box27762_5_gram0_left_eq box27762_5_gram0_right_eq box27762_5_gram1_checked box27762_5_gram2_checked

def box27762_5 : CoherenceTree 12 := .box box27762_5_gram0

theorem box27762_5_checked : box27762_5.withAngles row27762Pattern row27762Orientation.signs row27762Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27762Pattern) (s := row27762Orientation.signs) (cuts := row27762Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27762_5_gram0)
    box27762_5_start_eq box27762_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
