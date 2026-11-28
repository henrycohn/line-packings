module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27762 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27762_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27762Pattern row27762Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27762_6_start : Option (Grid 12) := box27762_6_startRows.map Grid.ofRows
private theorem box27762_6_start_eq : (some (angleStart row27762Pattern row27762Cuts (207482242207841, 207851678114774))) = box27762_6_start := by decide +kernel

private def box27762_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_6_start.bind (run row27762Orientation.signs 10 0xb09332809640a287b1a5b3955263604287a17681))).map Grid.toRows)
private def box27762_6_gram0_run0 : Option (Grid 12) := box27762_6_gram0_run0Rows.map Grid.ofRows
private theorem box27762_6_gram0_run0_eq : (box27762_6_start.bind (run row27762Orientation.signs 10 0xb09332809640a287b1a5b3955263604287a17681)) = box27762_6_gram0_run0 := by decide +kernel

private theorem box27762_6_gram0_run : box27762_6_start.bind (run row27762Orientation.signs 10 0xb09332809640a287b1a5b3955263604287a17681) = box27762_6_gram0_run0 :=
  box27762_6_gram0_run0_eq

private def box27762_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_6_gram0_run0 0 0 5 7 (-126913955578579) false).map Grid.toRows)
private def box27762_6_gram0_left : Option (Grid 12) := box27762_6_gram0_leftRows.map Grid.ofRows
private theorem box27762_6_gram0_left_eq : splitChild? row27762Orientation.signs box27762_6_gram0_run0 0 0 5 7 (-126913955578579) false = box27762_6_gram0_left := by decide +kernel

private def box27762_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_6_gram0_run0 0 0 5 7 (-126913955578579) true).map Grid.toRows)
private def box27762_6_gram0_right : Option (Grid 12) := box27762_6_gram0_rightRows.map Grid.ofRows
private theorem box27762_6_gram0_right_eq : splitChild? row27762Orientation.signs box27762_6_gram0_run0 0 0 5 7 (-126913955578579) true = box27762_6_gram0_right := by decide +kernel

private def box27762_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_6_gram0_left.bind (run row27762Orientation.signs 8 0x5142527142515241213032b5b2755274))).map Grid.toRows)
private def box27762_6_gram1_run0 : Option (Grid 12) := box27762_6_gram1_run0Rows.map Grid.ofRows
private theorem box27762_6_gram1_run0_eq : (box27762_6_gram0_left.bind (run row27762Orientation.signs 8 0x5142527142515241213032b5b2755274)) = box27762_6_gram1_run0 := by decide +kernel

private theorem box27762_6_gram1_run : box27762_6_gram0_left.bind (run row27762Orientation.signs 8 0x5142527142515241213032b5b2755274) = box27762_6_gram1_run0 :=
  box27762_6_gram1_run0_eq

def box27762_6_gram1 : Tree 12 := .close 8 0x5142527142515241213032b5b2755274
private theorem box27762_6_gram1_checked : box27762_6_gram1.checkToFrom row27762Orientation.signs (fun _ => false) box27762_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box27762_6_gram1_run (by decide +kernel)

private def box27762_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_6_gram0_right.bind (run row27762Orientation.signs 2 0x70949754))).map Grid.toRows)
private def box27762_6_gram2_run0 : Option (Grid 12) := box27762_6_gram2_run0Rows.map Grid.ofRows
private theorem box27762_6_gram2_run0_eq : (box27762_6_gram0_right.bind (run row27762Orientation.signs 2 0x70949754)) = box27762_6_gram2_run0 := by decide +kernel

private theorem box27762_6_gram2_run : box27762_6_gram0_right.bind (run row27762Orientation.signs 2 0x70949754) = box27762_6_gram2_run0 :=
  box27762_6_gram2_run0_eq

private def box27762_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_6_gram2_run0 0 0 6 7 (97413822210476) false).map Grid.toRows)
private def box27762_6_gram2_left : Option (Grid 12) := box27762_6_gram2_leftRows.map Grid.ofRows
private theorem box27762_6_gram2_left_eq : splitChild? row27762Orientation.signs box27762_6_gram2_run0 0 0 6 7 (97413822210476) false = box27762_6_gram2_left := by decide +kernel

private def box27762_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_6_gram2_run0 0 0 6 7 (97413822210476) true).map Grid.toRows)
private def box27762_6_gram2_right : Option (Grid 12) := box27762_6_gram2_rightRows.map Grid.ofRows
private theorem box27762_6_gram2_right_eq : splitChild? row27762Orientation.signs box27762_6_gram2_run0 0 0 6 7 (97413822210476) true = box27762_6_gram2_right := by decide +kernel

private def box27762_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_6_gram2_left.bind (run row27762Orientation.signs 1 0xb276))).map Grid.toRows)
private def box27762_6_gram3_run0 : Option (Grid 12) := box27762_6_gram3_run0Rows.map Grid.ofRows
private theorem box27762_6_gram3_run0_eq : (box27762_6_gram2_left.bind (run row27762Orientation.signs 1 0xb276)) = box27762_6_gram3_run0 := by decide +kernel

private theorem box27762_6_gram3_run : box27762_6_gram2_left.bind (run row27762Orientation.signs 1 0xb276) = box27762_6_gram3_run0 :=
  box27762_6_gram3_run0_eq

private def box27762_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_6_gram3_run0 0 0 5 7 (-87608609857981) false).map Grid.toRows)
private def box27762_6_gram3_left : Option (Grid 12) := box27762_6_gram3_leftRows.map Grid.ofRows
private theorem box27762_6_gram3_left_eq : splitChild? row27762Orientation.signs box27762_6_gram3_run0 0 0 5 7 (-87608609857981) false = box27762_6_gram3_left := by decide +kernel

private def box27762_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_6_gram3_run0 0 0 5 7 (-87608609857981) true).map Grid.toRows)
private def box27762_6_gram3_right : Option (Grid 12) := box27762_6_gram3_rightRows.map Grid.ofRows
private theorem box27762_6_gram3_right_eq : splitChild? row27762Orientation.signs box27762_6_gram3_run0 0 0 5 7 (-87608609857981) true = box27762_6_gram3_right := by decide +kernel

private def box27762_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_6_gram3_left.bind (run row27762Orientation.signs 19 0x312021b732b5b27552b3b1a2b162a271213032106187218787a12130321052b72187b1757154))).map Grid.toRows)
private def box27762_6_gram4_run0 : Option (Grid 12) := box27762_6_gram4_run0Rows.map Grid.ofRows
private theorem box27762_6_gram4_run0_eq : (box27762_6_gram3_left.bind (run row27762Orientation.signs 19 0x312021b732b5b27552b3b1a2b162a271213032106187218787a12130321052b72187b1757154)) = box27762_6_gram4_run0 := by decide +kernel

private theorem box27762_6_gram4_run : box27762_6_gram3_left.bind (run row27762Orientation.signs 19 0x312021b732b5b27552b3b1a2b162a271213032106187218787a12130321052b72187b1757154) = box27762_6_gram4_run0 :=
  box27762_6_gram4_run0_eq

def box27762_6_gram4 : Tree 12 := .close 19 0x312021b732b5b27552b3b1a2b162a271213032106187218787a12130321052b72187b1757154
private theorem box27762_6_gram4_checked : box27762_6_gram4.checkToFrom row27762Orientation.signs (fun _ => false) box27762_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27762_6_gram4_run (by decide +kernel)

private def box27762_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_6_gram3_right.bind (run row27762Orientation.signs 18 0x9520521050b9b0a9a09552942194a974957450b3b072a07292b797b5a475917570949754))).map Grid.toRows)
private def box27762_6_gram5_run0 : Option (Grid 12) := box27762_6_gram5_run0Rows.map Grid.ofRows
private theorem box27762_6_gram5_run0_eq : (box27762_6_gram3_right.bind (run row27762Orientation.signs 18 0x9520521050b9b0a9a09552942194a974957450b3b072a07292b797b5a475917570949754)) = box27762_6_gram5_run0 := by decide +kernel

private theorem box27762_6_gram5_run : box27762_6_gram3_right.bind (run row27762Orientation.signs 18 0x9520521050b9b0a9a09552942194a974957450b3b072a07292b797b5a475917570949754) = box27762_6_gram5_run0 :=
  box27762_6_gram5_run0_eq

def box27762_6_gram5 : Tree 12 := .close 18 0x9520521050b9b0a9a09552942194a974957450b3b072a07292b797b5a475917570949754
private theorem box27762_6_gram5_checked : box27762_6_gram5.checkToFrom row27762Orientation.signs (fun _ => false) box27762_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27762_6_gram5_run (by decide +kernel)

def box27762_6_gram3 : Tree 12 := .split 1 0xb276 5 7 (-87608609857981) box27762_6_gram4 box27762_6_gram5
private theorem box27762_6_gram3_checked : box27762_6_gram3.checkToFrom row27762Orientation.signs (fun _ => false) box27762_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27762_6_gram3_run box27762_6_gram3_left_eq box27762_6_gram3_right_eq box27762_6_gram4_checked box27762_6_gram5_checked

private def box27762_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_6_gram2_right.bind (run row27762Orientation.signs 32 0xb076b0957065759450b3b053b07260727062b2a150612130321076b996b797b661a57094976460727681a67121609640213096b797b661a5b1657094976460727681a671964096b7618761a57094a67497646072))).map Grid.toRows)
private def box27762_6_gram6_run0 : Option (Grid 12) := box27762_6_gram6_run0Rows.map Grid.ofRows
private theorem box27762_6_gram6_run0_eq : (box27762_6_gram2_right.bind (run row27762Orientation.signs 32 0xb076b0957065759450b3b053b07260727062b2a150612130321076b996b797b661a57094976460727681a67121609640213096b797b661a5b1657094976460727681a671964096b7618761a57094a67497646072)) = box27762_6_gram6_run0 := by decide +kernel

private def box27762_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_6_gram6_run0.bind (run row27762Orientation.signs 10 0xb076b0957065759450b3b053b07260727062b2a1))).map Grid.toRows)
private def box27762_6_gram6_run32 : Option (Grid 12) := box27762_6_gram6_run32Rows.map Grid.ofRows
private theorem box27762_6_gram6_run32_eq : (box27762_6_gram6_run0.bind (run row27762Orientation.signs 10 0xb076b0957065759450b3b053b07260727062b2a1)) = box27762_6_gram6_run32 := by decide +kernel

private theorem box27762_6_gram6_run : box27762_6_gram2_right.bind (run row27762Orientation.signs 42 0xb076b0957065759450b3b053b07260727062b2a150612130321076b996b797b661a57094976460727681a67121609640213096b797b661a5b1657094976460727681a671964096b7618761a57094a67497646072) = box27762_6_gram6_run32 :=
  run_from_eq row27762Orientation.signs 32 10 0xb076b0957065759450b3b053b07260727062b2a150612130321076b996b797b661a57094976460727681a67121609640213096b797b661a5b1657094976460727681a671964096b7618761a57094a67497646072 box27762_6_gram6_run0_eq (box27762_6_gram6_run32_eq)

def box27762_6_gram6 : Tree 12 := .close 42 0xb076b0957065759450b3b053b07260727062b2a150612130321076b996b797b661a57094976460727681a67121609640213096b797b661a5b1657094976460727681a671964096b7618761a57094a67497646072
private theorem box27762_6_gram6_checked : box27762_6_gram6.checkToFrom row27762Orientation.signs (fun _ => false) box27762_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27762_6_gram6_run (by decide +kernel)

def box27762_6_gram2 : Tree 12 := .split 2 0x70949754 6 7 (97413822210476) box27762_6_gram3 box27762_6_gram6
private theorem box27762_6_gram2_checked : box27762_6_gram2.checkToFrom row27762Orientation.signs (fun _ => false) box27762_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27762_6_gram2_run box27762_6_gram2_left_eq box27762_6_gram2_right_eq box27762_6_gram3_checked box27762_6_gram6_checked

def box27762_6_gram0 : Tree 12 := .split 10 0xb09332809640a287b1a5b3955263604287a17681 5 7 (-126913955578579) box27762_6_gram1 box27762_6_gram2
private theorem box27762_6_gram0_checked : box27762_6_gram0.checkToFrom row27762Orientation.signs (fun _ => false) box27762_6_start = true :=
  Tree.checkToFrom_split_eq box27762_6_gram0_run box27762_6_gram0_left_eq box27762_6_gram0_right_eq box27762_6_gram1_checked box27762_6_gram2_checked

def box27762_6 : CoherenceTree 12 := .box box27762_6_gram0

theorem box27762_6_checked : box27762_6.withAngles row27762Pattern row27762Orientation.signs row27762Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27762Pattern) (s := row27762Orientation.signs) (cuts := row27762Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27762_6_gram0)
    box27762_6_start_eq box27762_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
