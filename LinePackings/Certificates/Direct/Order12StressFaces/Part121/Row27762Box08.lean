module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27762 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27762_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27762Pattern row27762Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27762_8_start : Option (Grid 12) := box27762_8_startRows.map Grid.ofRows
private theorem box27762_8_start_eq : (some (angleStart row27762Pattern row27762Cuts (208221114021707, 208590549928640))) = box27762_8_start := by decide +kernel

private def box27762_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_8_start.bind (run row27762Orientation.signs 13 0x618787a19640213087baa9b5b1a575645263604275a143903280))).map Grid.toRows)
private def box27762_8_gram0_run0 : Option (Grid 12) := box27762_8_gram0_run0Rows.map Grid.ofRows
private theorem box27762_8_gram0_run0_eq : (box27762_8_start.bind (run row27762Orientation.signs 13 0x618787a19640213087baa9b5b1a575645263604275a143903280)) = box27762_8_gram0_run0 := by decide +kernel

private theorem box27762_8_gram0_run : box27762_8_start.bind (run row27762Orientation.signs 13 0x618787a19640213087baa9b5b1a575645263604275a143903280) = box27762_8_gram0_run0 :=
  box27762_8_gram0_run0_eq

private def box27762_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_8_gram0_run0 0 0 5 7 (-126761267470041) false).map Grid.toRows)
private def box27762_8_gram0_left : Option (Grid 12) := box27762_8_gram0_leftRows.map Grid.ofRows
private theorem box27762_8_gram0_left_eq : splitChild? row27762Orientation.signs box27762_8_gram0_run0 0 0 5 7 (-126761267470041) false = box27762_8_gram0_left := by decide +kernel

private def box27762_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_8_gram0_run0 0 0 5 7 (-126761267470041) true).map Grid.toRows)
private def box27762_8_gram0_right : Option (Grid 12) := box27762_8_gram0_rightRows.map Grid.ofRows
private theorem box27762_8_gram0_right_eq : splitChild? row27762Orientation.signs box27762_8_gram0_run0 0 0 5 7 (-126761267470041) true = box27762_8_gram0_right := by decide +kernel

private def box27762_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_8_gram0_left.bind (run row27762Orientation.signs 18 0x705252412130321032952194918298329240213092b532959574925392b752b797b5b275))).map Grid.toRows)
private def box27762_8_gram1_run0 : Option (Grid 12) := box27762_8_gram1_run0Rows.map Grid.ofRows
private theorem box27762_8_gram1_run0_eq : (box27762_8_gram0_left.bind (run row27762Orientation.signs 18 0x705252412130321032952194918298329240213092b532959574925392b752b797b5b275)) = box27762_8_gram1_run0 := by decide +kernel

private theorem box27762_8_gram1_run : box27762_8_gram0_left.bind (run row27762Orientation.signs 18 0x705252412130321032952194918298329240213092b532959574925392b752b797b5b275) = box27762_8_gram1_run0 :=
  box27762_8_gram1_run0_eq

def box27762_8_gram1 : Tree 12 := .close 18 0x705252412130321032952194918298329240213092b532959574925392b752b797b5b275
private theorem box27762_8_gram1_checked : box27762_8_gram1.checkToFrom row27762Orientation.signs (fun _ => false) box27762_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box27762_8_gram1_run (by decide +kernel)

private def box27762_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_8_gram0_right.bind (run row27762Orientation.signs 2 0x70949754))).map Grid.toRows)
private def box27762_8_gram2_run0 : Option (Grid 12) := box27762_8_gram2_run0Rows.map Grid.ofRows
private theorem box27762_8_gram2_run0_eq : (box27762_8_gram0_right.bind (run row27762Orientation.signs 2 0x70949754)) = box27762_8_gram2_run0 := by decide +kernel

private theorem box27762_8_gram2_run : box27762_8_gram0_right.bind (run row27762Orientation.signs 2 0x70949754) = box27762_8_gram2_run0 :=
  box27762_8_gram2_run0_eq

private def box27762_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_8_gram2_run0 0 0 6 7 (96270114503689) false).map Grid.toRows)
private def box27762_8_gram2_left : Option (Grid 12) := box27762_8_gram2_leftRows.map Grid.ofRows
private theorem box27762_8_gram2_left_eq : splitChild? row27762Orientation.signs box27762_8_gram2_run0 0 0 6 7 (96270114503689) false = box27762_8_gram2_left := by decide +kernel

private def box27762_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_8_gram2_run0 0 0 6 7 (96270114503689) true).map Grid.toRows)
private def box27762_8_gram2_right : Option (Grid 12) := box27762_8_gram2_rightRows.map Grid.ofRows
private theorem box27762_8_gram2_right_eq : splitChild? row27762Orientation.signs box27762_8_gram2_run0 0 0 6 7 (96270114503689) true = box27762_8_gram2_right := by decide +kernel

private def box27762_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_8_gram2_left.bind (run row27762Orientation.signs 2 0x92b7b276))).map Grid.toRows)
private def box27762_8_gram3_run0 : Option (Grid 12) := box27762_8_gram3_run0Rows.map Grid.ofRows
private theorem box27762_8_gram3_run0_eq : (box27762_8_gram2_left.bind (run row27762Orientation.signs 2 0x92b7b276)) = box27762_8_gram3_run0 := by decide +kernel

private theorem box27762_8_gram3_run : box27762_8_gram2_left.bind (run row27762Orientation.signs 2 0x92b7b276) = box27762_8_gram3_run0 :=
  box27762_8_gram3_run0_eq

private def box27762_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_8_gram3_run0 0 0 5 7 (-88301742794614) false).map Grid.toRows)
private def box27762_8_gram3_left : Option (Grid 12) := box27762_8_gram3_leftRows.map Grid.ofRows
private theorem box27762_8_gram3_left_eq : splitChild? row27762Orientation.signs box27762_8_gram3_run0 0 0 5 7 (-88301742794614) false = box27762_8_gram3_left := by decide +kernel

private def box27762_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_8_gram3_run0 0 0 5 7 (-88301742794614) true).map Grid.toRows)
private def box27762_8_gram3_right : Option (Grid 12) := box27762_8_gram3_rightRows.map Grid.ofRows
private theorem box27762_8_gram3_right_eq : splitChild? row27762Orientation.signs box27762_8_gram3_run0 0 0 5 7 (-88301742794614) true = box27762_8_gram3_right := by decide +kernel

private def box27762_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_8_gram3_left.bind (run row27762Orientation.signs 4 0xa287a475b1757154))).map Grid.toRows)
private def box27762_8_gram4_run0 : Option (Grid 12) := box27762_8_gram4_run0Rows.map Grid.ofRows
private theorem box27762_8_gram4_run0_eq : (box27762_8_gram3_left.bind (run row27762Orientation.signs 4 0xa287a475b1757154)) = box27762_8_gram4_run0 := by decide +kernel

private theorem box27762_8_gram4_run : box27762_8_gram3_left.bind (run row27762Orientation.signs 4 0xa287a475b1757154) = box27762_8_gram4_run0 :=
  box27762_8_gram4_run0_eq

private def box27762_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_8_gram4_run0 0 0 6 7 (61429137994073) false).map Grid.toRows)
private def box27762_8_gram4_left : Option (Grid 12) := box27762_8_gram4_leftRows.map Grid.ofRows
private theorem box27762_8_gram4_left_eq : splitChild? row27762Orientation.signs box27762_8_gram4_run0 0 0 6 7 (61429137994073) false = box27762_8_gram4_left := by decide +kernel

private def box27762_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_8_gram4_run0 0 0 6 7 (61429137994073) true).map Grid.toRows)
private def box27762_8_gram4_right : Option (Grid 12) := box27762_8_gram4_rightRows.map Grid.ofRows
private theorem box27762_8_gram4_right_eq : splitChild? row27762Orientation.signs box27762_8_gram4_run0 0 0 6 7 (61429137994073) true = box27762_8_gram4_right := by decide +kernel

private def box27762_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_8_gram4_left.bind (run row27762Orientation.signs 1 0xb762))).map Grid.toRows)
private def box27762_8_gram5_run0 : Option (Grid 12) := box27762_8_gram5_run0Rows.map Grid.ofRows
private theorem box27762_8_gram5_run0_eq : (box27762_8_gram4_left.bind (run row27762Orientation.signs 1 0xb762)) = box27762_8_gram5_run0 := by decide +kernel

private theorem box27762_8_gram5_run : box27762_8_gram4_left.bind (run row27762Orientation.signs 1 0xb762) = box27762_8_gram5_run0 :=
  box27762_8_gram5_run0_eq

def box27762_8_gram5 : Tree 12 := .close 1 0xb762
private theorem box27762_8_gram5_checked : box27762_8_gram5.checkToFrom row27762Orientation.signs (fun _ => false) box27762_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27762_8_gram5_run (by decide +kernel)

private def box27762_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_8_gram4_right.bind (run row27762Orientation.signs 25 0xa9b2a982a942a9329832ba71b271a27142519231a3212130321091b721b7b1a2a2712130321021b7b1626187b27652766175))).map Grid.toRows)
private def box27762_8_gram6_run0 : Option (Grid 12) := box27762_8_gram6_run0Rows.map Grid.ofRows
private theorem box27762_8_gram6_run0_eq : (box27762_8_gram4_right.bind (run row27762Orientation.signs 25 0xa9b2a982a942a9329832ba71b271a27142519231a3212130321091b721b7b1a2a2712130321021b7b1626187b27652766175)) = box27762_8_gram6_run0 := by decide +kernel

private theorem box27762_8_gram6_run : box27762_8_gram4_right.bind (run row27762Orientation.signs 25 0xa9b2a982a942a9329832ba71b271a27142519231a3212130321091b721b7b1a2a2712130321021b7b1626187b27652766175) = box27762_8_gram6_run0 :=
  box27762_8_gram6_run0_eq

def box27762_8_gram6 : Tree 12 := .close 25 0xa9b2a982a942a9329832ba71b271a27142519231a3212130321091b721b7b1a2a2712130321021b7b1626187b27652766175
private theorem box27762_8_gram6_checked : box27762_8_gram6.checkToFrom row27762Orientation.signs (fun _ => false) box27762_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27762_8_gram6_run (by decide +kernel)

def box27762_8_gram4 : Tree 12 := .split 4 0xa287a475b1757154 6 7 (61429137994073) box27762_8_gram5 box27762_8_gram6
private theorem box27762_8_gram4_checked : box27762_8_gram4.checkToFrom row27762Orientation.signs (fun _ => false) box27762_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27762_8_gram4_run box27762_8_gram4_left_eq box27762_8_gram4_right_eq box27762_8_gram5_checked box27762_8_gram6_checked

private def box27762_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_8_gram3_right.bind (run row27762Orientation.signs 17 0x20944092904292312130321021b791757154b16275a192b797b571a5a17561759754))).map Grid.toRows)
private def box27762_8_gram7_run0 : Option (Grid 12) := box27762_8_gram7_run0Rows.map Grid.ofRows
private theorem box27762_8_gram7_run0_eq : (box27762_8_gram3_right.bind (run row27762Orientation.signs 17 0x20944092904292312130321021b791757154b16275a192b797b571a5a17561759754)) = box27762_8_gram7_run0 := by decide +kernel

private theorem box27762_8_gram7_run : box27762_8_gram3_right.bind (run row27762Orientation.signs 17 0x20944092904292312130321021b791757154b16275a192b797b571a5a17561759754) = box27762_8_gram7_run0 :=
  box27762_8_gram7_run0_eq

def box27762_8_gram7 : Tree 12 := .close 17 0x20944092904292312130321021b791757154b16275a192b797b571a5a17561759754
private theorem box27762_8_gram7_checked : box27762_8_gram7.checkToFrom row27762Orientation.signs (fun _ => false) box27762_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27762_8_gram7_run (by decide +kernel)

def box27762_8_gram3 : Tree 12 := .split 2 0x92b7b276 5 7 (-88301742794614) box27762_8_gram4 box27762_8_gram7
private theorem box27762_8_gram3_checked : box27762_8_gram3.checkToFrom row27762Orientation.signs (fun _ => false) box27762_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27762_8_gram3_run box27762_8_gram3_left_eq box27762_8_gram3_right_eq box27762_8_gram4_checked box27762_8_gram7_checked

private def box27762_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_8_gram2_right.bind (run row27762Orientation.signs 32 0x431040b9b49797b64382b072964096b797b68476b2767094976460727681964096b797b661a5709497646072964096b77094976460727681a6719640618761a57094a674976460727062))).map Grid.toRows)
private def box27762_8_gram8_run0 : Option (Grid 12) := box27762_8_gram8_run0Rows.map Grid.ofRows
private theorem box27762_8_gram8_run0_eq : (box27762_8_gram2_right.bind (run row27762Orientation.signs 32 0x431040b9b49797b64382b072964096b797b68476b2767094976460727681964096b797b661a5709497646072964096b77094976460727681a6719640618761a57094a674976460727062)) = box27762_8_gram8_run0 := by decide +kernel

private def box27762_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_8_gram8_run0.bind (run row27762Orientation.signs 5 0x431040b9b49797b64382))).map Grid.toRows)
private def box27762_8_gram8_run32 : Option (Grid 12) := box27762_8_gram8_run32Rows.map Grid.ofRows
private theorem box27762_8_gram8_run32_eq : (box27762_8_gram8_run0.bind (run row27762Orientation.signs 5 0x431040b9b49797b64382)) = box27762_8_gram8_run32 := by decide +kernel

private theorem box27762_8_gram8_run : box27762_8_gram2_right.bind (run row27762Orientation.signs 37 0x431040b9b49797b64382b072964096b797b68476b2767094976460727681964096b797b661a5709497646072964096b77094976460727681a6719640618761a57094a674976460727062) = box27762_8_gram8_run32 :=
  run_from_eq row27762Orientation.signs 32 5 0x431040b9b49797b64382b072964096b797b68476b2767094976460727681964096b797b661a5709497646072964096b77094976460727681a6719640618761a57094a674976460727062 box27762_8_gram8_run0_eq (box27762_8_gram8_run32_eq)

def box27762_8_gram8 : Tree 12 := .close 37 0x431040b9b49797b64382b072964096b797b68476b2767094976460727681964096b797b661a5709497646072964096b77094976460727681a6719640618761a57094a674976460727062
private theorem box27762_8_gram8_checked : box27762_8_gram8.checkToFrom row27762Orientation.signs (fun _ => false) box27762_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box27762_8_gram8_run (by decide +kernel)

def box27762_8_gram2 : Tree 12 := .split 2 0x70949754 6 7 (96270114503689) box27762_8_gram3 box27762_8_gram8
private theorem box27762_8_gram2_checked : box27762_8_gram2.checkToFrom row27762Orientation.signs (fun _ => false) box27762_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27762_8_gram2_run box27762_8_gram2_left_eq box27762_8_gram2_right_eq box27762_8_gram3_checked box27762_8_gram8_checked

def box27762_8_gram0 : Tree 12 := .split 13 0x618787a19640213087baa9b5b1a575645263604275a143903280 5 7 (-126761267470041) box27762_8_gram1 box27762_8_gram2
private theorem box27762_8_gram0_checked : box27762_8_gram0.checkToFrom row27762Orientation.signs (fun _ => false) box27762_8_start = true :=
  Tree.checkToFrom_split_eq box27762_8_gram0_run box27762_8_gram0_left_eq box27762_8_gram0_right_eq box27762_8_gram1_checked box27762_8_gram2_checked

def box27762_8 : CoherenceTree 12 := .box box27762_8_gram0

theorem box27762_8_checked : box27762_8.withAngles row27762Pattern row27762Orientation.signs row27762Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27762Pattern) (s := row27762Orientation.signs) (cuts := row27762Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27762_8_gram0)
    box27762_8_start_eq box27762_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
