module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23634 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23634_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23634Pattern row23634Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box23634_11_start : Option (Grid 12) := box23634_11_startRows.map Grid.ofRows
private theorem box23634_11_start_eq : (some (angleStart row23634Pattern row23634Cuts (208959985835573, 209329421742506))) = box23634_11_start := by decide +kernel

private def box23634_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_start.bind (run row23634Orientation.signs 12 0x21303210213032109753b3827382b6816481735121606420))).map Grid.toRows)
private def box23634_11_gram0_run0 : Option (Grid 12) := box23634_11_gram0_run0Rows.map Grid.ofRows
private theorem box23634_11_gram0_run0_eq : (box23634_11_start.bind (run row23634Orientation.signs 12 0x21303210213032109753b3827382b6816481735121606420)) = box23634_11_gram0_run0 := by decide +kernel

private theorem box23634_11_gram0_run : box23634_11_start.bind (run row23634Orientation.signs 12 0x21303210213032109753b3827382b6816481735121606420) = box23634_11_gram0_run0 :=
  box23634_11_gram0_run0_eq

private def box23634_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram0_run0 0 0 3 10 (119053892000608) false).map Grid.toRows)
private def box23634_11_gram0_left : Option (Grid 12) := box23634_11_gram0_leftRows.map Grid.ofRows
private theorem box23634_11_gram0_left_eq : splitChild? row23634Orientation.signs box23634_11_gram0_run0 0 0 3 10 (119053892000608) false = box23634_11_gram0_left := by decide +kernel

private def box23634_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram0_run0 0 0 3 10 (119053892000608) true).map Grid.toRows)
private def box23634_11_gram0_right : Option (Grid 12) := box23634_11_gram0_rightRows.map Grid.ofRows
private theorem box23634_11_gram0_right_eq : splitChild? row23634Orientation.signs box23634_11_gram0_run0 0 0 3 10 (119053892000608) true = box23634_11_gram0_right := by decide +kernel

private def box23634_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram0_left.bind (run row23634Orientation.signs 8 0x3210b2a7b287a24384322130321043ba))).map Grid.toRows)
private def box23634_11_gram1_run0 : Option (Grid 12) := box23634_11_gram1_run0Rows.map Grid.ofRows
private theorem box23634_11_gram1_run0_eq : (box23634_11_gram0_left.bind (run row23634Orientation.signs 8 0x3210b2a7b287a24384322130321043ba)) = box23634_11_gram1_run0 := by decide +kernel

private theorem box23634_11_gram1_run : box23634_11_gram0_left.bind (run row23634Orientation.signs 8 0x3210b2a7b287a24384322130321043ba) = box23634_11_gram1_run0 :=
  box23634_11_gram1_run0_eq

private def box23634_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram1_run0 0 0 3 11 (-115631508811022) false).map Grid.toRows)
private def box23634_11_gram1_left : Option (Grid 12) := box23634_11_gram1_leftRows.map Grid.ofRows
private theorem box23634_11_gram1_left_eq : splitChild? row23634Orientation.signs box23634_11_gram1_run0 0 0 3 11 (-115631508811022) false = box23634_11_gram1_left := by decide +kernel

private def box23634_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram1_run0 0 0 3 11 (-115631508811022) true).map Grid.toRows)
private def box23634_11_gram1_right : Option (Grid 12) := box23634_11_gram1_rightRows.map Grid.ofRows
private theorem box23634_11_gram1_right_eq : splitChild? row23634Orientation.signs box23634_11_gram1_run0 0 0 3 11 (-115631508811022) true = box23634_11_gram1_right := by decide +kernel

private def box23634_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram1_left.bind (run row23634Orientation.signs 8 0x61522130b3a473a443ba63b8a1b4b132))).map Grid.toRows)
private def box23634_11_gram2_run0 : Option (Grid 12) := box23634_11_gram2_run0Rows.map Grid.ofRows
private theorem box23634_11_gram2_run0_eq : (box23634_11_gram1_left.bind (run row23634Orientation.signs 8 0x61522130b3a473a443ba63b8a1b4b132)) = box23634_11_gram2_run0 := by decide +kernel

private theorem box23634_11_gram2_run : box23634_11_gram1_left.bind (run row23634Orientation.signs 8 0x61522130b3a473a443ba63b8a1b4b132) = box23634_11_gram2_run0 :=
  box23634_11_gram2_run0_eq

private def box23634_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram2_run0 0 0 3 10 (76077998998150) false).map Grid.toRows)
private def box23634_11_gram2_left : Option (Grid 12) := box23634_11_gram2_leftRows.map Grid.ofRows
private theorem box23634_11_gram2_left_eq : splitChild? row23634Orientation.signs box23634_11_gram2_run0 0 0 3 10 (76077998998150) false = box23634_11_gram2_left := by decide +kernel

private def box23634_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram2_run0 0 0 3 10 (76077998998150) true).map Grid.toRows)
private def box23634_11_gram2_right : Option (Grid 12) := box23634_11_gram2_rightRows.map Grid.ofRows
private theorem box23634_11_gram2_right_eq : splitChild? row23634Orientation.signs box23634_11_gram2_run0 0 0 3 10 (76077998998150) true = box23634_11_gram2_right := by decide +kernel

private def box23634_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram2_left.bind (run row23634Orientation.signs 3 0x32a773a4a243))).map Grid.toRows)
private def box23634_11_gram3_run0 : Option (Grid 12) := box23634_11_gram3_run0Rows.map Grid.ofRows
private theorem box23634_11_gram3_run0_eq : (box23634_11_gram2_left.bind (run row23634Orientation.signs 3 0x32a773a4a243)) = box23634_11_gram3_run0 := by decide +kernel

private theorem box23634_11_gram3_run : box23634_11_gram2_left.bind (run row23634Orientation.signs 3 0x32a773a4a243) = box23634_11_gram3_run0 :=
  box23634_11_gram3_run0_eq

def box23634_11_gram3 : Tree 12 := .close 3 0x32a773a4a243
private theorem box23634_11_gram3_checked : box23634_11_gram3.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box23634_11_gram3_run (by decide +kernel)

private def box23634_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram2_right.bind (run row23634Orientation.signs 20 0x80bab0a9a0b6b0a6a0b4b0a4a6b3a893a693b983b683b0839863a0436352803253718061a0313210))).map Grid.toRows)
private def box23634_11_gram4_run0 : Option (Grid 12) := box23634_11_gram4_run0Rows.map Grid.ofRows
private theorem box23634_11_gram4_run0_eq : (box23634_11_gram2_right.bind (run row23634Orientation.signs 20 0x80bab0a9a0b6b0a6a0b4b0a4a6b3a893a693b983b683b0839863a0436352803253718061a0313210)) = box23634_11_gram4_run0 := by decide +kernel

private theorem box23634_11_gram4_run : box23634_11_gram2_right.bind (run row23634Orientation.signs 20 0x80bab0a9a0b6b0a6a0b4b0a4a6b3a893a693b983b683b0839863a0436352803253718061a0313210) = box23634_11_gram4_run0 :=
  box23634_11_gram4_run0_eq

def box23634_11_gram4 : Tree 12 := .close 20 0x80bab0a9a0b6b0a6a0b4b0a4a6b3a893a693b983b683b0839863a0436352803253718061a0313210
private theorem box23634_11_gram4_checked : box23634_11_gram4.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box23634_11_gram4_run (by decide +kernel)

def box23634_11_gram2 : Tree 12 := .split 8 0x61522130b3a473a443ba63b8a1b4b132 3 10 (76077998998150) box23634_11_gram3 box23634_11_gram4
private theorem box23634_11_gram2_checked : box23634_11_gram2.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box23634_11_gram2_run box23634_11_gram2_left_eq box23634_11_gram2_right_eq box23634_11_gram3_checked box23634_11_gram4_checked

private def box23634_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram1_right.bind (run row23634Orientation.signs 26 0x82baa2b8b2a8b2a7a2b3a8939863a8b2a3b26352537173ba32bab2a773a4a874a2b387b284b2a3b243b2a83243bab2a7a2b3a3b2))).map Grid.toRows)
private def box23634_11_gram5_run0 : Option (Grid 12) := box23634_11_gram5_run0Rows.map Grid.ofRows
private theorem box23634_11_gram5_run0_eq : (box23634_11_gram1_right.bind (run row23634Orientation.signs 26 0x82baa2b8b2a8b2a7a2b3a8939863a8b2a3b26352537173ba32bab2a773a4a874a2b387b284b2a3b243b2a83243bab2a7a2b3a3b2)) = box23634_11_gram5_run0 := by decide +kernel

private theorem box23634_11_gram5_run : box23634_11_gram1_right.bind (run row23634Orientation.signs 26 0x82baa2b8b2a8b2a7a2b3a8939863a8b2a3b26352537173ba32bab2a773a4a874a2b387b284b2a3b243b2a83243bab2a7a2b3a3b2) = box23634_11_gram5_run0 :=
  box23634_11_gram5_run0_eq

def box23634_11_gram5 : Tree 12 := .close 26 0x82baa2b8b2a8b2a7a2b3a8939863a8b2a3b26352537173ba32bab2a773a4a874a2b387b284b2a3b243b2a83243bab2a7a2b3a3b2
private theorem box23634_11_gram5_checked : box23634_11_gram5.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box23634_11_gram5_run (by decide +kernel)

def box23634_11_gram1 : Tree 12 := .split 8 0x3210b2a7b287a24384322130321043ba 3 11 (-115631508811022) box23634_11_gram2 box23634_11_gram5
private theorem box23634_11_gram1_checked : box23634_11_gram1.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box23634_11_gram1_run box23634_11_gram1_left_eq box23634_11_gram1_right_eq box23634_11_gram2_checked box23634_11_gram5_checked

private def box23634_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram0_right.bind (run row23634Orientation.signs 18 0x6352b58132102160213032106152605250219460216021303210b2876052502121303210))).map Grid.toRows)
private def box23634_11_gram6_run0 : Option (Grid 12) := box23634_11_gram6_run0Rows.map Grid.ofRows
private theorem box23634_11_gram6_run0_eq : (box23634_11_gram0_right.bind (run row23634Orientation.signs 18 0x6352b58132102160213032106152605250219460216021303210b2876052502121303210)) = box23634_11_gram6_run0 := by decide +kernel

private theorem box23634_11_gram6_run : box23634_11_gram0_right.bind (run row23634Orientation.signs 18 0x6352b58132102160213032106152605250219460216021303210b2876052502121303210) = box23634_11_gram6_run0 :=
  box23634_11_gram6_run0_eq

private def box23634_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram6_run0 0 0 3 11 (-128805043111744) false).map Grid.toRows)
private def box23634_11_gram6_left : Option (Grid 12) := box23634_11_gram6_leftRows.map Grid.ofRows
private theorem box23634_11_gram6_left_eq : splitChild? row23634Orientation.signs box23634_11_gram6_run0 0 0 3 11 (-128805043111744) false = box23634_11_gram6_left := by decide +kernel

private def box23634_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram6_run0 0 0 3 11 (-128805043111744) true).map Grid.toRows)
private def box23634_11_gram6_right : Option (Grid 12) := box23634_11_gram6_rightRows.map Grid.ofRows
private theorem box23634_11_gram6_right_eq : splitChild? row23634Orientation.signs box23634_11_gram6_run0 0 0 3 11 (-128805043111744) true = box23634_11_gram6_right := by decide +kernel

private def box23634_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram6_left.bind (run row23634Orientation.signs 4 0x63b8a5b7b132b531))).map Grid.toRows)
private def box23634_11_gram7_run0 : Option (Grid 12) := box23634_11_gram7_run0Rows.map Grid.ofRows
private theorem box23634_11_gram7_run0_eq : (box23634_11_gram6_left.bind (run row23634Orientation.signs 4 0x63b8a5b7b132b531)) = box23634_11_gram7_run0 := by decide +kernel

private theorem box23634_11_gram7_run : box23634_11_gram6_left.bind (run row23634Orientation.signs 4 0x63b8a5b7b132b531) = box23634_11_gram7_run0 :=
  box23634_11_gram7_run0_eq

private def box23634_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram7_run0 0 0 3 10 (164191656871557) false).map Grid.toRows)
private def box23634_11_gram7_left : Option (Grid 12) := box23634_11_gram7_leftRows.map Grid.ofRows
private theorem box23634_11_gram7_left_eq : splitChild? row23634Orientation.signs box23634_11_gram7_run0 0 0 3 10 (164191656871557) false = box23634_11_gram7_left := by decide +kernel

private def box23634_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram7_run0 0 0 3 10 (164191656871557) true).map Grid.toRows)
private def box23634_11_gram7_right : Option (Grid 12) := box23634_11_gram7_rightRows.map Grid.ofRows
private theorem box23634_11_gram7_right_eq : splitChild? row23634Orientation.signs box23634_11_gram7_run0 0 0 3 10 (164191656871557) true = box23634_11_gram7_right := by decide +kernel

private def box23634_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram7_left.bind (run row23634Orientation.signs 18 0x816585ba61baa6b9b6a8b5a7a1b6b9a5a893a593b983b6839863b53263b8a596b3a4a693))).map Grid.toRows)
private def box23634_11_gram8_run0 : Option (Grid 12) := box23634_11_gram8_run0Rows.map Grid.ofRows
private theorem box23634_11_gram8_run0_eq : (box23634_11_gram7_left.bind (run row23634Orientation.signs 18 0x816585ba61baa6b9b6a8b5a7a1b6b9a5a893a593b983b6839863b53263b8a596b3a4a693)) = box23634_11_gram8_run0 := by decide +kernel

private theorem box23634_11_gram8_run : box23634_11_gram7_left.bind (run row23634Orientation.signs 18 0x816585ba61baa6b9b6a8b5a7a1b6b9a5a893a593b983b6839863b53263b8a596b3a4a693) = box23634_11_gram8_run0 :=
  box23634_11_gram8_run0_eq

def box23634_11_gram8 : Tree 12 := .close 18 0x816585ba61baa6b9b6a8b5a7a1b6b9a5a893a593b983b6839863b53263b8a596b3a4a693
private theorem box23634_11_gram8_checked : box23634_11_gram8.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box23634_11_gram8_run (by decide +kernel)

private def box23634_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram7_right.bind (run row23634Orientation.signs 11 0x6251216061bab6a8b1a4a1b3a893a693b6839863a832))).map Grid.toRows)
private def box23634_11_gram9_run0 : Option (Grid 12) := box23634_11_gram9_run0Rows.map Grid.ofRows
private theorem box23634_11_gram9_run0_eq : (box23634_11_gram7_right.bind (run row23634Orientation.signs 11 0x6251216061bab6a8b1a4a1b3a893a693b6839863a832)) = box23634_11_gram9_run0 := by decide +kernel

private theorem box23634_11_gram9_run : box23634_11_gram7_right.bind (run row23634Orientation.signs 11 0x6251216061bab6a8b1a4a1b3a893a693b6839863a832) = box23634_11_gram9_run0 :=
  box23634_11_gram9_run0_eq

def box23634_11_gram9 : Tree 12 := .close 11 0x6251216061bab6a8b1a4a1b3a893a693b6839863a832
private theorem box23634_11_gram9_checked : box23634_11_gram9.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box23634_11_gram9_run (by decide +kernel)

def box23634_11_gram7 : Tree 12 := .split 4 0x63b8a5b7b132b531 3 10 (164191656871557) box23634_11_gram8 box23634_11_gram9
private theorem box23634_11_gram7_checked : box23634_11_gram7.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box23634_11_gram7_run box23634_11_gram7_left_eq box23634_11_gram7_right_eq box23634_11_gram8_checked box23634_11_gram9_checked

private def box23634_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram6_right.bind (run row23634Orientation.signs 8 0x97a494a797a494a797a4a5b794a7b532))).map Grid.toRows)
private def box23634_11_gram10_run0 : Option (Grid 12) := box23634_11_gram10_run0Rows.map Grid.ofRows
private theorem box23634_11_gram10_run0_eq : (box23634_11_gram6_right.bind (run row23634Orientation.signs 8 0x97a494a797a494a797a4a5b794a7b532)) = box23634_11_gram10_run0 := by decide +kernel

private theorem box23634_11_gram10_run : box23634_11_gram6_right.bind (run row23634Orientation.signs 8 0x97a494a797a494a797a4a5b794a7b532) = box23634_11_gram10_run0 :=
  box23634_11_gram10_run0_eq

private def box23634_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram10_run0 0 0 3 10 (164191656871557) false).map Grid.toRows)
private def box23634_11_gram10_left : Option (Grid 12) := box23634_11_gram10_leftRows.map Grid.ofRows
private theorem box23634_11_gram10_left_eq : splitChild? row23634Orientation.signs box23634_11_gram10_run0 0 0 3 10 (164191656871557) false = box23634_11_gram10_left := by decide +kernel

private def box23634_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram10_run0 0 0 3 10 (164191656871557) true).map Grid.toRows)
private def box23634_11_gram10_right : Option (Grid 12) := box23634_11_gram10_rightRows.map Grid.ofRows
private theorem box23634_11_gram10_right_eq : splitChild? row23634Orientation.signs box23634_11_gram10_run0 0 0 3 10 (164191656871557) true = box23634_11_gram10_right := by decide +kernel

private def box23634_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram10_left.bind (run row23634Orientation.signs 2 0xa596a693))).map Grid.toRows)
private def box23634_11_gram11_run0 : Option (Grid 12) := box23634_11_gram11_run0Rows.map Grid.ofRows
private theorem box23634_11_gram11_run0_eq : (box23634_11_gram10_left.bind (run row23634Orientation.signs 2 0xa596a693)) = box23634_11_gram11_run0 := by decide +kernel

private theorem box23634_11_gram11_run : box23634_11_gram10_left.bind (run row23634Orientation.signs 2 0xa596a693) = box23634_11_gram11_run0 :=
  box23634_11_gram11_run0_eq

private def box23634_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram11_run0 0 0 3 11 (-88542853796363) false).map Grid.toRows)
private def box23634_11_gram11_left : Option (Grid 12) := box23634_11_gram11_leftRows.map Grid.ofRows
private theorem box23634_11_gram11_left_eq : splitChild? row23634Orientation.signs box23634_11_gram11_run0 0 0 3 11 (-88542853796363) false = box23634_11_gram11_left := by decide +kernel

private def box23634_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_11_gram11_run0 0 0 3 11 (-88542853796363) true).map Grid.toRows)
private def box23634_11_gram11_right : Option (Grid 12) := box23634_11_gram11_rightRows.map Grid.ofRows
private theorem box23634_11_gram11_right_eq : splitChild? row23634Orientation.signs box23634_11_gram11_run0 0 0 3 11 (-88542853796363) true = box23634_11_gram11_right := by decide +kernel

private def box23634_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram11_left.bind (run row23634Orientation.signs 14 0xb6a8a896a6b3b6a3a893a693b683986363a9a6b3b68363a9a6b3b683))).map Grid.toRows)
private def box23634_11_gram12_run0 : Option (Grid 12) := box23634_11_gram12_run0Rows.map Grid.ofRows
private theorem box23634_11_gram12_run0_eq : (box23634_11_gram11_left.bind (run row23634Orientation.signs 14 0xb6a8a896a6b3b6a3a893a693b683986363a9a6b3b68363a9a6b3b683)) = box23634_11_gram12_run0 := by decide +kernel

private theorem box23634_11_gram12_run : box23634_11_gram11_left.bind (run row23634Orientation.signs 14 0xb6a8a896a6b3b6a3a893a693b683986363a9a6b3b68363a9a6b3b683) = box23634_11_gram12_run0 :=
  box23634_11_gram12_run0_eq

def box23634_11_gram12 : Tree 12 := .close 14 0xb6a8a896a6b3b6a3a893a693b683986363a9a6b3b68363a9a6b3b683
private theorem box23634_11_gram12_checked : box23634_11_gram12.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box23634_11_gram12_run (by decide +kernel)

private def box23634_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram11_right.bind (run row23634Orientation.signs 15 0xba54b5a354a3a593543153a9a596a5b3a6936352b53243ba53a9a5b3b532))).map Grid.toRows)
private def box23634_11_gram13_run0 : Option (Grid 12) := box23634_11_gram13_run0Rows.map Grid.ofRows
private theorem box23634_11_gram13_run0_eq : (box23634_11_gram11_right.bind (run row23634Orientation.signs 15 0xba54b5a354a3a593543153a9a596a5b3a6936352b53243ba53a9a5b3b532)) = box23634_11_gram13_run0 := by decide +kernel

private theorem box23634_11_gram13_run : box23634_11_gram11_right.bind (run row23634Orientation.signs 15 0xba54b5a354a3a593543153a9a596a5b3a6936352b53243ba53a9a5b3b532) = box23634_11_gram13_run0 :=
  box23634_11_gram13_run0_eq

def box23634_11_gram13 : Tree 12 := .close 15 0xba54b5a354a3a593543153a9a596a5b3a6936352b53243ba53a9a5b3b532
private theorem box23634_11_gram13_checked : box23634_11_gram13.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box23634_11_gram13_run (by decide +kernel)

def box23634_11_gram11 : Tree 12 := .split 2 0xa596a693 3 11 (-88542853796363) box23634_11_gram12 box23634_11_gram13
private theorem box23634_11_gram11_checked : box23634_11_gram11.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box23634_11_gram11_run box23634_11_gram11_left_eq box23634_11_gram11_right_eq box23634_11_gram12_checked box23634_11_gram13_checked

private def box23634_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram10_right.bind (run row23634Orientation.signs 32 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b9839863975363428532753253718561a5416490549094606420321043a9b9a794a7739597a4b974a1936042a832406164909460216094a7917597a497535062615260427532406164909460642094a77395b9a497a44061649094a7975373ba))).map Grid.toRows)
private def box23634_11_gram14_run0 : Option (Grid 12) := box23634_11_gram14_run0Rows.map Grid.ofRows
private theorem box23634_11_gram14_run0_eq : (box23634_11_gram10_right.bind (run row23634Orientation.signs 32 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b9839863975363428532753253718561a5416490549094606420321043a9b9a794a7739597a4b974a1936042a832406164909460216094a7917597a497535062615260427532406164909460642094a77395b9a497a44061649094a7975373ba)) = box23634_11_gram14_run0 := by decide +kernel

private def box23634_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_11_gram14_run0.bind (run row23634Orientation.signs 27 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b9839863975363428532753253718561a5416490549094606420321043a9b9a7))).map Grid.toRows)
private def box23634_11_gram14_run32 : Option (Grid 12) := box23634_11_gram14_run32Rows.map Grid.ofRows
private theorem box23634_11_gram14_run32_eq : (box23634_11_gram14_run0.bind (run row23634Orientation.signs 27 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b9839863975363428532753253718561a5416490549094606420321043a9b9a7)) = box23634_11_gram14_run32 := by decide +kernel

private theorem box23634_11_gram14_run : box23634_11_gram10_right.bind (run row23634Orientation.signs 59 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b9839863975363428532753253718561a5416490549094606420321043a9b9a794a7739597a4b974a1936042a832406164909460216094a7917597a497535062615260427532406164909460642094a77395b9a497a44061649094a7975373ba) = box23634_11_gram14_run32 :=
  run_from_eq row23634Orientation.signs 32 27 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b9839863975363428532753253718561a5416490549094606420321043a9b9a794a7739597a4b974a1936042a832406164909460216094a7917597a497535062615260427532406164909460642094a77395b9a497a44061649094a7975373ba box23634_11_gram14_run0_eq (box23634_11_gram14_run32_eq)

def box23634_11_gram14 : Tree 12 := .close 59 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b9839863975363428532753253718561a5416490549094606420321043a9b9a794a7739597a4b974a1936042a832406164909460216094a7917597a497535062615260427532406164909460642094a77395b9a497a44061649094a7975373ba
private theorem box23634_11_gram14_checked : box23634_11_gram14.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box23634_11_gram14_run (by decide +kernel)

def box23634_11_gram10 : Tree 12 := .split 8 0x97a494a797a494a797a4a5b794a7b532 3 10 (164191656871557) box23634_11_gram11 box23634_11_gram14
private theorem box23634_11_gram10_checked : box23634_11_gram10.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box23634_11_gram10_run box23634_11_gram10_left_eq box23634_11_gram10_right_eq box23634_11_gram11_checked box23634_11_gram14_checked

def box23634_11_gram6 : Tree 12 := .split 18 0x6352b58132102160213032106152605250219460216021303210b2876052502121303210 3 11 (-128805043111744) box23634_11_gram7 box23634_11_gram10
private theorem box23634_11_gram6_checked : box23634_11_gram6.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box23634_11_gram6_run box23634_11_gram6_left_eq box23634_11_gram6_right_eq box23634_11_gram7_checked box23634_11_gram10_checked

def box23634_11_gram0 : Tree 12 := .split 12 0x21303210213032109753b3827382b6816481735121606420 3 10 (119053892000608) box23634_11_gram1 box23634_11_gram6
private theorem box23634_11_gram0_checked : box23634_11_gram0.checkToFrom row23634Orientation.signs (fun _ => false) box23634_11_start = true :=
  Tree.checkToFrom_split_eq box23634_11_gram0_run box23634_11_gram0_left_eq box23634_11_gram0_right_eq box23634_11_gram1_checked box23634_11_gram6_checked

def box23634_11 : CoherenceTree 12 := .box box23634_11_gram0

theorem box23634_11_checked : box23634_11.withAngles row23634Pattern row23634Orientation.signs row23634Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23634Pattern) (s := row23634Orientation.signs) (cuts := row23634Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23634_11_gram0)
    box23634_11_start_eq box23634_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
