module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23634 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23634_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23634Pattern row23634Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box23634_12_start : Option (Grid 12) := box23634_12_startRows.map Grid.ofRows
private theorem box23634_12_start_eq : (some (angleStart row23634Pattern row23634Cuts (209329421742506, 209698857649439))) = box23634_12_start := by decide +kernel

private def box23634_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_start.bind (run row23634Orientation.signs 20 0x2160605250212130321021303210213032102165b38273826152b681648173512160213064203210))).map Grid.toRows)
private def box23634_12_gram0_run0 : Option (Grid 12) := box23634_12_gram0_run0Rows.map Grid.ofRows
private theorem box23634_12_gram0_run0_eq : (box23634_12_start.bind (run row23634Orientation.signs 20 0x2160605250212130321021303210213032102165b38273826152b681648173512160213064203210)) = box23634_12_gram0_run0 := by decide +kernel

private theorem box23634_12_gram0_run : box23634_12_start.bind (run row23634Orientation.signs 20 0x2160605250212130321021303210213032102165b38273826152b681648173512160213064203210) = box23634_12_gram0_run0 :=
  box23634_12_gram0_run0_eq

private def box23634_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram0_run0 0 0 3 10 (119787614801520) false).map Grid.toRows)
private def box23634_12_gram0_left : Option (Grid 12) := box23634_12_gram0_leftRows.map Grid.ofRows
private theorem box23634_12_gram0_left_eq : splitChild? row23634Orientation.signs box23634_12_gram0_run0 0 0 3 10 (119787614801520) false = box23634_12_gram0_left := by decide +kernel

private def box23634_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram0_run0 0 0 3 10 (119787614801520) true).map Grid.toRows)
private def box23634_12_gram0_right : Option (Grid 12) := box23634_12_gram0_rightRows.map Grid.ofRows
private theorem box23634_12_gram0_right_eq : splitChild? row23634Orientation.signs box23634_12_gram0_run0 0 0 3 10 (119787614801520) true = box23634_12_gram0_right := by decide +kernel

private def box23634_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram0_left.bind (run row23634Orientation.signs 2 0x8432b287))).map Grid.toRows)
private def box23634_12_gram1_run0 : Option (Grid 12) := box23634_12_gram1_run0Rows.map Grid.ofRows
private theorem box23634_12_gram1_run0_eq : (box23634_12_gram0_left.bind (run row23634Orientation.signs 2 0x8432b287)) = box23634_12_gram1_run0 := by decide +kernel

private theorem box23634_12_gram1_run : box23634_12_gram0_left.bind (run row23634Orientation.signs 2 0x8432b287) = box23634_12_gram1_run0 :=
  box23634_12_gram1_run0_eq

private def box23634_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram1_run0 0 0 3 11 (-116325624216898) false).map Grid.toRows)
private def box23634_12_gram1_left : Option (Grid 12) := box23634_12_gram1_leftRows.map Grid.ofRows
private theorem box23634_12_gram1_left_eq : splitChild? row23634Orientation.signs box23634_12_gram1_run0 0 0 3 11 (-116325624216898) false = box23634_12_gram1_left := by decide +kernel

private def box23634_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram1_run0 0 0 3 11 (-116325624216898) true).map Grid.toRows)
private def box23634_12_gram1_right : Option (Grid 12) := box23634_12_gram1_rightRows.map Grid.ofRows
private theorem box23634_12_gram1_right_eq : splitChild? row23634Orientation.signs box23634_12_gram1_run0 0 0 3 11 (-116325624216898) true = box23634_12_gram1_right := by decide +kernel

private def box23634_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram1_left.bind (run row23634Orientation.signs 32 0xa1b473a4b683a37263526152b13253712130321043bab2a7b3a473a4216021303210a243a372605250312160213032106052537173a4503143baa372537173a4a24343ba63b8b083))).map Grid.toRows)
private def box23634_12_gram2_run0 : Option (Grid 12) := box23634_12_gram2_run0Rows.map Grid.ofRows
private theorem box23634_12_gram2_run0_eq : (box23634_12_gram1_left.bind (run row23634Orientation.signs 32 0xa1b473a4b683a37263526152b13253712130321043bab2a7b3a473a4216021303210a243a372605250312160213032106052537173a4503143baa372537173a4a24343ba63b8b083)) = box23634_12_gram2_run0 := by decide +kernel

private def box23634_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram2_run0.bind (run row23634Orientation.signs 4 0xa1b473a4b683a372))).map Grid.toRows)
private def box23634_12_gram2_run32 : Option (Grid 12) := box23634_12_gram2_run32Rows.map Grid.ofRows
private theorem box23634_12_gram2_run32_eq : (box23634_12_gram2_run0.bind (run row23634Orientation.signs 4 0xa1b473a4b683a372)) = box23634_12_gram2_run32 := by decide +kernel

private theorem box23634_12_gram2_run : box23634_12_gram1_left.bind (run row23634Orientation.signs 36 0xa1b473a4b683a37263526152b13253712130321043bab2a7b3a473a4216021303210a243a372605250312160213032106052537173a4503143baa372537173a4a24343ba63b8b083) = box23634_12_gram2_run32 :=
  run_from_eq row23634Orientation.signs 32 4 0xa1b473a4b683a37263526152b13253712130321043bab2a7b3a473a4216021303210a243a372605250312160213032106052537173a4503143baa372537173a4a24343ba63b8b083 box23634_12_gram2_run0_eq (box23634_12_gram2_run32_eq)

private def box23634_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram2_run32 0 0 3 10 (78351006583431) false).map Grid.toRows)
private def box23634_12_gram2_left : Option (Grid 12) := box23634_12_gram2_leftRows.map Grid.ofRows
private theorem box23634_12_gram2_left_eq : splitChild? row23634Orientation.signs box23634_12_gram2_run32 0 0 3 10 (78351006583431) false = box23634_12_gram2_left := by decide +kernel

private def box23634_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram2_run32 0 0 3 10 (78351006583431) true).map Grid.toRows)
private def box23634_12_gram2_right : Option (Grid 12) := box23634_12_gram2_rightRows.map Grid.ofRows
private theorem box23634_12_gram2_right_eq : splitChild? row23634Orientation.signs box23634_12_gram2_run32 0 0 3 10 (78351006583431) true = box23634_12_gram2_right := by decide +kernel

private def box23634_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram2_left.bind (run row23634Orientation.signs 7 0x52a3a573a273a2437532a5313210))).map Grid.toRows)
private def box23634_12_gram3_run0 : Option (Grid 12) := box23634_12_gram3_run0Rows.map Grid.ofRows
private theorem box23634_12_gram3_run0_eq : (box23634_12_gram2_left.bind (run row23634Orientation.signs 7 0x52a3a573a273a2437532a5313210)) = box23634_12_gram3_run0 := by decide +kernel

private theorem box23634_12_gram3_run : box23634_12_gram2_left.bind (run row23634Orientation.signs 7 0x52a3a573a273a2437532a5313210) = box23634_12_gram3_run0 :=
  box23634_12_gram3_run0_eq

def box23634_12_gram3 : Tree 12 := .close 7 0x52a3a573a273a2437532a5313210
private theorem box23634_12_gram3_checked : box23634_12_gram3.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box23634_12_gram3_run (by decide +kernel)

private def box23634_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram2_right.bind (run row23634Orientation.signs 14 0x80bab0a9a0b6b0a6a0b4b0a4a893a693b9839863a0438032b061a031))).map Grid.toRows)
private def box23634_12_gram4_run0 : Option (Grid 12) := box23634_12_gram4_run0Rows.map Grid.ofRows
private theorem box23634_12_gram4_run0_eq : (box23634_12_gram2_right.bind (run row23634Orientation.signs 14 0x80bab0a9a0b6b0a6a0b4b0a4a893a693b9839863a0438032b061a031)) = box23634_12_gram4_run0 := by decide +kernel

private theorem box23634_12_gram4_run : box23634_12_gram2_right.bind (run row23634Orientation.signs 14 0x80bab0a9a0b6b0a6a0b4b0a4a893a693b9839863a0438032b061a031) = box23634_12_gram4_run0 :=
  box23634_12_gram4_run0_eq

def box23634_12_gram4 : Tree 12 := .close 14 0x80bab0a9a0b6b0a6a0b4b0a4a893a693b9839863a0438032b061a031
private theorem box23634_12_gram4_checked : box23634_12_gram4.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box23634_12_gram4_run (by decide +kernel)

def box23634_12_gram2 : Tree 12 := .split 36 0xa1b473a4b683a37263526152b13253712130321043bab2a7b3a473a4216021303210a243a372605250312160213032106052537173a4503143baa372537173a4a24343ba63b8b083 3 10 (78351006583431) box23634_12_gram3 box23634_12_gram4
private theorem box23634_12_gram2_checked : box23634_12_gram2.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box23634_12_gram2_run box23634_12_gram2_left_eq box23634_12_gram2_right_eq box23634_12_gram3_checked box23634_12_gram4_checked

private def box23634_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram1_right.bind (run row23634Orientation.signs 22 0x312032bab3a8b2a8a8939863a8b2a3b26352537173ba73a4a87487b284b2a83243bab2a7a2b3a3b2b2a7a2b3))).map Grid.toRows)
private def box23634_12_gram5_run0 : Option (Grid 12) := box23634_12_gram5_run0Rows.map Grid.ofRows
private theorem box23634_12_gram5_run0_eq : (box23634_12_gram1_right.bind (run row23634Orientation.signs 22 0x312032bab3a8b2a8a8939863a8b2a3b26352537173ba73a4a87487b284b2a83243bab2a7a2b3a3b2b2a7a2b3)) = box23634_12_gram5_run0 := by decide +kernel

private theorem box23634_12_gram5_run : box23634_12_gram1_right.bind (run row23634Orientation.signs 22 0x312032bab3a8b2a8a8939863a8b2a3b26352537173ba73a4a87487b284b2a83243bab2a7a2b3a3b2b2a7a2b3) = box23634_12_gram5_run0 :=
  box23634_12_gram5_run0_eq

def box23634_12_gram5 : Tree 12 := .close 22 0x312032bab3a8b2a8a8939863a8b2a3b26352537173ba73a4a87487b284b2a83243bab2a7a2b3a3b2b2a7a2b3
private theorem box23634_12_gram5_checked : box23634_12_gram5.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box23634_12_gram5_run (by decide +kernel)

def box23634_12_gram1 : Tree 12 := .split 2 0x8432b287 3 11 (-116325624216898) box23634_12_gram2 box23634_12_gram5
private theorem box23634_12_gram1_checked : box23634_12_gram1.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box23634_12_gram1_run box23634_12_gram1_left_eq box23634_12_gram1_right_eq box23634_12_gram2_checked box23634_12_gram5_checked

private def box23634_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram0_right.bind (run row23634Orientation.signs 21 0x635261526052b5815021213032109460216021303210b287605250212160213032106052502121303210))).map Grid.toRows)
private def box23634_12_gram6_run0 : Option (Grid 12) := box23634_12_gram6_run0Rows.map Grid.ofRows
private theorem box23634_12_gram6_run0_eq : (box23634_12_gram0_right.bind (run row23634Orientation.signs 21 0x635261526052b5815021213032109460216021303210b287605250212160213032106052502121303210)) = box23634_12_gram6_run0 := by decide +kernel

private theorem box23634_12_gram6_run : box23634_12_gram0_right.bind (run row23634Orientation.signs 21 0x635261526052b5815021213032109460216021303210b287605250212160213032106052502121303210) = box23634_12_gram6_run0 :=
  box23634_12_gram6_run0_eq

private def box23634_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram6_run0 0 0 3 11 (-130006148773630) false).map Grid.toRows)
private def box23634_12_gram6_left : Option (Grid 12) := box23634_12_gram6_leftRows.map Grid.ofRows
private theorem box23634_12_gram6_left_eq : splitChild? row23634Orientation.signs box23634_12_gram6_run0 0 0 3 11 (-130006148773630) false = box23634_12_gram6_left := by decide +kernel

private def box23634_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram6_run0 0 0 3 11 (-130006148773630) true).map Grid.toRows)
private def box23634_12_gram6_right : Option (Grid 12) := box23634_12_gram6_rightRows.map Grid.ofRows
private theorem box23634_12_gram6_right_eq : splitChild? row23634Orientation.signs box23634_12_gram6_run0 0 0 3 11 (-130006148773630) true = box23634_12_gram6_right := by decide +kernel

private def box23634_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram6_left.bind (run row23634Orientation.signs 6 0xb13263b8a2b7a5b7b683b531))).map Grid.toRows)
private def box23634_12_gram7_run0 : Option (Grid 12) := box23634_12_gram7_run0Rows.map Grid.ofRows
private theorem box23634_12_gram7_run0_eq : (box23634_12_gram6_left.bind (run row23634Orientation.signs 6 0xb13263b8a2b7a5b7b683b531)) = box23634_12_gram7_run0 := by decide +kernel

private theorem box23634_12_gram7_run : box23634_12_gram6_left.bind (run row23634Orientation.signs 6 0xb13263b8a2b7a5b7b683b531) = box23634_12_gram7_run0 :=
  box23634_12_gram7_run0_eq

private def box23634_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram7_run0 0 0 3 10 (164743236225479) false).map Grid.toRows)
private def box23634_12_gram7_left : Option (Grid 12) := box23634_12_gram7_leftRows.map Grid.ofRows
private theorem box23634_12_gram7_left_eq : splitChild? row23634Orientation.signs box23634_12_gram7_run0 0 0 3 10 (164743236225479) false = box23634_12_gram7_left := by decide +kernel

private def box23634_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram7_run0 0 0 3 10 (164743236225479) true).map Grid.toRows)
private def box23634_12_gram7_right : Option (Grid 12) := box23634_12_gram7_rightRows.map Grid.ofRows
private theorem box23634_12_gram7_right_eq : splitChild? row23634Orientation.signs box23634_12_gram7_run0 0 0 3 10 (164743236225479) true = box23634_12_gram7_right := by decide +kernel

private def box23634_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram7_left.bind (run row23634Orientation.signs 18 0x816585ba61baa6b9b6a8b5a7a1b6b9a5a893a593b983b6839863b53263b8a596b3a4a693))).map Grid.toRows)
private def box23634_12_gram8_run0 : Option (Grid 12) := box23634_12_gram8_run0Rows.map Grid.ofRows
private theorem box23634_12_gram8_run0_eq : (box23634_12_gram7_left.bind (run row23634Orientation.signs 18 0x816585ba61baa6b9b6a8b5a7a1b6b9a5a893a593b983b6839863b53263b8a596b3a4a693)) = box23634_12_gram8_run0 := by decide +kernel

private theorem box23634_12_gram8_run : box23634_12_gram7_left.bind (run row23634Orientation.signs 18 0x816585ba61baa6b9b6a8b5a7a1b6b9a5a893a593b983b6839863b53263b8a596b3a4a693) = box23634_12_gram8_run0 :=
  box23634_12_gram8_run0_eq

def box23634_12_gram8 : Tree 12 := .close 18 0x816585ba61baa6b9b6a8b5a7a1b6b9a5a893a593b983b6839863b53263b8a596b3a4a693
private theorem box23634_12_gram8_checked : box23634_12_gram8.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box23634_12_gram8_run (by decide +kernel)

private def box23634_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram7_right.bind (run row23634Orientation.signs 12 0x21656152216061bab6a8b1a4a1b3a893a693b6839863a832))).map Grid.toRows)
private def box23634_12_gram9_run0 : Option (Grid 12) := box23634_12_gram9_run0Rows.map Grid.ofRows
private theorem box23634_12_gram9_run0_eq : (box23634_12_gram7_right.bind (run row23634Orientation.signs 12 0x21656152216061bab6a8b1a4a1b3a893a693b6839863a832)) = box23634_12_gram9_run0 := by decide +kernel

private theorem box23634_12_gram9_run : box23634_12_gram7_right.bind (run row23634Orientation.signs 12 0x21656152216061bab6a8b1a4a1b3a893a693b6839863a832) = box23634_12_gram9_run0 :=
  box23634_12_gram9_run0_eq

def box23634_12_gram9 : Tree 12 := .close 12 0x21656152216061bab6a8b1a4a1b3a893a693b6839863a832
private theorem box23634_12_gram9_checked : box23634_12_gram9.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box23634_12_gram9_run (by decide +kernel)

def box23634_12_gram7 : Tree 12 := .split 6 0xb13263b8a2b7a5b7b683b531 3 10 (164743236225479) box23634_12_gram8 box23634_12_gram9
private theorem box23634_12_gram7_checked : box23634_12_gram7.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box23634_12_gram7_run box23634_12_gram7_left_eq box23634_12_gram7_right_eq box23634_12_gram8_checked box23634_12_gram9_checked

private def box23634_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram6_right.bind (run row23634Orientation.signs 2 0xa5b7b532))).map Grid.toRows)
private def box23634_12_gram10_run0 : Option (Grid 12) := box23634_12_gram10_run0Rows.map Grid.ofRows
private theorem box23634_12_gram10_run0_eq : (box23634_12_gram6_right.bind (run row23634Orientation.signs 2 0xa5b7b532)) = box23634_12_gram10_run0 := by decide +kernel

private theorem box23634_12_gram10_run : box23634_12_gram6_right.bind (run row23634Orientation.signs 2 0xa5b7b532) = box23634_12_gram10_run0 :=
  box23634_12_gram10_run0_eq

private def box23634_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram10_run0 0 0 3 10 (164743236225479) false).map Grid.toRows)
private def box23634_12_gram10_left : Option (Grid 12) := box23634_12_gram10_leftRows.map Grid.ofRows
private theorem box23634_12_gram10_left_eq : splitChild? row23634Orientation.signs box23634_12_gram10_run0 0 0 3 10 (164743236225479) false = box23634_12_gram10_left := by decide +kernel

private def box23634_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram10_run0 0 0 3 10 (164743236225479) true).map Grid.toRows)
private def box23634_12_gram10_right : Option (Grid 12) := box23634_12_gram10_rightRows.map Grid.ofRows
private theorem box23634_12_gram10_right_eq : splitChild? row23634Orientation.signs box23634_12_gram10_run0 0 0 3 10 (164743236225479) true = box23634_12_gram10_right := by decide +kernel

private def box23634_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram10_left.bind (run row23634Orientation.signs 2 0xa596a693))).map Grid.toRows)
private def box23634_12_gram11_run0 : Option (Grid 12) := box23634_12_gram11_run0Rows.map Grid.ofRows
private theorem box23634_12_gram11_run0_eq : (box23634_12_gram10_left.bind (run row23634Orientation.signs 2 0xa596a693)) = box23634_12_gram11_run0 := by decide +kernel

private theorem box23634_12_gram11_run : box23634_12_gram10_left.bind (run row23634Orientation.signs 2 0xa596a693) = box23634_12_gram11_run0 :=
  box23634_12_gram11_run0_eq

private def box23634_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram11_run0 0 0 3 11 (-90433371963467) false).map Grid.toRows)
private def box23634_12_gram11_left : Option (Grid 12) := box23634_12_gram11_leftRows.map Grid.ofRows
private theorem box23634_12_gram11_left_eq : splitChild? row23634Orientation.signs box23634_12_gram11_run0 0 0 3 11 (-90433371963467) false = box23634_12_gram11_left := by decide +kernel

private def box23634_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_12_gram11_run0 0 0 3 11 (-90433371963467) true).map Grid.toRows)
private def box23634_12_gram11_right : Option (Grid 12) := box23634_12_gram11_rightRows.map Grid.ofRows
private theorem box23634_12_gram11_right_eq : splitChild? row23634Orientation.signs box23634_12_gram11_run0 0 0 3 11 (-90433371963467) true = box23634_12_gram11_right := by decide +kernel

private def box23634_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram11_left.bind (run row23634Orientation.signs 27 0xb5a8a5b7b5a7a896a6b3b5a3a693a593b683986353628561613063baa596a693b68363a9a6b3b68363a9a6b3b68363a9a6b3b68363b8))).map Grid.toRows)
private def box23634_12_gram12_run0 : Option (Grid 12) := box23634_12_gram12_run0Rows.map Grid.ofRows
private theorem box23634_12_gram12_run0_eq : (box23634_12_gram11_left.bind (run row23634Orientation.signs 27 0xb5a8a5b7b5a7a896a6b3b5a3a693a593b683986353628561613063baa596a693b68363a9a6b3b68363a9a6b3b68363a9a6b3b68363b8)) = box23634_12_gram12_run0 := by decide +kernel

private theorem box23634_12_gram12_run : box23634_12_gram11_left.bind (run row23634Orientation.signs 27 0xb5a8a5b7b5a7a896a6b3b5a3a693a593b683986353628561613063baa596a693b68363a9a6b3b68363a9a6b3b68363a9a6b3b68363b8) = box23634_12_gram12_run0 :=
  box23634_12_gram12_run0_eq

def box23634_12_gram12 : Tree 12 := .close 27 0xb5a8a5b7b5a7a896a6b3b5a3a693a593b683986353628561613063baa596a693b68363a9a6b3b68363a9a6b3b68363a9a6b3b68363b8
private theorem box23634_12_gram12_checked : box23634_12_gram12.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box23634_12_gram12_run (by decide +kernel)

private def box23634_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram11_right.bind (run row23634Orientation.signs 27 0xb5a4b5a354a3a593a562543153a9a6b8b6a7a596b6a3a893a69398636352a83253a9a596a2b3a693635243ba53a954a7a5b3b283b532))).map Grid.toRows)
private def box23634_12_gram13_run0 : Option (Grid 12) := box23634_12_gram13_run0Rows.map Grid.ofRows
private theorem box23634_12_gram13_run0_eq : (box23634_12_gram11_right.bind (run row23634Orientation.signs 27 0xb5a4b5a354a3a593a562543153a9a6b8b6a7a596b6a3a893a69398636352a83253a9a596a2b3a693635243ba53a954a7a5b3b283b532)) = box23634_12_gram13_run0 := by decide +kernel

private theorem box23634_12_gram13_run : box23634_12_gram11_right.bind (run row23634Orientation.signs 27 0xb5a4b5a354a3a593a562543153a9a6b8b6a7a596b6a3a893a69398636352a83253a9a596a2b3a693635243ba53a954a7a5b3b283b532) = box23634_12_gram13_run0 :=
  box23634_12_gram13_run0_eq

def box23634_12_gram13 : Tree 12 := .close 27 0xb5a4b5a354a3a593a562543153a9a6b8b6a7a596b6a3a893a69398636352a83253a9a596a2b3a693635243ba53a954a7a5b3b283b532
private theorem box23634_12_gram13_checked : box23634_12_gram13.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box23634_12_gram13_run (by decide +kernel)

def box23634_12_gram11 : Tree 12 := .split 2 0xa596a693 3 11 (-90433371963467) box23634_12_gram12 box23634_12_gram13
private theorem box23634_12_gram11_checked : box23634_12_gram11.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box23634_12_gram11_run box23634_12_gram11_left_eq box23634_12_gram11_right_eq box23634_12_gram12_checked box23634_12_gram13_checked

private def box23634_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram10_right.bind (run row23634Orientation.signs 32 0x63b8b3a7739597a4b6936352753253719460321094bab9a794a7b3a7739597a4b98398639753b3826352634260427532537140616490946021606420321043a994a7b2a7739597a4b974a2839753615260427532406164909460216021306420321094a7739597a4a893986397536152604275324061649094602160642073ba94a7739597a4b3826042406164909460642094a7b2a7b9a497a4a2834061649063a994a797a4a893a693986363a994a7a693975373ba63a9a693))).map Grid.toRows)
private def box23634_12_gram14_run0 : Option (Grid 12) := box23634_12_gram14_run0Rows.map Grid.ofRows
private theorem box23634_12_gram14_run0_eq : (box23634_12_gram10_right.bind (run row23634Orientation.signs 32 0x63b8b3a7739597a4b6936352753253719460321094bab9a794a7b3a7739597a4b98398639753b3826352634260427532537140616490946021606420321043a994a7b2a7739597a4b974a2839753615260427532406164909460216021306420321094a7739597a4a893986397536152604275324061649094602160642073ba94a7739597a4b3826042406164909460642094a7b2a7b9a497a4a2834061649063a994a797a4a893a693986363a994a7a693975373ba63a9a693)) = box23634_12_gram14_run0 := by decide +kernel

private def box23634_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram14_run0.bind (run row23634Orientation.signs 32 0x63b8b3a7739597a4b6936352753253719460321094bab9a794a7b3a7739597a4b98398639753b3826352634260427532537140616490946021606420321043a994a7b2a7739597a4b974a2839753615260427532406164909460216021306420321094a7739597a4a89398639753615260427532406164909460))).map Grid.toRows)
private def box23634_12_gram14_run32 : Option (Grid 12) := box23634_12_gram14_run32Rows.map Grid.ofRows
private theorem box23634_12_gram14_run32_eq : (box23634_12_gram14_run0.bind (run row23634Orientation.signs 32 0x63b8b3a7739597a4b6936352753253719460321094bab9a794a7b3a7739597a4b98398639753b3826352634260427532537140616490946021606420321043a994a7b2a7739597a4b974a2839753615260427532406164909460216021306420321094a7739597a4a89398639753615260427532406164909460)) = box23634_12_gram14_run32 := by decide +kernel

private def box23634_12_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_12_gram14_run32.bind (run row23634Orientation.signs 29 0x63b8b3a7739597a4b6936352753253719460321094bab9a794a7b3a7739597a4b98398639753b382635263426042753253714061649094602160))).map Grid.toRows)
private def box23634_12_gram14_run64 : Option (Grid 12) := box23634_12_gram14_run64Rows.map Grid.ofRows
private theorem box23634_12_gram14_run64_eq : (box23634_12_gram14_run32.bind (run row23634Orientation.signs 29 0x63b8b3a7739597a4b6936352753253719460321094bab9a794a7b3a7739597a4b98398639753b382635263426042753253714061649094602160)) = box23634_12_gram14_run64 := by decide +kernel

private theorem box23634_12_gram14_run : box23634_12_gram10_right.bind (run row23634Orientation.signs 93 0x63b8b3a7739597a4b6936352753253719460321094bab9a794a7b3a7739597a4b98398639753b3826352634260427532537140616490946021606420321043a994a7b2a7739597a4b974a2839753615260427532406164909460216021306420321094a7739597a4a893986397536152604275324061649094602160642073ba94a7739597a4b3826042406164909460642094a7b2a7b9a497a4a2834061649063a994a797a4a893a693986363a994a7a693975373ba63a9a693) = box23634_12_gram14_run64 :=
  run_from_eq row23634Orientation.signs 32 61 0x63b8b3a7739597a4b6936352753253719460321094bab9a794a7b3a7739597a4b98398639753b3826352634260427532537140616490946021606420321043a994a7b2a7739597a4b974a2839753615260427532406164909460216021306420321094a7739597a4a893986397536152604275324061649094602160642073ba94a7739597a4b3826042406164909460642094a7b2a7b9a497a4a2834061649063a994a797a4a893a693986363a994a7a693975373ba63a9a693 box23634_12_gram14_run0_eq (run_from_eq row23634Orientation.signs 32 29 0x63b8b3a7739597a4b6936352753253719460321094bab9a794a7b3a7739597a4b98398639753b3826352634260427532537140616490946021606420321043a994a7b2a7739597a4b974a2839753615260427532406164909460216021306420321094a7739597a4a89398639753615260427532406164909460 box23634_12_gram14_run32_eq (box23634_12_gram14_run64_eq))

def box23634_12_gram14 : Tree 12 := .close 93 0x63b8b3a7739597a4b6936352753253719460321094bab9a794a7b3a7739597a4b98398639753b3826352634260427532537140616490946021606420321043a994a7b2a7739597a4b974a2839753615260427532406164909460216021306420321094a7739597a4a893986397536152604275324061649094602160642073ba94a7739597a4b3826042406164909460642094a7b2a7b9a497a4a2834061649063a994a797a4a893a693986363a994a7a693975373ba63a9a693
private theorem box23634_12_gram14_checked : box23634_12_gram14.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box23634_12_gram14_run (by decide +kernel)

def box23634_12_gram10 : Tree 12 := .split 2 0xa5b7b532 3 10 (164743236225479) box23634_12_gram11 box23634_12_gram14
private theorem box23634_12_gram10_checked : box23634_12_gram10.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box23634_12_gram10_run box23634_12_gram10_left_eq box23634_12_gram10_right_eq box23634_12_gram11_checked box23634_12_gram14_checked

def box23634_12_gram6 : Tree 12 := .split 21 0x635261526052b5815021213032109460216021303210b287605250212160213032106052502121303210 3 11 (-130006148773630) box23634_12_gram7 box23634_12_gram10
private theorem box23634_12_gram6_checked : box23634_12_gram6.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box23634_12_gram6_run box23634_12_gram6_left_eq box23634_12_gram6_right_eq box23634_12_gram7_checked box23634_12_gram10_checked

def box23634_12_gram0 : Tree 12 := .split 20 0x2160605250212130321021303210213032102165b38273826152b681648173512160213064203210 3 10 (119787614801520) box23634_12_gram1 box23634_12_gram6
private theorem box23634_12_gram0_checked : box23634_12_gram0.checkToFrom row23634Orientation.signs (fun _ => false) box23634_12_start = true :=
  Tree.checkToFrom_split_eq box23634_12_gram0_run box23634_12_gram0_left_eq box23634_12_gram0_right_eq box23634_12_gram1_checked box23634_12_gram6_checked

def box23634_12 : CoherenceTree 12 := .box box23634_12_gram0

theorem box23634_12_checked : box23634_12.withAngles row23634Pattern row23634Orientation.signs row23634Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23634Pattern) (s := row23634Orientation.signs) (cuts := row23634Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23634_12_gram0)
    box23634_12_start_eq box23634_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
