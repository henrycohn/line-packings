module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box05.Bounds

/-! # Gram checks for row 27924 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram0_left.bind (run row27924Orientation.signs 2 0x82717351))).map Grid.toRows)
private def box27924_5_gram1_run0 : Option (Grid 12) := box27924_5_gram1_run0Rows.map Grid.ofRows
private theorem box27924_5_gram1_run0_eq : (box27924_5_gram0_left.bind (run row27924Orientation.signs 2 0x82717351)) = box27924_5_gram1_run0 := by decide +kernel

private theorem box27924_5_gram1_run : box27924_5_gram0_left.bind (run row27924Orientation.signs 2 0x82717351) = box27924_5_gram1_run0 :=
  box27924_5_gram1_run0_eq

private def box27924_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram1_run0 0 0 3 7 (81667850810512) false).map Grid.toRows)
private def box27924_5_gram1_left : Option (Grid 12) := box27924_5_gram1_leftRows.map Grid.ofRows
private theorem box27924_5_gram1_left_eq : splitChild? row27924Orientation.signs box27924_5_gram1_run0 0 0 3 7 (81667850810512) false = box27924_5_gram1_left := by decide +kernel

private def box27924_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram1_run0 0 0 3 7 (81667850810512) true).map Grid.toRows)
private def box27924_5_gram1_right : Option (Grid 12) := box27924_5_gram1_rightRows.map Grid.ofRows
private theorem box27924_5_gram1_right_eq : splitChild? row27924Orientation.signs box27924_5_gram1_run0 0 0 3 7 (81667850810512) true = box27924_5_gram1_right := by decide +kernel

private theorem box27924_5_gram2_run : box27924_5_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_5_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_5_gram1_left

private def box27924_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram1_left 0 0 1 7 (-155266777521907) false).map Grid.toRows)
private def box27924_5_gram2_left : Option (Grid 12) := box27924_5_gram2_leftRows.map Grid.ofRows
private theorem box27924_5_gram2_left_eq : splitChild? row27924Orientation.signs box27924_5_gram1_left 0 0 1 7 (-155266777521907) false = box27924_5_gram2_left := by decide +kernel

private def box27924_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram1_left 0 0 1 7 (-155266777521907) true).map Grid.toRows)
private def box27924_5_gram2_right : Option (Grid 12) := box27924_5_gram2_rightRows.map Grid.ofRows
private theorem box27924_5_gram2_right_eq : splitChild? row27924Orientation.signs box27924_5_gram1_left 0 0 1 7 (-155266777521907) true = box27924_5_gram2_right := by decide +kernel

private def box27924_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27924_5_gram3_run0 : Option (Grid 12) := box27924_5_gram3_run0Rows.map Grid.ofRows
private theorem box27924_5_gram3_run0_eq : (box27924_5_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271)) = box27924_5_gram3_run0 := by decide +kernel

private theorem box27924_5_gram3_run : box27924_5_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271) = box27924_5_gram3_run0 :=
  box27924_5_gram3_run0_eq

def box27924_5_gram3 : Tree 12 := .close 3 0x321021733271
private theorem box27924_5_gram3_checked : box27924_5_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_5_gram3_run (by decide +kernel)

private theorem box27924_5_gram4_run : box27924_5_gram2_right.bind (run row27924Orientation.signs 0 0x0) = box27924_5_gram2_right :=
  run_from_zero row27924Orientation.signs 0 box27924_5_gram2_right

private def box27924_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram2_right 0 0 3 7 (50325702524099) false).map Grid.toRows)
private def box27924_5_gram4_left : Option (Grid 12) := box27924_5_gram4_leftRows.map Grid.ofRows
private theorem box27924_5_gram4_left_eq : splitChild? row27924Orientation.signs box27924_5_gram2_right 0 0 3 7 (50325702524099) false = box27924_5_gram4_left := by decide +kernel

private def box27924_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram2_right 0 0 3 7 (50325702524099) true).map Grid.toRows)
private def box27924_5_gram4_right : Option (Grid 12) := box27924_5_gram4_rightRows.map Grid.ofRows
private theorem box27924_5_gram4_right_eq : splitChild? row27924Orientation.signs box27924_5_gram2_right 0 0 3 7 (50325702524099) true = box27924_5_gram4_right := by decide +kernel

private def box27924_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram4_left.bind (run row27924Orientation.signs 2 0x2173b753))).map Grid.toRows)
private def box27924_5_gram5_run0 : Option (Grid 12) := box27924_5_gram5_run0Rows.map Grid.ofRows
private theorem box27924_5_gram5_run0_eq : (box27924_5_gram4_left.bind (run row27924Orientation.signs 2 0x2173b753)) = box27924_5_gram5_run0 := by decide +kernel

private theorem box27924_5_gram5_run : box27924_5_gram4_left.bind (run row27924Orientation.signs 2 0x2173b753) = box27924_5_gram5_run0 :=
  box27924_5_gram5_run0_eq

private def box27924_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram5_run0 0 0 1 7 (-133880401965403) false).map Grid.toRows)
private def box27924_5_gram5_left : Option (Grid 12) := box27924_5_gram5_leftRows.map Grid.ofRows
private theorem box27924_5_gram5_left_eq : splitChild? row27924Orientation.signs box27924_5_gram5_run0 0 0 1 7 (-133880401965403) false = box27924_5_gram5_left := by decide +kernel

private def box27924_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram5_run0 0 0 1 7 (-133880401965403) true).map Grid.toRows)
private def box27924_5_gram5_right : Option (Grid 12) := box27924_5_gram5_rightRows.map Grid.ofRows
private theorem box27924_5_gram5_right_eq : splitChild? row27924Orientation.signs box27924_5_gram5_run0 0 0 1 7 (-133880401965403) true = box27924_5_gram5_right := by decide +kernel

private def box27924_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram5_left.bind (run row27924Orientation.signs 14 0xa281532121303210527353212130321021303210b175217382713271))).map Grid.toRows)
private def box27924_5_gram6_run0 : Option (Grid 12) := box27924_5_gram6_run0Rows.map Grid.ofRows
private theorem box27924_5_gram6_run0_eq : (box27924_5_gram5_left.bind (run row27924Orientation.signs 14 0xa281532121303210527353212130321021303210b175217382713271)) = box27924_5_gram6_run0 := by decide +kernel

private theorem box27924_5_gram6_run : box27924_5_gram5_left.bind (run row27924Orientation.signs 14 0xa281532121303210527353212130321021303210b175217382713271) = box27924_5_gram6_run0 :=
  box27924_5_gram6_run0_eq

private def box27924_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram6_run0 0 0 3 7 (34654628380892) false).map Grid.toRows)
private def box27924_5_gram6_left : Option (Grid 12) := box27924_5_gram6_leftRows.map Grid.ofRows
private theorem box27924_5_gram6_left_eq : splitChild? row27924Orientation.signs box27924_5_gram6_run0 0 0 3 7 (34654628380892) false = box27924_5_gram6_left := by decide +kernel

private def box27924_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram6_run0 0 0 3 7 (34654628380892) true).map Grid.toRows)
private def box27924_5_gram6_right : Option (Grid 12) := box27924_5_gram6_rightRows.map Grid.ofRows
private theorem box27924_5_gram6_right_eq : splitChild? row27924Orientation.signs box27924_5_gram6_run0 0 0 3 7 (34654628380892) true = box27924_5_gram6_right := by decide +kernel

private def box27924_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram6_left.bind (run row27924Orientation.signs 13 0xba62ba21a2b6b2a6b273b753ba815321b3979783b8735273b753))).map Grid.toRows)
private def box27924_5_gram7_run0 : Option (Grid 12) := box27924_5_gram7_run0Rows.map Grid.ofRows
private theorem box27924_5_gram7_run0_eq : (box27924_5_gram6_left.bind (run row27924Orientation.signs 13 0xba62ba21a2b6b2a6b273b753ba815321b3979783b8735273b753)) = box27924_5_gram7_run0 := by decide +kernel

private theorem box27924_5_gram7_run : box27924_5_gram6_left.bind (run row27924Orientation.signs 13 0xba62ba21a2b6b2a6b273b753ba815321b3979783b8735273b753) = box27924_5_gram7_run0 :=
  box27924_5_gram7_run0_eq

def box27924_5_gram7 : Tree 12 := .close 13 0xba62ba21a2b6b2a6b273b753ba815321b3979783b8735273b753
private theorem box27924_5_gram7_checked : box27924_5_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27924_5_gram7_run (by decide +kernel)

private def box27924_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram6_right.bind (run row27924Orientation.signs 19 0xb2a6b273b753a2815321ba9021303210b397a0849783827352732173b0738073b75332717031))).map Grid.toRows)
private def box27924_5_gram8_run0 : Option (Grid 12) := box27924_5_gram8_run0Rows.map Grid.ofRows
private theorem box27924_5_gram8_run0_eq : (box27924_5_gram6_right.bind (run row27924Orientation.signs 19 0xb2a6b273b753a2815321ba9021303210b397a0849783827352732173b0738073b75332717031)) = box27924_5_gram8_run0 := by decide +kernel

private theorem box27924_5_gram8_run : box27924_5_gram6_right.bind (run row27924Orientation.signs 19 0xb2a6b273b753a2815321ba9021303210b397a0849783827352732173b0738073b75332717031) = box27924_5_gram8_run0 :=
  box27924_5_gram8_run0_eq

def box27924_5_gram8 : Tree 12 := .close 19 0xb2a6b273b753a2815321ba9021303210b397a0849783827352732173b0738073b75332717031
private theorem box27924_5_gram8_checked : box27924_5_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram8_run (by decide +kernel)

def box27924_5_gram6 : Tree 12 := .split 14 0xa281532121303210527353212130321021303210b175217382713271 3 7 (34654628380892) box27924_5_gram7 box27924_5_gram8
private theorem box27924_5_gram6_checked : box27924_5_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram6_run box27924_5_gram6_left_eq box27924_5_gram6_right_eq box27924_5_gram7_checked box27924_5_gram8_checked

private def box27924_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram5_right.bind (run row27924Orientation.signs 13 0x91b7b175b7535341321021734371435032102173547150213210))).map Grid.toRows)
private def box27924_5_gram9_run0 : Option (Grid 12) := box27924_5_gram9_run0Rows.map Grid.ofRows
private theorem box27924_5_gram9_run0_eq : (box27924_5_gram5_right.bind (run row27924Orientation.signs 13 0x91b7b175b7535341321021734371435032102173547150213210)) = box27924_5_gram9_run0 := by decide +kernel

private theorem box27924_5_gram9_run : box27924_5_gram5_right.bind (run row27924Orientation.signs 13 0x91b7b175b7535341321021734371435032102173547150213210) = box27924_5_gram9_run0 :=
  box27924_5_gram9_run0_eq

private def box27924_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram9_run0 0 0 3 7 (34654628380892) false).map Grid.toRows)
private def box27924_5_gram9_left : Option (Grid 12) := box27924_5_gram9_leftRows.map Grid.ofRows
private theorem box27924_5_gram9_left_eq : splitChild? row27924Orientation.signs box27924_5_gram9_run0 0 0 3 7 (34654628380892) false = box27924_5_gram9_left := by decide +kernel

private def box27924_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram9_run0 0 0 3 7 (34654628380892) true).map Grid.toRows)
private def box27924_5_gram9_right : Option (Grid 12) := box27924_5_gram9_rightRows.map Grid.ofRows
private theorem box27924_5_gram9_right_eq : splitChild? row27924Orientation.signs box27924_5_gram9_run0 0 0 3 7 (34654628380892) true = box27924_5_gram9_right := by decide +kernel

private def box27924_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram9_left.bind (run row27924Orientation.signs 8 0xa793b873b7535341b3979783b7534371))).map Grid.toRows)
private def box27924_5_gram10_run0 : Option (Grid 12) := box27924_5_gram10_run0Rows.map Grid.ofRows
private theorem box27924_5_gram10_run0_eq : (box27924_5_gram9_left.bind (run row27924Orientation.signs 8 0xa793b873b7535341b3979783b7534371)) = box27924_5_gram10_run0 := by decide +kernel

private theorem box27924_5_gram10_run : box27924_5_gram9_left.bind (run row27924Orientation.signs 8 0xa793b873b7535341b3979783b7534371) = box27924_5_gram10_run0 :=
  box27924_5_gram10_run0_eq

private def box27924_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram10_run0 0 0 1 7 (-123187214187151) false).map Grid.toRows)
private def box27924_5_gram10_left : Option (Grid 12) := box27924_5_gram10_leftRows.map Grid.ofRows
private theorem box27924_5_gram10_left_eq : splitChild? row27924Orientation.signs box27924_5_gram10_run0 0 0 1 7 (-123187214187151) false = box27924_5_gram10_left := by decide +kernel

private def box27924_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_5_gram10_run0 0 0 1 7 (-123187214187151) true).map Grid.toRows)
private def box27924_5_gram10_right : Option (Grid 12) := box27924_5_gram10_rightRows.map Grid.ofRows
private theorem box27924_5_gram10_right_eq : splitChild? row27924Orientation.signs box27924_5_gram10_run0 0 0 1 7 (-123187214187151) true = box27924_5_gram10_right := by decide +kernel

private def box27924_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram10_left.bind (run row27924Orientation.signs 32 0x21a882b7a2b6b2a6ba84a174a7b3b873b273b753b453ba62a352a281b451ba212130a5b9b397a2b6b2a69573b273b753ba81a281534132702130b1755471437132717031))).map Grid.toRows)
private def box27924_5_gram11_run0 : Option (Grid 12) := box27924_5_gram11_run0Rows.map Grid.ofRows
private theorem box27924_5_gram11_run0_eq : (box27924_5_gram10_left.bind (run row27924Orientation.signs 32 0x21a882b7a2b6b2a6ba84a174a7b3b873b273b753b453ba62a352a281b451ba212130a5b9b397a2b6b2a69573b273b753ba81a281534132702130b1755471437132717031)) = box27924_5_gram11_run0 := by decide +kernel

private def box27924_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram11_run0.bind (run row27924Orientation.signs 2 0x21a882b7))).map Grid.toRows)
private def box27924_5_gram11_run32 : Option (Grid 12) := box27924_5_gram11_run32Rows.map Grid.ofRows
private theorem box27924_5_gram11_run32_eq : (box27924_5_gram11_run0.bind (run row27924Orientation.signs 2 0x21a882b7)) = box27924_5_gram11_run32 := by decide +kernel

private theorem box27924_5_gram11_run : box27924_5_gram10_left.bind (run row27924Orientation.signs 34 0x21a882b7a2b6b2a6ba84a174a7b3b873b273b753b453ba62a352a281b451ba212130a5b9b397a2b6b2a69573b273b753ba81a281534132702130b1755471437132717031) = box27924_5_gram11_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x21a882b7a2b6b2a6ba84a174a7b3b873b273b753b453ba62a352a281b451ba212130a5b9b397a2b6b2a69573b273b753ba81a281534132702130b1755471437132717031 box27924_5_gram11_run0_eq (box27924_5_gram11_run32_eq)

def box27924_5_gram11 : Tree 12 := .close 34 0x21a882b7a2b6b2a6ba84a174a7b3b873b273b753b453ba62a352a281b451ba212130a5b9b397a2b6b2a69573b273b753ba81a281534132702130b1755471437132717031
private theorem box27924_5_gram11_checked : box27924_5_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27924_5_gram11_run (by decide +kernel)

private def box27924_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram10_right.bind (run row27924Orientation.signs 17 0x21a8a2b6ba84b873b2732173b753b453ba43ba7153413270b475a384547143717031))).map Grid.toRows)
private def box27924_5_gram12_run0 : Option (Grid 12) := box27924_5_gram12_run0Rows.map Grid.ofRows
private theorem box27924_5_gram12_run0_eq : (box27924_5_gram10_right.bind (run row27924Orientation.signs 17 0x21a8a2b6ba84b873b2732173b753b453ba43ba7153413270b475a384547143717031)) = box27924_5_gram12_run0 := by decide +kernel

private theorem box27924_5_gram12_run : box27924_5_gram10_right.bind (run row27924Orientation.signs 17 0x21a8a2b6ba84b873b2732173b753b453ba43ba7153413270b475a384547143717031) = box27924_5_gram12_run0 :=
  box27924_5_gram12_run0_eq

def box27924_5_gram12 : Tree 12 := .close 17 0x21a8a2b6ba84b873b2732173b753b453ba43ba7153413270b475a384547143717031
private theorem box27924_5_gram12_checked : box27924_5_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram12_run (by decide +kernel)

def box27924_5_gram10 : Tree 12 := .split 8 0xa793b873b7535341b3979783b7534371 1 7 (-123187214187151) box27924_5_gram11 box27924_5_gram12
private theorem box27924_5_gram10_checked : box27924_5_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram10_run box27924_5_gram10_left_eq box27924_5_gram10_right_eq box27924_5_gram11_checked box27924_5_gram12_checked

private def box27924_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram9_right.bind (run row27924Orientation.signs 32 0x913292a1a2819281327192302130321021a8a2b6b2738273b753ba9021303210b397a0849173b0739073b7535341403121303210b397978321738073b753437132717031))).map Grid.toRows)
private def box27924_5_gram13_run0 : Option (Grid 12) := box27924_5_gram13_run0Rows.map Grid.ofRows
private theorem box27924_5_gram13_run0_eq : (box27924_5_gram9_right.bind (run row27924Orientation.signs 32 0x913292a1a2819281327192302130321021a8a2b6b2738273b753ba9021303210b397a0849173b0739073b7535341403121303210b397978321738073b753437132717031)) = box27924_5_gram13_run0 := by decide +kernel

private def box27924_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram13_run0.bind (run row27924Orientation.signs 2 0x913292a1))).map Grid.toRows)
private def box27924_5_gram13_run32 : Option (Grid 12) := box27924_5_gram13_run32Rows.map Grid.ofRows
private theorem box27924_5_gram13_run32_eq : (box27924_5_gram13_run0.bind (run row27924Orientation.signs 2 0x913292a1)) = box27924_5_gram13_run32 := by decide +kernel

private theorem box27924_5_gram13_run : box27924_5_gram9_right.bind (run row27924Orientation.signs 34 0x913292a1a2819281327192302130321021a8a2b6b2738273b753ba9021303210b397a0849173b0739073b7535341403121303210b397978321738073b753437132717031) = box27924_5_gram13_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x913292a1a2819281327192302130321021a8a2b6b2738273b753ba9021303210b397a0849173b0739073b7535341403121303210b397978321738073b753437132717031 box27924_5_gram13_run0_eq (box27924_5_gram13_run32_eq)

def box27924_5_gram13 : Tree 12 := .close 34 0x913292a1a2819281327192302130321021a8a2b6b2738273b753ba9021303210b397a0849173b0739073b7535341403121303210b397978321738073b753437132717031
private theorem box27924_5_gram13_checked : box27924_5_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram13_run (by decide +kernel)

def box27924_5_gram9 : Tree 12 := .split 13 0x91b7b175b7535341321021734371435032102173547150213210 3 7 (34654628380892) box27924_5_gram10 box27924_5_gram13
private theorem box27924_5_gram9_checked : box27924_5_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_5_gram9_run box27924_5_gram9_left_eq box27924_5_gram9_right_eq box27924_5_gram10_checked box27924_5_gram13_checked

def box27924_5_gram5 : Tree 12 := .split 2 0x2173b753 1 7 (-133880401965403) box27924_5_gram6 box27924_5_gram9
private theorem box27924_5_gram5_checked : box27924_5_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram5_run box27924_5_gram5_left_eq box27924_5_gram5_right_eq box27924_5_gram6_checked box27924_5_gram9_checked

private def box27924_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram4_right.bind (run row27924Orientation.signs 32 0x21a8a2b6a174b2738273ba21b321a7b9a2b6b2a6b175b273b753ba62b732ba215321213032105287b2a6b273b753ba62a281ba2185215321213032105287b2a6b2738273b753a28185215321ba90213032108273b0739073b75353212130321021303210b175a084978321738073b75332717031))).map Grid.toRows)
private def box27924_5_gram14_run0 : Option (Grid 12) := box27924_5_gram14_run0Rows.map Grid.ofRows
private theorem box27924_5_gram14_run0_eq : (box27924_5_gram4_right.bind (run row27924Orientation.signs 32 0x21a8a2b6a174b2738273ba21b321a7b9a2b6b2a6b175b273b753ba62b732ba215321213032105287b2a6b273b753ba62a281ba2185215321213032105287b2a6b2738273b753a28185215321ba90213032108273b0739073b75353212130321021303210b175a084978321738073b75332717031)) = box27924_5_gram14_run0 := by decide +kernel

private def box27924_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram14_run0.bind (run row27924Orientation.signs 26 0x21a8a2b6a174b2738273ba21b321a7b9a2b6b2a6b175b273b753ba62b732ba215321213032105287b2a6b273b753ba62a281ba21))).map Grid.toRows)
private def box27924_5_gram14_run32 : Option (Grid 12) := box27924_5_gram14_run32Rows.map Grid.ofRows
private theorem box27924_5_gram14_run32_eq : (box27924_5_gram14_run0.bind (run row27924Orientation.signs 26 0x21a8a2b6a174b2738273ba21b321a7b9a2b6b2a6b175b273b753ba62b732ba215321213032105287b2a6b273b753ba62a281ba21)) = box27924_5_gram14_run32 := by decide +kernel

private theorem box27924_5_gram14_run : box27924_5_gram4_right.bind (run row27924Orientation.signs 58 0x21a8a2b6a174b2738273ba21b321a7b9a2b6b2a6b175b273b753ba62b732ba215321213032105287b2a6b273b753ba62a281ba2185215321213032105287b2a6b2738273b753a28185215321ba90213032108273b0739073b75353212130321021303210b175a084978321738073b75332717031) = box27924_5_gram14_run32 :=
  run_from_eq row27924Orientation.signs 32 26 0x21a8a2b6a174b2738273ba21b321a7b9a2b6b2a6b175b273b753ba62b732ba215321213032105287b2a6b273b753ba62a281ba2185215321213032105287b2a6b2738273b753a28185215321ba90213032108273b0739073b75353212130321021303210b175a084978321738073b75332717031 box27924_5_gram14_run0_eq (box27924_5_gram14_run32_eq)

def box27924_5_gram14 : Tree 12 := .close 58 0x21a8a2b6a174b2738273ba21b321a7b9a2b6b2a6b175b273b753ba62b732ba215321213032105287b2a6b273b753ba62a281ba2185215321213032105287b2a6b2738273b753a28185215321ba90213032108273b0739073b75353212130321021303210b175a084978321738073b75332717031
private theorem box27924_5_gram14_checked : box27924_5_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram14_run (by decide +kernel)

def box27924_5_gram4 : Tree 12 := .split 0 0x0 3 7 (50325702524099) box27924_5_gram5 box27924_5_gram14
private theorem box27924_5_gram4_checked : box27924_5_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_5_gram4_run box27924_5_gram4_left_eq box27924_5_gram4_right_eq box27924_5_gram5_checked box27924_5_gram14_checked

def box27924_5_gram2 : Tree 12 := .split 0 0x0 1 7 (-155266777521907) box27924_5_gram3 box27924_5_gram4
private theorem box27924_5_gram2_checked : box27924_5_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram2_run box27924_5_gram2_left_eq box27924_5_gram2_right_eq box27924_5_gram3_checked box27924_5_gram4_checked

private def box27924_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_5_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27924_5_gram15_run0 : Option (Grid 12) := box27924_5_gram15_run0Rows.map Grid.ofRows
private theorem box27924_5_gram15_run0_eq : (box27924_5_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271)) = box27924_5_gram15_run0 := by decide +kernel

private theorem box27924_5_gram15_run : box27924_5_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271) = box27924_5_gram15_run0 :=
  box27924_5_gram15_run0_eq

def box27924_5_gram15 : Tree 12 := .close 3 0x321021733271
private theorem box27924_5_gram15_checked : box27924_5_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_5_gram15_run (by decide +kernel)

def box27924_5_gram1 : Tree 12 := .split 2 0x82717351 3 7 (81667850810512) box27924_5_gram2 box27924_5_gram15
theorem box27924_5_gram1_checked : box27924_5_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_5_gram1_run box27924_5_gram1_left_eq box27924_5_gram1_right_eq box27924_5_gram2_checked box27924_5_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
