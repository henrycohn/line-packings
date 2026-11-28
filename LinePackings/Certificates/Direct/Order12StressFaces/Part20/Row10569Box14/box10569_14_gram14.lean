module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box14.Bounds

/-! # Gram checks for row 10569 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram0_right.bind (run row10569Orientation.signs 7 0x4031438043104031438040314380))).map Grid.toRows)
private def box10569_14_gram14_run0 : Option (Grid 12) := box10569_14_gram14_run0Rows.map Grid.ofRows
private theorem box10569_14_gram14_run0_eq : (box10569_14_gram0_right.bind (run row10569Orientation.signs 7 0x4031438043104031438040314380)) = box10569_14_gram14_run0 := by decide +kernel

private theorem box10569_14_gram14_run : box10569_14_gram0_right.bind (run row10569Orientation.signs 7 0x4031438043104031438040314380) = box10569_14_gram14_run0 :=
  box10569_14_gram14_run0_eq

private def box10569_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram14_run0 0 0 7 8 (84351170809030) false).map Grid.toRows)
private def box10569_14_gram14_left : Option (Grid 12) := box10569_14_gram14_leftRows.map Grid.ofRows
private theorem box10569_14_gram14_left_eq : splitChild? row10569Orientation.signs box10569_14_gram14_run0 0 0 7 8 (84351170809030) false = box10569_14_gram14_left := by decide +kernel

private def box10569_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram14_run0 0 0 7 8 (84351170809030) true).map Grid.toRows)
private def box10569_14_gram14_right : Option (Grid 12) := box10569_14_gram14_rightRows.map Grid.ofRows
private theorem box10569_14_gram14_right_eq : splitChild? row10569Orientation.signs box10569_14_gram14_run0 0 0 7 8 (84351170809030) true = box10569_14_gram14_right := by decide +kernel

private def box10569_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram14_left.bind (run row10569Orientation.signs 7 0x987470834381803198a781748173))).map Grid.toRows)
private def box10569_14_gram15_run0 : Option (Grid 12) := box10569_14_gram15_run0Rows.map Grid.ofRows
private theorem box10569_14_gram15_run0_eq : (box10569_14_gram14_left.bind (run row10569Orientation.signs 7 0x987470834381803198a781748173)) = box10569_14_gram15_run0 := by decide +kernel

private theorem box10569_14_gram15_run : box10569_14_gram14_left.bind (run row10569Orientation.signs 7 0x987470834381803198a781748173) = box10569_14_gram15_run0 :=
  box10569_14_gram15_run0_eq

private def box10569_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram15_run0 0 0 4 11 (-72029283308754) false).map Grid.toRows)
private def box10569_14_gram15_left : Option (Grid 12) := box10569_14_gram15_leftRows.map Grid.ofRows
private theorem box10569_14_gram15_left_eq : splitChild? row10569Orientation.signs box10569_14_gram15_run0 0 0 4 11 (-72029283308754) false = box10569_14_gram15_left := by decide +kernel

private def box10569_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram15_run0 0 0 4 11 (-72029283308754) true).map Grid.toRows)
private def box10569_14_gram15_right : Option (Grid 12) := box10569_14_gram15_rightRows.map Grid.ofRows
private theorem box10569_14_gram15_right_eq : splitChild? row10569Orientation.signs box10569_14_gram15_run0 0 0 4 11 (-72029283308754) true = box10569_14_gram15_right := by decide +kernel

private def box10569_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram15_left.bind (run row10569Orientation.signs 18 0x4210a0744031431090a4ba7440314310b7844031431092b6b295b794b984b18440314310))).map Grid.toRows)
private def box10569_14_gram16_run0 : Option (Grid 12) := box10569_14_gram16_run0Rows.map Grid.ofRows
private theorem box10569_14_gram16_run0_eq : (box10569_14_gram15_left.bind (run row10569Orientation.signs 18 0x4210a0744031431090a4ba7440314310b7844031431092b6b295b794b984b18440314310)) = box10569_14_gram16_run0 := by decide +kernel

private theorem box10569_14_gram16_run : box10569_14_gram15_left.bind (run row10569Orientation.signs 18 0x4210a0744031431090a4ba7440314310b7844031431092b6b295b794b984b18440314310) = box10569_14_gram16_run0 :=
  box10569_14_gram16_run0_eq

private def box10569_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram16_run0 0 0 7 8 (58534344819852) false).map Grid.toRows)
private def box10569_14_gram16_left : Option (Grid 12) := box10569_14_gram16_leftRows.map Grid.ofRows
private theorem box10569_14_gram16_left_eq : splitChild? row10569Orientation.signs box10569_14_gram16_run0 0 0 7 8 (58534344819852) false = box10569_14_gram16_left := by decide +kernel

private def box10569_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram16_run0 0 0 7 8 (58534344819852) true).map Grid.toRows)
private def box10569_14_gram16_right : Option (Grid 12) := box10569_14_gram16_rightRows.map Grid.ofRows
private theorem box10569_14_gram16_right_eq : splitChild? row10569Orientation.signs box10569_14_gram16_run0 0 0 7 8 (58534344819852) true = box10569_14_gram16_right := by decide +kernel

private def box10569_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram16_left.bind (run row10569Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box10569_14_gram17_run0 : Option (Grid 12) := box10569_14_gram17_run0Rows.map Grid.ofRows
private theorem box10569_14_gram17_run0_eq : (box10569_14_gram16_left.bind (run row10569Orientation.signs 2 0x81748173)) = box10569_14_gram17_run0 := by decide +kernel

private theorem box10569_14_gram17_run : box10569_14_gram16_left.bind (run row10569Orientation.signs 2 0x81748173) = box10569_14_gram17_run0 :=
  box10569_14_gram17_run0_eq

def box10569_14_gram17 : Tree 12 := .close 2 0x81748173
private theorem box10569_14_gram17_checked : box10569_14_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram17_run (by decide +kernel)

private def box10569_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram16_right.bind (run row10569Orientation.signs 28 0x43214280218082302130321082ba42b92198a2b692b682b642b6b2968295b29186a0923064b9b9a893a8a38791a4a89490849874a1747183))).map Grid.toRows)
private def box10569_14_gram18_run0 : Option (Grid 12) := box10569_14_gram18_run0Rows.map Grid.ofRows
private theorem box10569_14_gram18_run0_eq : (box10569_14_gram16_right.bind (run row10569Orientation.signs 28 0x43214280218082302130321082ba42b92198a2b692b682b642b6b2968295b29186a0923064b9b9a893a8a38791a4a89490849874a1747183)) = box10569_14_gram18_run0 := by decide +kernel

private theorem box10569_14_gram18_run : box10569_14_gram16_right.bind (run row10569Orientation.signs 28 0x43214280218082302130321082ba42b92198a2b692b682b642b6b2968295b29186a0923064b9b9a893a8a38791a4a89490849874a1747183) = box10569_14_gram18_run0 :=
  box10569_14_gram18_run0_eq

def box10569_14_gram18 : Tree 12 := .close 28 0x43214280218082302130321082ba42b92198a2b692b682b642b6b2968295b29186a0923064b9b9a893a8a38791a4a89490849874a1747183
private theorem box10569_14_gram18_checked : box10569_14_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box10569_14_gram18_run (by decide +kernel)

def box10569_14_gram16 : Tree 12 := .split 18 0x4210a0744031431090a4ba7440314310b7844031431092b6b295b794b984b18440314310 7 8 (58534344819852) box10569_14_gram17 box10569_14_gram18
private theorem box10569_14_gram16_checked : box10569_14_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box10569_14_gram16_run box10569_14_gram16_left_eq box10569_14_gram16_right_eq box10569_14_gram17_checked box10569_14_gram18_checked

private def box10569_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram15_right.bind (run row10569Orientation.signs 5 0x403143104031431090a4))).map Grid.toRows)
private def box10569_14_gram19_run0 : Option (Grid 12) := box10569_14_gram19_run0Rows.map Grid.ofRows
private theorem box10569_14_gram19_run0_eq : (box10569_14_gram15_right.bind (run row10569Orientation.signs 5 0x403143104031431090a4)) = box10569_14_gram19_run0 := by decide +kernel

private theorem box10569_14_gram19_run : box10569_14_gram15_right.bind (run row10569Orientation.signs 5 0x403143104031431090a4) = box10569_14_gram19_run0 :=
  box10569_14_gram19_run0_eq

private def box10569_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram19_run0 0 0 7 8 (58534344819852) false).map Grid.toRows)
private def box10569_14_gram19_left : Option (Grid 12) := box10569_14_gram19_leftRows.map Grid.ofRows
private theorem box10569_14_gram19_left_eq : splitChild? row10569Orientation.signs box10569_14_gram19_run0 0 0 7 8 (58534344819852) false = box10569_14_gram19_left := by decide +kernel

private def box10569_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram19_run0 0 0 7 8 (58534344819852) true).map Grid.toRows)
private def box10569_14_gram19_right : Option (Grid 12) := box10569_14_gram19_rightRows.map Grid.ofRows
private theorem box10569_14_gram19_right_eq : splitChild? row10569Orientation.signs box10569_14_gram19_run0 0 0 7 8 (58534344819852) true = box10569_14_gram19_right := by decide +kernel

private def box10569_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram19_left.bind (run row10569Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box10569_14_gram20_run0 : Option (Grid 12) := box10569_14_gram20_run0Rows.map Grid.ofRows
private theorem box10569_14_gram20_run0_eq : (box10569_14_gram19_left.bind (run row10569Orientation.signs 2 0x81748173)) = box10569_14_gram20_run0 := by decide +kernel

private theorem box10569_14_gram20_run : box10569_14_gram19_left.bind (run row10569Orientation.signs 2 0x81748173) = box10569_14_gram20_run0 :=
  box10569_14_gram20_run0_eq

def box10569_14_gram20 : Tree 12 := .close 2 0x81748173
private theorem box10569_14_gram20_checked : box10569_14_gram20.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram20_run (by decide +kernel)

private def box10569_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram19_right.bind (run row10569Orientation.signs 13 0x8295a0747031923093a8a387ba85a894859490849874a1747183))).map Grid.toRows)
private def box10569_14_gram21_run0 : Option (Grid 12) := box10569_14_gram21_run0Rows.map Grid.ofRows
private theorem box10569_14_gram21_run0_eq : (box10569_14_gram19_right.bind (run row10569Orientation.signs 13 0x8295a0747031923093a8a387ba85a894859490849874a1747183)) = box10569_14_gram21_run0 := by decide +kernel

private theorem box10569_14_gram21_run : box10569_14_gram19_right.bind (run row10569Orientation.signs 13 0x8295a0747031923093a8a387ba85a894859490849874a1747183) = box10569_14_gram21_run0 :=
  box10569_14_gram21_run0_eq

private def box10569_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram21_run0 0 0 4 11 (-50403822783732) false).map Grid.toRows)
private def box10569_14_gram21_left : Option (Grid 12) := box10569_14_gram21_leftRows.map Grid.ofRows
private theorem box10569_14_gram21_left_eq : splitChild? row10569Orientation.signs box10569_14_gram21_run0 0 0 4 11 (-50403822783732) false = box10569_14_gram21_left := by decide +kernel

private def box10569_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram21_run0 0 0 4 11 (-50403822783732) true).map Grid.toRows)
private def box10569_14_gram21_right : Option (Grid 12) := box10569_14_gram21_rightRows.map Grid.ofRows
private theorem box10569_14_gram21_right_eq : splitChild? row10569Orientation.signs box10569_14_gram21_run0 0 0 4 11 (-50403822783732) true = box10569_14_gram21_right := by decide +kernel

private theorem box10569_14_gram22_run : box10569_14_gram21_left.bind (run row10569Orientation.signs 0 0x0) = box10569_14_gram21_left :=
  run_from_zero row10569Orientation.signs 0 box10569_14_gram21_left

private def box10569_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram21_left 0 0 7 8 (71442757814441) false).map Grid.toRows)
private def box10569_14_gram22_left : Option (Grid 12) := box10569_14_gram22_leftRows.map Grid.ofRows
private theorem box10569_14_gram22_left_eq : splitChild? row10569Orientation.signs box10569_14_gram21_left 0 0 7 8 (71442757814441) false = box10569_14_gram22_left := by decide +kernel

private def box10569_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram21_left 0 0 7 8 (71442757814441) true).map Grid.toRows)
private def box10569_14_gram22_right : Option (Grid 12) := box10569_14_gram22_rightRows.map Grid.ofRows
private theorem box10569_14_gram22_right_eq : splitChild? row10569Orientation.signs box10569_14_gram21_left 0 0 7 8 (71442757814441) true = box10569_14_gram22_right := by decide +kernel

private def box10569_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram22_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_14_gram23_run0 : Option (Grid 12) := box10569_14_gram23_run0Rows.map Grid.ofRows
private theorem box10569_14_gram23_run0_eq : (box10569_14_gram22_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_14_gram23_run0 := by decide +kernel

private theorem box10569_14_gram23_run : box10569_14_gram22_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_14_gram23_run0 :=
  box10569_14_gram23_run0_eq

def box10569_14_gram23 : Tree 12 := .close 2 0x30414387
private theorem box10569_14_gram23_checked : box10569_14_gram23.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram23_run (by decide +kernel)

private def box10569_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram22_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_14_gram24_run0 : Option (Grid 12) := box10569_14_gram24_run0Rows.map Grid.ofRows
private theorem box10569_14_gram24_run0_eq : (box10569_14_gram22_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_14_gram24_run0 := by decide +kernel

private theorem box10569_14_gram24_run : box10569_14_gram22_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_14_gram24_run0 :=
  box10569_14_gram24_run0_eq

def box10569_14_gram24 : Tree 12 := .close 2 0x30414387
private theorem box10569_14_gram24_checked : box10569_14_gram24.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box10569_14_gram24_run (by decide +kernel)

def box10569_14_gram22 : Tree 12 := .split 0 0x0 7 8 (71442757814441) box10569_14_gram23 box10569_14_gram24
private theorem box10569_14_gram22_checked : box10569_14_gram22.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box10569_14_gram22_run box10569_14_gram22_left_eq box10569_14_gram22_right_eq box10569_14_gram23_checked box10569_14_gram24_checked

private def box10569_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram21_right.bind (run row10569Orientation.signs 32 0x2180213081208210321021a88296a2b592b1b2a182a12130321021a882b6ba85a285b1a4b2a182a02130321085ba21ba8296a2b5ba85b17486ba85bab2a6b1a5ba94b794b984b784b184))).map Grid.toRows)
private def box10569_14_gram25_run0 : Option (Grid 12) := box10569_14_gram25_run0Rows.map Grid.ofRows
private theorem box10569_14_gram25_run0_eq : (box10569_14_gram21_right.bind (run row10569Orientation.signs 32 0x2180213081208210321021a88296a2b592b1b2a182a12130321021a882b6ba85a285b1a4b2a182a02130321085ba21ba8296a2b5ba85b17486ba85bab2a6b1a5ba94b794b984b784b184)) = box10569_14_gram25_run0 := by decide +kernel

private def box10569_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram25_run0.bind (run row10569Orientation.signs 5 0x21802130812082103210))).map Grid.toRows)
private def box10569_14_gram25_run32 : Option (Grid 12) := box10569_14_gram25_run32Rows.map Grid.ofRows
private theorem box10569_14_gram25_run32_eq : (box10569_14_gram25_run0.bind (run row10569Orientation.signs 5 0x21802130812082103210)) = box10569_14_gram25_run32 := by decide +kernel

private theorem box10569_14_gram25_run : box10569_14_gram21_right.bind (run row10569Orientation.signs 37 0x2180213081208210321021a88296a2b592b1b2a182a12130321021a882b6ba85a285b1a4b2a182a02130321085ba21ba8296a2b5ba85b17486ba85bab2a6b1a5ba94b794b984b784b184) = box10569_14_gram25_run32 :=
  run_from_eq row10569Orientation.signs 32 5 0x2180213081208210321021a88296a2b592b1b2a182a12130321021a882b6ba85a285b1a4b2a182a02130321085ba21ba8296a2b5ba85b17486ba85bab2a6b1a5ba94b794b984b784b184 box10569_14_gram25_run0_eq (box10569_14_gram25_run32_eq)

def box10569_14_gram25 : Tree 12 := .close 37 0x2180213081208210321021a88296a2b592b1b2a182a12130321021a882b6ba85a285b1a4b2a182a02130321085ba21ba8296a2b5ba85b17486ba85bab2a6b1a5ba94b794b984b784b184
private theorem box10569_14_gram25_checked : box10569_14_gram25.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box10569_14_gram25_run (by decide +kernel)

def box10569_14_gram21 : Tree 12 := .split 13 0x8295a0747031923093a8a387ba85a894859490849874a1747183 4 11 (-50403822783732) box10569_14_gram22 box10569_14_gram25
private theorem box10569_14_gram21_checked : box10569_14_gram21.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram21_run box10569_14_gram21_left_eq box10569_14_gram21_right_eq box10569_14_gram22_checked box10569_14_gram25_checked

def box10569_14_gram19 : Tree 12 := .split 5 0x403143104031431090a4 7 8 (58534344819852) box10569_14_gram20 box10569_14_gram21
private theorem box10569_14_gram19_checked : box10569_14_gram19.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram19_run box10569_14_gram19_left_eq box10569_14_gram19_right_eq box10569_14_gram20_checked box10569_14_gram21_checked

def box10569_14_gram15 : Tree 12 := .split 7 0x987470834381803198a781748173 4 11 (-72029283308754) box10569_14_gram16 box10569_14_gram19
private theorem box10569_14_gram15_checked : box10569_14_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box10569_14_gram15_run box10569_14_gram15_left_eq box10569_14_gram15_right_eq box10569_14_gram16_checked box10569_14_gram19_checked

private def box10569_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram14_right.bind (run row10569Orientation.signs 2 0x98744380))).map Grid.toRows)
private def box10569_14_gram26_run0 : Option (Grid 12) := box10569_14_gram26_run0Rows.map Grid.ofRows
private theorem box10569_14_gram26_run0_eq : (box10569_14_gram14_right.bind (run row10569Orientation.signs 2 0x98744380)) = box10569_14_gram26_run0 := by decide +kernel

private theorem box10569_14_gram26_run : box10569_14_gram14_right.bind (run row10569Orientation.signs 2 0x98744380) = box10569_14_gram26_run0 :=
  box10569_14_gram26_run0_eq

private def box10569_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram26_run0 0 0 4 11 (-72029283308754) false).map Grid.toRows)
private def box10569_14_gram26_left : Option (Grid 12) := box10569_14_gram26_leftRows.map Grid.ofRows
private theorem box10569_14_gram26_left_eq : splitChild? row10569Orientation.signs box10569_14_gram26_run0 0 0 4 11 (-72029283308754) false = box10569_14_gram26_left := by decide +kernel

private def box10569_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram26_run0 0 0 4 11 (-72029283308754) true).map Grid.toRows)
private def box10569_14_gram26_right : Option (Grid 12) := box10569_14_gram26_rightRows.map Grid.ofRows
private theorem box10569_14_gram26_right_eq : splitChild? row10569Orientation.signs box10569_14_gram26_run0 0 0 4 11 (-72029283308754) true = box10569_14_gram26_right := by decide +kernel

private theorem box10569_14_gram27_run : box10569_14_gram26_left.bind (run row10569Orientation.signs 0 0x0) = box10569_14_gram26_left :=
  run_from_zero row10569Orientation.signs 0 box10569_14_gram26_left

private def box10569_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram26_left 0 0 7 8 (109009276990530) false).map Grid.toRows)
private def box10569_14_gram27_left : Option (Grid 12) := box10569_14_gram27_leftRows.map Grid.ofRows
private theorem box10569_14_gram27_left_eq : splitChild? row10569Orientation.signs box10569_14_gram26_left 0 0 7 8 (109009276990530) false = box10569_14_gram27_left := by decide +kernel

private def box10569_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram26_left 0 0 7 8 (109009276990530) true).map Grid.toRows)
private def box10569_14_gram27_right : Option (Grid 12) := box10569_14_gram27_rightRows.map Grid.ofRows
private theorem box10569_14_gram27_right_eq : splitChild? row10569Orientation.signs box10569_14_gram26_left 0 0 7 8 (109009276990530) true = box10569_14_gram27_right := by decide +kernel

private def box10569_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram27_left.bind (run row10569Orientation.signs 7 0xb791b7a8987498a7b184a8748174))).map Grid.toRows)
private def box10569_14_gram28_run0 : Option (Grid 12) := box10569_14_gram28_run0Rows.map Grid.ofRows
private theorem box10569_14_gram28_run0_eq : (box10569_14_gram27_left.bind (run row10569Orientation.signs 7 0xb791b7a8987498a7b184a8748174)) = box10569_14_gram28_run0 := by decide +kernel

private theorem box10569_14_gram28_run : box10569_14_gram27_left.bind (run row10569Orientation.signs 7 0xb791b7a8987498a7b184a8748174) = box10569_14_gram28_run0 :=
  box10569_14_gram28_run0_eq

private def box10569_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram28_run0 0 0 4 11 (-93654743833776) false).map Grid.toRows)
private def box10569_14_gram28_left : Option (Grid 12) := box10569_14_gram28_leftRows.map Grid.ofRows
private theorem box10569_14_gram28_left_eq : splitChild? row10569Orientation.signs box10569_14_gram28_run0 0 0 4 11 (-93654743833776) false = box10569_14_gram28_left := by decide +kernel

private def box10569_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram28_run0 0 0 4 11 (-93654743833776) true).map Grid.toRows)
private def box10569_14_gram28_right : Option (Grid 12) := box10569_14_gram28_rightRows.map Grid.ofRows
private theorem box10569_14_gram28_right_eq : splitChild? row10569Orientation.signs box10569_14_gram28_run0 0 0 4 11 (-93654743833776) true = box10569_14_gram28_right := by decide +kernel

private def box10569_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram28_left.bind (run row10569Orientation.signs 27 0x8431432042b940b892b6b084b062b291b96121306120321021b960a8619892b642b661a4b29186ba64b992b6b295ba94b984b184b174))).map Grid.toRows)
private def box10569_14_gram29_run0 : Option (Grid 12) := box10569_14_gram29_run0Rows.map Grid.ofRows
private theorem box10569_14_gram29_run0_eq : (box10569_14_gram28_left.bind (run row10569Orientation.signs 27 0x8431432042b940b892b6b084b062b291b96121306120321021b960a8619892b642b661a4b29186ba64b992b6b295ba94b984b184b174)) = box10569_14_gram29_run0 := by decide +kernel

private theorem box10569_14_gram29_run : box10569_14_gram28_left.bind (run row10569Orientation.signs 27 0x8431432042b940b892b6b084b062b291b96121306120321021b960a8619892b642b661a4b29186ba64b992b6b295ba94b984b184b174) = box10569_14_gram29_run0 :=
  box10569_14_gram29_run0_eq

def box10569_14_gram29 : Tree 12 := .close 27 0x8431432042b940b892b6b084b062b291b96121306120321021b960a8619892b642b661a4b29186ba64b992b6b295ba94b984b184b174
private theorem box10569_14_gram29_checked : box10569_14_gram29.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram29_run (by decide +kernel)

private theorem box10569_14_gram30_run : box10569_14_gram28_right.bind (run row10569Orientation.signs 0 0x0) = box10569_14_gram28_right :=
  run_from_zero row10569Orientation.signs 0 box10569_14_gram28_right

private def box10569_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram28_right 0 0 7 8 (96680223899780) false).map Grid.toRows)
private def box10569_14_gram30_left : Option (Grid 12) := box10569_14_gram30_leftRows.map Grid.ofRows
private theorem box10569_14_gram30_left_eq : splitChild? row10569Orientation.signs box10569_14_gram28_right 0 0 7 8 (96680223899780) false = box10569_14_gram30_left := by decide +kernel

private def box10569_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram28_right 0 0 7 8 (96680223899780) true).map Grid.toRows)
private def box10569_14_gram30_right : Option (Grid 12) := box10569_14_gram30_rightRows.map Grid.ofRows
private theorem box10569_14_gram30_right_eq : splitChild? row10569Orientation.signs box10569_14_gram28_right 0 0 7 8 (96680223899780) true = box10569_14_gram30_right := by decide +kernel

private def box10569_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram30_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_14_gram31_run0 : Option (Grid 12) := box10569_14_gram31_run0Rows.map Grid.ofRows
private theorem box10569_14_gram31_run0_eq : (box10569_14_gram30_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_14_gram31_run0 := by decide +kernel

private theorem box10569_14_gram31_run : box10569_14_gram30_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_14_gram31_run0 :=
  box10569_14_gram31_run0_eq

def box10569_14_gram31 : Tree 12 := .close 2 0x30414387
private theorem box10569_14_gram31_checked : box10569_14_gram31.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram31_run (by decide +kernel)

private def box10569_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram30_right.bind (run row10569Orientation.signs 32 0x219892b682b6b29681747183814392b1b271827186a072407230213043104210b198b2967084817472a3718382738143a0437043803140313240923072304310421090849374817472a342a380a371837083a041803140314310438791a490a4a17481747183403143a8a3874387b984b784a874987481747183))).map Grid.toRows)
private def box10569_14_gram32_run0 : Option (Grid 12) := box10569_14_gram32_run0Rows.map Grid.ofRows
private theorem box10569_14_gram32_run0_eq : (box10569_14_gram30_right.bind (run row10569Orientation.signs 32 0x219892b682b6b29681747183814392b1b271827186a072407230213043104210b198b2967084817472a3718382738143a0437043803140313240923072304310421090849374817472a342a380a371837083a041803140314310438791a490a4a17481747183403143a8a3874387b984b784a874987481747183)) = box10569_14_gram32_run0 := by decide +kernel

private def box10569_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram32_run0.bind (run row10569Orientation.signs 29 0x219892b682b6b29681747183814392b1b271827186a072407230213043104210b198b2967084817472a3718382738143a0437043803140313240))).map Grid.toRows)
private def box10569_14_gram32_run32 : Option (Grid 12) := box10569_14_gram32_run32Rows.map Grid.ofRows
private theorem box10569_14_gram32_run32_eq : (box10569_14_gram32_run0.bind (run row10569Orientation.signs 29 0x219892b682b6b29681747183814392b1b271827186a072407230213043104210b198b2967084817472a3718382738143a0437043803140313240)) = box10569_14_gram32_run32 := by decide +kernel

private theorem box10569_14_gram32_run : box10569_14_gram30_right.bind (run row10569Orientation.signs 61 0x219892b682b6b29681747183814392b1b271827186a072407230213043104210b198b2967084817472a3718382738143a0437043803140313240923072304310421090849374817472a342a380a371837083a041803140314310438791a490a4a17481747183403143a8a3874387b984b784a874987481747183) = box10569_14_gram32_run32 :=
  run_from_eq row10569Orientation.signs 32 29 0x219892b682b6b29681747183814392b1b271827186a072407230213043104210b198b2967084817472a3718382738143a0437043803140313240923072304310421090849374817472a342a380a371837083a041803140314310438791a490a4a17481747183403143a8a3874387b984b784a874987481747183 box10569_14_gram32_run0_eq (box10569_14_gram32_run32_eq)

def box10569_14_gram32 : Tree 12 := .close 61 0x219892b682b6b29681747183814392b1b271827186a072407230213043104210b198b2967084817472a3718382738143a0437043803140313240923072304310421090849374817472a342a380a371837083a041803140314310438791a490a4a17481747183403143a8a3874387b984b784a874987481747183
private theorem box10569_14_gram32_checked : box10569_14_gram32.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box10569_14_gram32_run (by decide +kernel)

def box10569_14_gram30 : Tree 12 := .split 0 0x0 7 8 (96680223899780) box10569_14_gram31 box10569_14_gram32
private theorem box10569_14_gram30_checked : box10569_14_gram30.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram30_run box10569_14_gram30_left_eq box10569_14_gram30_right_eq box10569_14_gram31_checked box10569_14_gram32_checked

def box10569_14_gram28 : Tree 12 := .split 7 0xb791b7a8987498a7b184a8748174 4 11 (-93654743833776) box10569_14_gram29 box10569_14_gram30
private theorem box10569_14_gram28_checked : box10569_14_gram28.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box10569_14_gram28_run box10569_14_gram28_left_eq box10569_14_gram28_right_eq box10569_14_gram29_checked box10569_14_gram30_checked

private def box10569_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram27_right.bind (run row10569Orientation.signs 15 0xb0a6a04193a893a7a1747183a38787a3632075a860a8a38798748174a873))).map Grid.toRows)
private def box10569_14_gram33_run0 : Option (Grid 12) := box10569_14_gram33_run0Rows.map Grid.ofRows
private theorem box10569_14_gram33_run0_eq : (box10569_14_gram27_right.bind (run row10569Orientation.signs 15 0xb0a6a04193a893a7a1747183a38787a3632075a860a8a38798748174a873)) = box10569_14_gram33_run0 := by decide +kernel

private theorem box10569_14_gram33_run : box10569_14_gram27_right.bind (run row10569Orientation.signs 15 0xb0a6a04193a893a7a1747183a38787a3632075a860a8a38798748174a873) = box10569_14_gram33_run0 :=
  box10569_14_gram33_run0_eq

private def box10569_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram33_run0 0 0 4 11 (-93654743833776) false).map Grid.toRows)
private def box10569_14_gram33_left : Option (Grid 12) := box10569_14_gram33_leftRows.map Grid.ofRows
private theorem box10569_14_gram33_left_eq : splitChild? row10569Orientation.signs box10569_14_gram33_run0 0 0 4 11 (-93654743833776) false = box10569_14_gram33_left := by decide +kernel

private def box10569_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram33_run0 0 0 4 11 (-93654743833776) true).map Grid.toRows)
private def box10569_14_gram33_right : Option (Grid 12) := box10569_14_gram33_rightRows.map Grid.ofRows
private theorem box10569_14_gram33_right_eq : splitChild? row10569Orientation.signs box10569_14_gram33_run0 0 0 4 11 (-93654743833776) true = box10569_14_gram33_right := by decide +kernel

private def box10569_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram33_left.bind (run row10569Orientation.signs 30 0x3290923090a487a39031403193a893a7a397439793a893a7a397438790a487a393a893a7a397a04193a893a7a39791a4a174718393a893a7a39787a3))).map Grid.toRows)
private def box10569_14_gram34_run0 : Option (Grid 12) := box10569_14_gram34_run0Rows.map Grid.ofRows
private theorem box10569_14_gram34_run0_eq : (box10569_14_gram33_left.bind (run row10569Orientation.signs 30 0x3290923090a487a39031403193a893a7a397439793a893a7a397438790a487a393a893a7a397a04193a893a7a39791a4a174718393a893a7a39787a3)) = box10569_14_gram34_run0 := by decide +kernel

private theorem box10569_14_gram34_run : box10569_14_gram33_left.bind (run row10569Orientation.signs 30 0x3290923090a487a39031403193a893a7a397439793a893a7a397438790a487a393a893a7a397a04193a893a7a39791a4a174718393a893a7a39787a3) = box10569_14_gram34_run0 :=
  box10569_14_gram34_run0_eq

private def box10569_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram34_run0 0 0 4 11 (-104467474096287) false).map Grid.toRows)
private def box10569_14_gram34_left : Option (Grid 12) := box10569_14_gram34_leftRows.map Grid.ofRows
private theorem box10569_14_gram34_left_eq : splitChild? row10569Orientation.signs box10569_14_gram34_run0 0 0 4 11 (-104467474096287) false = box10569_14_gram34_left := by decide +kernel

private def box10569_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram34_run0 0 0 4 11 (-104467474096287) true).map Grid.toRows)
private def box10569_14_gram34_right : Option (Grid 12) := box10569_14_gram34_rightRows.map Grid.ofRows
private theorem box10569_14_gram34_right_eq : splitChild? row10569Orientation.signs box10569_14_gram34_run0 0 0 4 11 (-104467474096287) true = box10569_14_gram34_right := by decide +kernel

private def box10569_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram34_left.bind (run row10569Orientation.signs 3 0xb741b1842130))).map Grid.toRows)
private def box10569_14_gram35_run0 : Option (Grid 12) := box10569_14_gram35_run0Rows.map Grid.ofRows
private theorem box10569_14_gram35_run0_eq : (box10569_14_gram34_left.bind (run row10569Orientation.signs 3 0xb741b1842130)) = box10569_14_gram35_run0 := by decide +kernel

private theorem box10569_14_gram35_run : box10569_14_gram34_left.bind (run row10569Orientation.signs 3 0xb741b1842130) = box10569_14_gram35_run0 :=
  box10569_14_gram35_run0_eq

private def box10569_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram35_run0 0 0 7 8 (117395511390493) false).map Grid.toRows)
private def box10569_14_gram35_left : Option (Grid 12) := box10569_14_gram35_leftRows.map Grid.ofRows
private theorem box10569_14_gram35_left_eq : splitChild? row10569Orientation.signs box10569_14_gram35_run0 0 0 7 8 (117395511390493) false = box10569_14_gram35_left := by decide +kernel

private def box10569_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram35_run0 0 0 7 8 (117395511390493) true).map Grid.toRows)
private def box10569_14_gram35_right : Option (Grid 12) := box10569_14_gram35_rightRows.map Grid.ofRows
private theorem box10569_14_gram35_right_eq : splitChild? row10569Orientation.signs box10569_14_gram35_run0 0 0 7 8 (117395511390493) true = box10569_14_gram35_right := by decide +kernel

private def box10569_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram35_left.bind (run row10569Orientation.signs 19 0x21b992b6b296b984987492b1b971b2719230723098a793a7a38772b5b784b184a87481747083))).map Grid.toRows)
private def box10569_14_gram36_run0 : Option (Grid 12) := box10569_14_gram36_run0Rows.map Grid.ofRows
private theorem box10569_14_gram36_run0_eq : (box10569_14_gram35_left.bind (run row10569Orientation.signs 19 0x21b992b6b296b984987492b1b971b2719230723098a793a7a38772b5b784b184a87481747083)) = box10569_14_gram36_run0 := by decide +kernel

private theorem box10569_14_gram36_run : box10569_14_gram35_left.bind (run row10569Orientation.signs 19 0x21b992b6b296b984987492b1b971b2719230723098a793a7a38772b5b784b184a87481747083) = box10569_14_gram36_run0 :=
  box10569_14_gram36_run0_eq

def box10569_14_gram36 : Tree 12 := .close 19 0x21b992b6b296b984987492b1b971b2719230723098a793a7a38772b5b784b184a87481747083
private theorem box10569_14_gram36_checked : box10569_14_gram36.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram36_run (by decide +kernel)

private def box10569_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram35_right.bind (run row10569Orientation.signs 32 0x312032ba21b9b3a8a39792b6b296a2b5ba94b984b293926392b1b29163903290923063bab9a8b3a893a860a8b19893a7a387b2a698a491a481a4ba94ba84b984b1849874a17481747183a873))).map Grid.toRows)
private def box10569_14_gram37_run0 : Option (Grid 12) := box10569_14_gram37_run0Rows.map Grid.ofRows
private theorem box10569_14_gram37_run0_eq : (box10569_14_gram35_right.bind (run row10569Orientation.signs 32 0x312032ba21b9b3a8a39792b6b296a2b5ba94b984b293926392b1b29163903290923063bab9a8b3a893a860a8b19893a7a387b2a698a491a481a4ba94ba84b984b1849874a17481747183a873)) = box10569_14_gram37_run0 := by decide +kernel

private def box10569_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram37_run0.bind (run row10569Orientation.signs 6 0x312032ba21b9b3a8a39792b6))).map Grid.toRows)
private def box10569_14_gram37_run32 : Option (Grid 12) := box10569_14_gram37_run32Rows.map Grid.ofRows
private theorem box10569_14_gram37_run32_eq : (box10569_14_gram37_run0.bind (run row10569Orientation.signs 6 0x312032ba21b9b3a8a39792b6)) = box10569_14_gram37_run32 := by decide +kernel

private theorem box10569_14_gram37_run : box10569_14_gram35_right.bind (run row10569Orientation.signs 38 0x312032ba21b9b3a8a39792b6b296a2b5ba94b984b293926392b1b29163903290923063bab9a8b3a893a860a8b19893a7a387b2a698a491a481a4ba94ba84b984b1849874a17481747183a873) = box10569_14_gram37_run32 :=
  run_from_eq row10569Orientation.signs 32 6 0x312032ba21b9b3a8a39792b6b296a2b5ba94b984b293926392b1b29163903290923063bab9a8b3a893a860a8b19893a7a387b2a698a491a481a4ba94ba84b984b1849874a17481747183a873 box10569_14_gram37_run0_eq (box10569_14_gram37_run32_eq)

def box10569_14_gram37 : Tree 12 := .close 38 0x312032ba21b9b3a8a39792b6b296a2b5ba94b984b293926392b1b29163903290923063bab9a8b3a893a860a8b19893a7a387b2a698a491a481a4ba94ba84b984b1849874a17481747183a873
private theorem box10569_14_gram37_checked : box10569_14_gram37.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box10569_14_gram37_run (by decide +kernel)

def box10569_14_gram35 : Tree 12 := .split 3 0xb741b1842130 7 8 (117395511390493) box10569_14_gram36 box10569_14_gram37
private theorem box10569_14_gram35_checked : box10569_14_gram35.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box10569_14_gram35_run box10569_14_gram35_left_eq box10569_14_gram35_right_eq box10569_14_gram36_checked box10569_14_gram37_checked

private def box10569_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram34_right.bind (run row10569Orientation.signs 7 0xb79185bab2a6ba94b984b1842130))).map Grid.toRows)
private def box10569_14_gram38_run0 : Option (Grid 12) := box10569_14_gram38_run0Rows.map Grid.ofRows
private theorem box10569_14_gram38_run0_eq : (box10569_14_gram34_right.bind (run row10569Orientation.signs 7 0xb79185bab2a6ba94b984b1842130)) = box10569_14_gram38_run0 := by decide +kernel

private theorem box10569_14_gram38_run : box10569_14_gram34_right.bind (run row10569Orientation.signs 7 0xb79185bab2a6ba94b984b1842130) = box10569_14_gram38_run0 :=
  box10569_14_gram38_run0_eq

private def box10569_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram38_run0 0 0 7 8 (117395511390493) false).map Grid.toRows)
private def box10569_14_gram38_left : Option (Grid 12) := box10569_14_gram38_leftRows.map Grid.ofRows
private theorem box10569_14_gram38_left_eq : splitChild? row10569Orientation.signs box10569_14_gram38_run0 0 0 7 8 (117395511390493) false = box10569_14_gram38_left := by decide +kernel

private def box10569_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram38_run0 0 0 7 8 (117395511390493) true).map Grid.toRows)
private def box10569_14_gram38_right : Option (Grid 12) := box10569_14_gram38_rightRows.map Grid.ofRows
private theorem box10569_14_gram38_right_eq : splitChild? row10569Orientation.signs box10569_14_gram38_run0 0 0 7 8 (117395511390493) true = box10569_14_gram38_right := by decide +kernel

private def box10569_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram38_left.bind (run row10569Orientation.signs 22 0x312032ba21b992b6b296a2b5ba94b984987492b1b971b2717230b38772b598a4b784b184a874817471837083))).map Grid.toRows)
private def box10569_14_gram39_run0 : Option (Grid 12) := box10569_14_gram39_run0Rows.map Grid.ofRows
private theorem box10569_14_gram39_run0_eq : (box10569_14_gram38_left.bind (run row10569Orientation.signs 22 0x312032ba21b992b6b296a2b5ba94b984987492b1b971b2717230b38772b598a4b784b184a874817471837083)) = box10569_14_gram39_run0 := by decide +kernel

private theorem box10569_14_gram39_run : box10569_14_gram38_left.bind (run row10569Orientation.signs 22 0x312032ba21b992b6b296a2b5ba94b984987492b1b971b2717230b38772b598a4b784b184a874817471837083) = box10569_14_gram39_run0 :=
  box10569_14_gram39_run0_eq

def box10569_14_gram39 : Tree 12 := .close 22 0x312032ba21b992b6b296a2b5ba94b984987492b1b971b2717230b38772b598a4b784b184a874817471837083
private theorem box10569_14_gram39_checked : box10569_14_gram39.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram39_run (by decide +kernel)

private def box10569_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram38_right.bind (run row10569Orientation.signs 28 0xb062605260a850a865a3b2a3b04340316390329086ba85ba63ba53bab3a893a863a853a843a860a8a3874387a2b5ba94ba84b9849874a873))).map Grid.toRows)
private def box10569_14_gram40_run0 : Option (Grid 12) := box10569_14_gram40_run0Rows.map Grid.ofRows
private theorem box10569_14_gram40_run0_eq : (box10569_14_gram38_right.bind (run row10569Orientation.signs 28 0xb062605260a850a865a3b2a3b04340316390329086ba85ba63ba53bab3a893a863a853a843a860a8a3874387a2b5ba94ba84b9849874a873)) = box10569_14_gram40_run0 := by decide +kernel

private theorem box10569_14_gram40_run : box10569_14_gram38_right.bind (run row10569Orientation.signs 28 0xb062605260a850a865a3b2a3b04340316390329086ba85ba63ba53bab3a893a863a853a843a860a8a3874387a2b5ba94ba84b9849874a873) = box10569_14_gram40_run0 :=
  box10569_14_gram40_run0_eq

def box10569_14_gram40 : Tree 12 := .close 28 0xb062605260a850a865a3b2a3b04340316390329086ba85ba63ba53bab3a893a863a853a843a860a8a3874387a2b5ba94ba84b9849874a873
private theorem box10569_14_gram40_checked : box10569_14_gram40.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box10569_14_gram40_run (by decide +kernel)

def box10569_14_gram38 : Tree 12 := .split 7 0xb79185bab2a6ba94b984b1842130 7 8 (117395511390493) box10569_14_gram39 box10569_14_gram40
private theorem box10569_14_gram38_checked : box10569_14_gram38.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram38_run box10569_14_gram38_left_eq box10569_14_gram38_right_eq box10569_14_gram39_checked box10569_14_gram40_checked

def box10569_14_gram34 : Tree 12 := .split 30 0x3290923090a487a39031403193a893a7a397439793a893a7a397438790a487a393a893a7a397a04193a893a7a39791a4a174718393a893a7a39787a3 4 11 (-104467474096287) box10569_14_gram35 box10569_14_gram38
private theorem box10569_14_gram34_checked : box10569_14_gram34.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box10569_14_gram34_run box10569_14_gram34_left_eq box10569_14_gram34_right_eq box10569_14_gram35_checked box10569_14_gram38_checked

private def box10569_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram33_right.bind (run row10569Orientation.signs 32 0x40313290923053a8a397439790a4723093a893a7a39780a370839031403193a893a7a39787a3a04193a893a7a397a174718393a893a7a397438790a487a393a893a7a39793a893a7a397439793a893a7a39793a893a7a39785ba93a893a7a397b2a691a4ba94b984b784))).map Grid.toRows)
private def box10569_14_gram41_run0 : Option (Grid 12) := box10569_14_gram41_run0Rows.map Grid.ofRows
private theorem box10569_14_gram41_run0_eq : (box10569_14_gram33_right.bind (run row10569Orientation.signs 32 0x40313290923053a8a397439790a4723093a893a7a39780a370839031403193a893a7a39787a3a04193a893a7a397a174718393a893a7a397438790a487a393a893a7a39793a893a7a397439793a893a7a39793a893a7a39785ba93a893a7a397b2a691a4ba94b984b784)) = box10569_14_gram41_run0 := by decide +kernel

private def box10569_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram41_run0.bind (run row10569Orientation.signs 21 0x40313290923053a8a397439790a4723093a893a7a39780a370839031403193a893a7a39787a3a04193a8))).map Grid.toRows)
private def box10569_14_gram41_run32 : Option (Grid 12) := box10569_14_gram41_run32Rows.map Grid.ofRows
private theorem box10569_14_gram41_run32_eq : (box10569_14_gram41_run0.bind (run row10569Orientation.signs 21 0x40313290923053a8a397439790a4723093a893a7a39780a370839031403193a893a7a39787a3a04193a8)) = box10569_14_gram41_run32 := by decide +kernel

private theorem box10569_14_gram41_run : box10569_14_gram33_right.bind (run row10569Orientation.signs 53 0x40313290923053a8a397439790a4723093a893a7a39780a370839031403193a893a7a39787a3a04193a893a7a397a174718393a893a7a397438790a487a393a893a7a39793a893a7a397439793a893a7a39793a893a7a39785ba93a893a7a397b2a691a4ba94b984b784) = box10569_14_gram41_run32 :=
  run_from_eq row10569Orientation.signs 32 21 0x40313290923053a8a397439790a4723093a893a7a39780a370839031403193a893a7a39787a3a04193a893a7a397a174718393a893a7a397438790a487a393a893a7a39793a893a7a397439793a893a7a39793a893a7a39785ba93a893a7a397b2a691a4ba94b984b784 box10569_14_gram41_run0_eq (box10569_14_gram41_run32_eq)

private def box10569_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram41_run32 0 0 4 11 (-82842013571265) false).map Grid.toRows)
private def box10569_14_gram41_left : Option (Grid 12) := box10569_14_gram41_leftRows.map Grid.ofRows
private theorem box10569_14_gram41_left_eq : splitChild? row10569Orientation.signs box10569_14_gram41_run32 0 0 4 11 (-82842013571265) false = box10569_14_gram41_left := by decide +kernel

private def box10569_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram41_run32 0 0 4 11 (-82842013571265) true).map Grid.toRows)
private def box10569_14_gram41_right : Option (Grid 12) := box10569_14_gram41_rightRows.map Grid.ofRows
private theorem box10569_14_gram41_right_eq : splitChild? row10569Orientation.signs box10569_14_gram41_run32 0 0 4 11 (-82842013571265) true = box10569_14_gram41_right := by decide +kernel

private def box10569_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram41_left.bind (run row10569Orientation.signs 32 0xb42042b840b8b29892b642b682a686a2b042b2a082a042a042b6a2b5b0a2b062b2a082b6a2b5b2a3b062b2a132a0a28582b6a2b5b2a382a032a0a2b5b27172a882a082a38230213032a0a2b586ba85ba64b9b3a8b2a698b4ba94b794b184b084))).map Grid.toRows)
private def box10569_14_gram42_run0 : Option (Grid 12) := box10569_14_gram42_run0Rows.map Grid.ofRows
private theorem box10569_14_gram42_run0_eq : (box10569_14_gram41_left.bind (run row10569Orientation.signs 32 0xb42042b840b8b29892b642b682a686a2b042b2a082a042a042b6a2b5b0a2b062b2a082b6a2b5b2a3b062b2a132a0a28582b6a2b5b2a382a032a0a2b5b27172a882a082a38230213032a0a2b586ba85ba64b9b3a8b2a698b4ba94b794b184b084)) = box10569_14_gram42_run0 := by decide +kernel

private def box10569_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram42_run0.bind (run row10569Orientation.signs 16 0xb42042b840b8b29892b642b682a686a2b042b2a082a042a042b6a2b5b0a2b062))).map Grid.toRows)
private def box10569_14_gram42_run32 : Option (Grid 12) := box10569_14_gram42_run32Rows.map Grid.ofRows
private theorem box10569_14_gram42_run32_eq : (box10569_14_gram42_run0.bind (run row10569Orientation.signs 16 0xb42042b840b8b29892b642b682a686a2b042b2a082a042a042b6a2b5b0a2b062)) = box10569_14_gram42_run32 := by decide +kernel

private theorem box10569_14_gram42_run : box10569_14_gram41_left.bind (run row10569Orientation.signs 48 0xb42042b840b8b29892b642b682a686a2b042b2a082a042a042b6a2b5b0a2b062b2a082b6a2b5b2a3b062b2a132a0a28582b6a2b5b2a382a032a0a2b5b27172a882a082a38230213032a0a2b586ba85ba64b9b3a8b2a698b4ba94b794b184b084) = box10569_14_gram42_run32 :=
  run_from_eq row10569Orientation.signs 32 16 0xb42042b840b8b29892b642b682a686a2b042b2a082a042a042b6a2b5b0a2b062b2a082b6a2b5b2a3b062b2a132a0a28582b6a2b5b2a382a032a0a2b5b27172a882a082a38230213032a0a2b586ba85ba64b9b3a8b2a698b4ba94b794b184b084 box10569_14_gram42_run0_eq (box10569_14_gram42_run32_eq)

def box10569_14_gram42 : Tree 12 := .close 48 0xb42042b840b8b29892b642b682a686a2b042b2a082a042a042b6a2b5b0a2b062b2a082b6a2b5b2a3b062b2a132a0a28582b6a2b5b2a382a032a0a2b5b27172a882a082a38230213032a0a2b586ba85ba64b9b3a8b2a698b4ba94b794b184b084
private theorem box10569_14_gram42_checked : box10569_14_gram42.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram42_run (by decide +kernel)

private def box10569_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram41_right.bind (run row10569Orientation.signs 19 0xa82082a6a2b5b2a332a082b6a2b5b2a3a25332a086ba53ba53b9b387a2b5ba94b794b984b784))).map Grid.toRows)
private def box10569_14_gram43_run0 : Option (Grid 12) := box10569_14_gram43_run0Rows.map Grid.ofRows
private theorem box10569_14_gram43_run0_eq : (box10569_14_gram41_right.bind (run row10569Orientation.signs 19 0xa82082a6a2b5b2a332a082b6a2b5b2a3a25332a086ba53ba53b9b387a2b5ba94b794b984b784)) = box10569_14_gram43_run0 := by decide +kernel

private theorem box10569_14_gram43_run : box10569_14_gram41_right.bind (run row10569Orientation.signs 19 0xa82082a6a2b5b2a332a082b6a2b5b2a3a25332a086ba53ba53b9b387a2b5ba94b794b984b784) = box10569_14_gram43_run0 :=
  box10569_14_gram43_run0_eq

def box10569_14_gram43 : Tree 12 := .close 19 0xa82082a6a2b5b2a332a082b6a2b5b2a3a25332a086ba53ba53b9b387a2b5ba94b794b984b784
private theorem box10569_14_gram43_checked : box10569_14_gram43.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box10569_14_gram43_run (by decide +kernel)

def box10569_14_gram41 : Tree 12 := .split 53 0x40313290923053a8a397439790a4723093a893a7a39780a370839031403193a893a7a39787a3a04193a893a7a397a174718393a893a7a397438790a487a393a893a7a39793a893a7a397439793a893a7a39793a893a7a39785ba93a893a7a397b2a691a4ba94b984b784 4 11 (-82842013571265) box10569_14_gram42 box10569_14_gram43
private theorem box10569_14_gram41_checked : box10569_14_gram41.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram41_run box10569_14_gram41_left_eq box10569_14_gram41_right_eq box10569_14_gram42_checked box10569_14_gram43_checked

def box10569_14_gram33 : Tree 12 := .split 15 0xb0a6a04193a893a7a1747183a38787a3632075a860a8a38798748174a873 4 11 (-93654743833776) box10569_14_gram34 box10569_14_gram41
private theorem box10569_14_gram33_checked : box10569_14_gram33.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram33_run box10569_14_gram33_left_eq box10569_14_gram33_right_eq box10569_14_gram34_checked box10569_14_gram41_checked

def box10569_14_gram27 : Tree 12 := .split 0 0x0 7 8 (109009276990530) box10569_14_gram28 box10569_14_gram33
private theorem box10569_14_gram27_checked : box10569_14_gram27.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box10569_14_gram27_run box10569_14_gram27_left_eq box10569_14_gram27_right_eq box10569_14_gram28_checked box10569_14_gram33_checked

private def box10569_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram26_right.bind (run row10569Orientation.signs 8 0xba8587a385baba8598b4ba94b984b184))).map Grid.toRows)
private def box10569_14_gram44_run0 : Option (Grid 12) := box10569_14_gram44_run0Rows.map Grid.ofRows
private theorem box10569_14_gram44_run0_eq : (box10569_14_gram26_right.bind (run row10569Orientation.signs 8 0xba8587a385baba8598b4ba94b984b184)) = box10569_14_gram44_run0 := by decide +kernel

private theorem box10569_14_gram44_run : box10569_14_gram26_right.bind (run row10569Orientation.signs 8 0xba8587a385baba8598b4ba94b984b184) = box10569_14_gram44_run0 :=
  box10569_14_gram44_run0_eq

private def box10569_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram44_run0 0 0 7 8 (108271780010718) false).map Grid.toRows)
private def box10569_14_gram44_left : Option (Grid 12) := box10569_14_gram44_leftRows.map Grid.ofRows
private theorem box10569_14_gram44_left_eq : splitChild? row10569Orientation.signs box10569_14_gram44_run0 0 0 7 8 (108271780010718) false = box10569_14_gram44_left := by decide +kernel

private def box10569_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram44_run0 0 0 7 8 (108271780010718) true).map Grid.toRows)
private def box10569_14_gram44_right : Option (Grid 12) := box10569_14_gram44_rightRows.map Grid.ofRows
private theorem box10569_14_gram44_right_eq : splitChild? row10569Orientation.signs box10569_14_gram44_run0 0 0 7 8 (108271780010718) true = box10569_14_gram44_right := by decide +kernel

private def box10569_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram44_left.bind (run row10569Orientation.signs 13 0x4380b198ba854031438085b9403185baba8585ba4387a8748174))).map Grid.toRows)
private def box10569_14_gram45_run0 : Option (Grid 12) := box10569_14_gram45_run0Rows.map Grid.ofRows
private theorem box10569_14_gram45_run0_eq : (box10569_14_gram44_left.bind (run row10569Orientation.signs 13 0x4380b198ba854031438085b9403185baba8585ba4387a8748174)) = box10569_14_gram45_run0 := by decide +kernel

private theorem box10569_14_gram45_run : box10569_14_gram44_left.bind (run row10569Orientation.signs 13 0x4380b198ba854031438085b9403185baba8585ba4387a8748174) = box10569_14_gram45_run0 :=
  box10569_14_gram45_run0_eq

private def box10569_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram45_run0 0 0 4 11 (-50403822783732) false).map Grid.toRows)
private def box10569_14_gram45_left : Option (Grid 12) := box10569_14_gram45_leftRows.map Grid.ofRows
private theorem box10569_14_gram45_left_eq : splitChild? row10569Orientation.signs box10569_14_gram45_run0 0 0 4 11 (-50403822783732) false = box10569_14_gram45_left := by decide +kernel

private def box10569_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram45_run0 0 0 4 11 (-50403822783732) true).map Grid.toRows)
private def box10569_14_gram45_right : Option (Grid 12) := box10569_14_gram45_rightRows.map Grid.ofRows
private theorem box10569_14_gram45_right_eq : splitChild? row10569Orientation.signs box10569_14_gram45_run0 0 0 4 11 (-50403822783732) true = box10569_14_gram45_right := by decide +kernel

private theorem box10569_14_gram46_run : box10569_14_gram45_left.bind (run row10569Orientation.signs 0 0x0) = box10569_14_gram45_left :=
  run_from_zero row10569Orientation.signs 0 box10569_14_gram45_left

private def box10569_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram45_left 0 0 7 8 (96311475409874) false).map Grid.toRows)
private def box10569_14_gram46_left : Option (Grid 12) := box10569_14_gram46_leftRows.map Grid.ofRows
private theorem box10569_14_gram46_left_eq : splitChild? row10569Orientation.signs box10569_14_gram45_left 0 0 7 8 (96311475409874) false = box10569_14_gram46_left := by decide +kernel

private def box10569_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_14_gram45_left 0 0 7 8 (96311475409874) true).map Grid.toRows)
private def box10569_14_gram46_right : Option (Grid 12) := box10569_14_gram46_rightRows.map Grid.ofRows
private theorem box10569_14_gram46_right_eq : splitChild? row10569Orientation.signs box10569_14_gram45_left 0 0 7 8 (96311475409874) true = box10569_14_gram46_right := by decide +kernel

private def box10569_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram46_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_14_gram47_run0 : Option (Grid 12) := box10569_14_gram47_run0Rows.map Grid.ofRows
private theorem box10569_14_gram47_run0_eq : (box10569_14_gram46_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_14_gram47_run0 := by decide +kernel

private theorem box10569_14_gram47_run : box10569_14_gram46_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_14_gram47_run0 :=
  box10569_14_gram47_run0_eq

def box10569_14_gram47 : Tree 12 := .close 2 0x30414387
private theorem box10569_14_gram47_checked : box10569_14_gram47.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box10569_14_gram47_run (by decide +kernel)

private def box10569_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram46_right.bind (run row10569Orientation.signs 32 0x20a882a6a2b5a0748074b2a3a2537043403182a032a04310b3a853a882b682a6a2b5ba85a043a041403186ba85b9a3874387b2a6ba94b984a8749874a1747183))).map Grid.toRows)
private def box10569_14_gram48_run0 : Option (Grid 12) := box10569_14_gram48_run0Rows.map Grid.ofRows
private theorem box10569_14_gram48_run0_eq : (box10569_14_gram46_right.bind (run row10569Orientation.signs 32 0x20a882a6a2b5a0748074b2a3a2537043403182a032a04310b3a853a882b682a6a2b5ba85a043a041403186ba85b9a3874387b2a6ba94b984a8749874a1747183)) = box10569_14_gram48_run0 := by decide +kernel

private theorem box10569_14_gram48_run : box10569_14_gram46_right.bind (run row10569Orientation.signs 32 0x20a882a6a2b5a0748074b2a3a2537043403182a032a04310b3a853a882b682a6a2b5ba85a043a041403186ba85b9a3874387b2a6ba94b984a8749874a1747183) = box10569_14_gram48_run0 :=
  box10569_14_gram48_run0_eq

def box10569_14_gram48 : Tree 12 := .close 32 0x20a882a6a2b5a0748074b2a3a2537043403182a032a04310b3a853a882b682a6a2b5ba85a043a041403186ba85b9a3874387b2a6ba94b984a8749874a1747183
private theorem box10569_14_gram48_checked : box10569_14_gram48.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box10569_14_gram48_run (by decide +kernel)

def box10569_14_gram46 : Tree 12 := .split 0 0x0 7 8 (96311475409874) box10569_14_gram47 box10569_14_gram48
private theorem box10569_14_gram46_checked : box10569_14_gram46.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box10569_14_gram46_run box10569_14_gram46_left_eq box10569_14_gram46_right_eq box10569_14_gram47_checked box10569_14_gram48_checked

private def box10569_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram45_right.bind (run row10569Orientation.signs 17 0x312021ba32a8a38782a6a2b582b5ba85a89486b985b9b2a6b2a598b4b1a4ba94b984))).map Grid.toRows)
private def box10569_14_gram49_run0 : Option (Grid 12) := box10569_14_gram49_run0Rows.map Grid.ofRows
private theorem box10569_14_gram49_run0_eq : (box10569_14_gram45_right.bind (run row10569Orientation.signs 17 0x312021ba32a8a38782a6a2b582b5ba85a89486b985b9b2a6b2a598b4b1a4ba94b984)) = box10569_14_gram49_run0 := by decide +kernel

private theorem box10569_14_gram49_run : box10569_14_gram45_right.bind (run row10569Orientation.signs 17 0x312021ba32a8a38782a6a2b582b5ba85a89486b985b9b2a6b2a598b4b1a4ba94b984) = box10569_14_gram49_run0 :=
  box10569_14_gram49_run0_eq

def box10569_14_gram49 : Tree 12 := .close 17 0x312021ba32a8a38782a6a2b582b5ba85a89486b985b9b2a6b2a598b4b1a4ba94b984
private theorem box10569_14_gram49_checked : box10569_14_gram49.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box10569_14_gram49_run (by decide +kernel)

def box10569_14_gram45 : Tree 12 := .split 13 0x4380b198ba854031438085b9403185baba8585ba4387a8748174 4 11 (-50403822783732) box10569_14_gram46 box10569_14_gram49
private theorem box10569_14_gram45_checked : box10569_14_gram45.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box10569_14_gram45_run box10569_14_gram45_left_eq box10569_14_gram45_right_eq box10569_14_gram46_checked box10569_14_gram49_checked

private def box10569_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_14_gram44_right.bind (run row10569Orientation.signs 29 0x20a882a6a285a085a8945062a04182a085b995a865a860a882b6b2a682a6a2b598b4ba94a174718386b985b9b498b2a6ba94b98498748174a873))).map Grid.toRows)
private def box10569_14_gram50_run0 : Option (Grid 12) := box10569_14_gram50_run0Rows.map Grid.ofRows
private theorem box10569_14_gram50_run0_eq : (box10569_14_gram44_right.bind (run row10569Orientation.signs 29 0x20a882a6a285a085a8945062a04182a085b995a865a860a882b6b2a682a6a2b598b4ba94a174718386b985b9b498b2a6ba94b98498748174a873)) = box10569_14_gram50_run0 := by decide +kernel

private theorem box10569_14_gram50_run : box10569_14_gram44_right.bind (run row10569Orientation.signs 29 0x20a882a6a285a085a8945062a04182a085b995a865a860a882b6b2a682a6a2b598b4ba94a174718386b985b9b498b2a6ba94b98498748174a873) = box10569_14_gram50_run0 :=
  box10569_14_gram50_run0_eq

def box10569_14_gram50 : Tree 12 := .close 29 0x20a882a6a285a085a8945062a04182a085b995a865a860a882b6b2a682a6a2b598b4ba94a174718386b985b9b498b2a6ba94b98498748174a873
private theorem box10569_14_gram50_checked : box10569_14_gram50.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box10569_14_gram50_run (by decide +kernel)

def box10569_14_gram44 : Tree 12 := .split 8 0xba8587a385baba8598b4ba94b984b184 7 8 (108271780010718) box10569_14_gram45 box10569_14_gram50
private theorem box10569_14_gram44_checked : box10569_14_gram44.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram44_run box10569_14_gram44_left_eq box10569_14_gram44_right_eq box10569_14_gram45_checked box10569_14_gram50_checked

def box10569_14_gram26 : Tree 12 := .split 2 0x98744380 4 11 (-72029283308754) box10569_14_gram27 box10569_14_gram44
private theorem box10569_14_gram26_checked : box10569_14_gram26.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram26_run box10569_14_gram26_left_eq box10569_14_gram26_right_eq box10569_14_gram27_checked box10569_14_gram44_checked

def box10569_14_gram14 : Tree 12 := .split 7 0x4031438043104031438040314380 7 8 (84351170809030) box10569_14_gram15 box10569_14_gram26
theorem box10569_14_gram14_checked : box10569_14_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_14_gram14_run box10569_14_gram14_left_eq box10569_14_gram14_right_eq box10569_14_gram15_checked box10569_14_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
