module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

/-! # Gram checks for row 5674 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_7_gram17_run : box5674_7_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram3_right

private def box5674_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram3_right 0 0 1 9 (63942655578427) false).map Grid.toRows)
private def box5674_7_gram17_left : Option (Grid 12) := box5674_7_gram17_leftRows.map Grid.ofRows
private theorem box5674_7_gram17_left_eq : splitChild? row5674Orientation.signs box5674_7_gram3_right 0 0 1 9 (63942655578427) false = box5674_7_gram17_left := by decide +kernel

private def box5674_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram3_right 0 0 1 9 (63942655578427) true).map Grid.toRows)
private def box5674_7_gram17_right : Option (Grid 12) := box5674_7_gram17_rightRows.map Grid.ofRows
private theorem box5674_7_gram17_right_eq : splitChild? row5674Orientation.signs box5674_7_gram3_right 0 0 1 9 (63942655578427) true = box5674_7_gram17_right := by decide +kernel

private theorem box5674_7_gram18_run : box5674_7_gram17_left.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram17_left :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram17_left

private def box5674_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram17_left 0 0 3 9 (-167382825374790) false).map Grid.toRows)
private def box5674_7_gram18_left : Option (Grid 12) := box5674_7_gram18_leftRows.map Grid.ofRows
private theorem box5674_7_gram18_left_eq : splitChild? row5674Orientation.signs box5674_7_gram17_left 0 0 3 9 (-167382825374790) false = box5674_7_gram18_left := by decide +kernel

private def box5674_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram17_left 0 0 3 9 (-167382825374790) true).map Grid.toRows)
private def box5674_7_gram18_right : Option (Grid 12) := box5674_7_gram18_rightRows.map Grid.ofRows
private theorem box5674_7_gram18_right_eq : splitChild? row5674Orientation.signs box5674_7_gram17_left 0 0 3 9 (-167382825374790) true = box5674_7_gram18_right := by decide +kernel

private def box5674_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram18_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5674_7_gram19_run0 : Option (Grid 12) := box5674_7_gram19_run0Rows.map Grid.ofRows
private theorem box5674_7_gram19_run0_eq : (box5674_7_gram18_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693)) = box5674_7_gram19_run0 := by decide +kernel

private theorem box5674_7_gram19_run : box5674_7_gram18_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693) = box5674_7_gram19_run0 :=
  box5674_7_gram19_run0_eq

private def box5674_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram19_run0 0 0 7 9 (-137144582048528) false).map Grid.toRows)
private def box5674_7_gram19_left : Option (Grid 12) := box5674_7_gram19_leftRows.map Grid.ofRows
private theorem box5674_7_gram19_left_eq : splitChild? row5674Orientation.signs box5674_7_gram19_run0 0 0 7 9 (-137144582048528) false = box5674_7_gram19_left := by decide +kernel

private def box5674_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram19_run0 0 0 7 9 (-137144582048528) true).map Grid.toRows)
private def box5674_7_gram19_right : Option (Grid 12) := box5674_7_gram19_rightRows.map Grid.ofRows
private theorem box5674_7_gram19_right_eq : splitChild? row5674Orientation.signs box5674_7_gram19_run0 0 0 7 9 (-137144582048528) true = box5674_7_gram19_right := by decide +kernel

private def box5674_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram19_left.bind (run row5674Orientation.signs 4 0x4031439191737163))).map Grid.toRows)
private def box5674_7_gram20_run0 : Option (Grid 12) := box5674_7_gram20_run0Rows.map Grid.ofRows
private theorem box5674_7_gram20_run0_eq : (box5674_7_gram19_left.bind (run row5674Orientation.signs 4 0x4031439191737163)) = box5674_7_gram20_run0 := by decide +kernel

private theorem box5674_7_gram20_run : box5674_7_gram19_left.bind (run row5674Orientation.signs 4 0x4031439191737163) = box5674_7_gram20_run0 :=
  box5674_7_gram20_run0_eq

private def box5674_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram20_run0 0 0 3 9 (-187063097884383) false).map Grid.toRows)
private def box5674_7_gram20_left : Option (Grid 12) := box5674_7_gram20_leftRows.map Grid.ofRows
private theorem box5674_7_gram20_left_eq : splitChild? row5674Orientation.signs box5674_7_gram20_run0 0 0 3 9 (-187063097884383) false = box5674_7_gram20_left := by decide +kernel

private def box5674_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram20_run0 0 0 3 9 (-187063097884383) true).map Grid.toRows)
private def box5674_7_gram20_right : Option (Grid 12) := box5674_7_gram20_rightRows.map Grid.ofRows
private theorem box5674_7_gram20_right_eq : splitChild? row5674Orientation.signs box5674_7_gram20_run0 0 0 3 9 (-187063097884383) true = box5674_7_gram20_right := by decide +kernel

private def box5674_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram20_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram21_run0 : Option (Grid 12) := box5674_7_gram21_run0Rows.map Grid.ofRows
private theorem box5674_7_gram21_run0_eq : (box5674_7_gram20_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram21_run0 := by decide +kernel

private theorem box5674_7_gram21_run : box5674_7_gram20_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram21_run0 :=
  box5674_7_gram21_run0_eq

def box5674_7_gram21 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram21_checked : box5674_7_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram21_run (by decide +kernel)

private def box5674_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram20_right.bind (run row5674Orientation.signs 8 0x90a550a2a092952121905120a295904395a250a2a0924391a2919261219051a9a176a295a1939173716395a2a29192612190a697a397a097a1767693a1937193409390639043))).map Grid.toRows)
private def box5674_7_gram22_run0 : Option (Grid 12) := box5674_7_gram22_run0Rows.map Grid.ofRows
private theorem box5674_7_gram22_run0_eq : (box5674_7_gram20_right.bind (run row5674Orientation.signs 8 0x90a550a2a092952121905120a295904395a250a2a0924391a2919261219051a9a176a295a1939173716395a2a29192612190a697a397a097a1767693a1937193409390639043)) = box5674_7_gram22_run0 := by decide +kernel

private def box5674_7_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram22_run0.bind (run row5674Orientation.signs 8 0x90a550a2a092952121905120a295904395a250a2a0924391a2919261219051a9a176a295a1939173716395a2a29192612190a697a397))).map Grid.toRows)
private def box5674_7_gram22_run8 : Option (Grid 12) := box5674_7_gram22_run8Rows.map Grid.ofRows
private theorem box5674_7_gram22_run8_eq : (box5674_7_gram22_run0.bind (run row5674Orientation.signs 8 0x90a550a2a092952121905120a295904395a250a2a0924391a2919261219051a9a176a295a1939173716395a2a29192612190a697a397)) = box5674_7_gram22_run8 := by decide +kernel

private def box5674_7_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram22_run8.bind (run row5674Orientation.signs 8 0x90a550a2a092952121905120a295904395a250a2a0924391a2919261219051a9a176a295a193))).map Grid.toRows)
private def box5674_7_gram22_run16 : Option (Grid 12) := box5674_7_gram22_run16Rows.map Grid.ofRows
private theorem box5674_7_gram22_run16_eq : (box5674_7_gram22_run8.bind (run row5674Orientation.signs 8 0x90a550a2a092952121905120a295904395a250a2a0924391a2919261219051a9a176a295a193)) = box5674_7_gram22_run16 := by decide +kernel

private def box5674_7_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram22_run16.bind (run row5674Orientation.signs 8 0x90a550a2a092952121905120a295904395a250a2a092))).map Grid.toRows)
private def box5674_7_gram22_run24 : Option (Grid 12) := box5674_7_gram22_run24Rows.map Grid.ofRows
private theorem box5674_7_gram22_run24_eq : (box5674_7_gram22_run16.bind (run row5674Orientation.signs 8 0x90a550a2a092952121905120a295904395a250a2a092)) = box5674_7_gram22_run24 := by decide +kernel

private def box5674_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram22_run24.bind (run row5674Orientation.signs 3 0x90a550a2a092))).map Grid.toRows)
private def box5674_7_gram22_run32 : Option (Grid 12) := box5674_7_gram22_run32Rows.map Grid.ofRows
private theorem box5674_7_gram22_run32_eq : (box5674_7_gram22_run24.bind (run row5674Orientation.signs 3 0x90a550a2a092)) = box5674_7_gram22_run32 := by decide +kernel

private theorem box5674_7_gram22_run : box5674_7_gram20_right.bind (run row5674Orientation.signs 35 0x90a550a2a092952121905120a295904395a250a2a0924391a2919261219051a9a176a295a1939173716395a2a29192612190a697a397a097a1767693a1937193409390639043) = box5674_7_gram22_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x90a550a2a092952121905120a295904395a250a2a0924391a2919261219051a9a176a295a1939173716395a2a29192612190a697a397a097a1767693a1937193409390639043 box5674_7_gram22_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x90a550a2a092952121905120a295904395a250a2a0924391a2919261219051a9a176a295a1939173716395a2a29192612190a697a397 box5674_7_gram22_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x90a550a2a092952121905120a295904395a250a2a0924391a2919261219051a9a176a295a193 box5674_7_gram22_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x90a550a2a092952121905120a295904395a250a2a092 box5674_7_gram22_run24_eq (box5674_7_gram22_run32_eq))))

def box5674_7_gram22 : Tree 12 := .close 35 0x90a550a2a092952121905120a295904395a250a2a0924391a2919261219051a9a176a295a1939173716395a2a29192612190a697a397a097a1767693a1937193409390639043
private theorem box5674_7_gram22_checked : box5674_7_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram22_run (by decide +kernel)

def box5674_7_gram20 : Tree 12 := .split 4 0x4031439191737163 3 9 (-187063097884383) box5674_7_gram21 box5674_7_gram22
private theorem box5674_7_gram20_checked : box5674_7_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram20_run box5674_7_gram20_left_eq box5674_7_gram20_right_eq box5674_7_gram21_checked box5674_7_gram22_checked

private def box5674_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram19_right.bind (run row5674Orientation.signs 8 0x4031a173716343919261a69776939173))).map Grid.toRows)
private def box5674_7_gram23_run0 : Option (Grid 12) := box5674_7_gram23_run0Rows.map Grid.ofRows
private theorem box5674_7_gram23_run0_eq : (box5674_7_gram19_right.bind (run row5674Orientation.signs 8 0x4031a173716343919261a69776939173)) = box5674_7_gram23_run0 := by decide +kernel

private theorem box5674_7_gram23_run : box5674_7_gram19_right.bind (run row5674Orientation.signs 8 0x4031a173716343919261a69776939173) = box5674_7_gram23_run0 :=
  box5674_7_gram23_run0_eq

private def box5674_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram23_run0 0 0 3 9 (-187063097884383) false).map Grid.toRows)
private def box5674_7_gram23_left : Option (Grid 12) := box5674_7_gram23_leftRows.map Grid.ofRows
private theorem box5674_7_gram23_left_eq : splitChild? row5674Orientation.signs box5674_7_gram23_run0 0 0 3 9 (-187063097884383) false = box5674_7_gram23_left := by decide +kernel

private def box5674_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram23_run0 0 0 3 9 (-187063097884383) true).map Grid.toRows)
private def box5674_7_gram23_right : Option (Grid 12) := box5674_7_gram23_rightRows.map Grid.ofRows
private theorem box5674_7_gram23_right_eq : splitChild? row5674Orientation.signs box5674_7_gram23_run0 0 0 3 9 (-187063097884383) true = box5674_7_gram23_right := by decide +kernel

private def box5674_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram23_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram24_run0 : Option (Grid 12) := box5674_7_gram24_run0Rows.map Grid.ofRows
private theorem box5674_7_gram24_run0_eq : (box5674_7_gram23_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram24_run0 := by decide +kernel

private theorem box5674_7_gram24_run : box5674_7_gram23_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram24_run0 :=
  box5674_7_gram24_run0_eq

def box5674_7_gram24 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram24_checked : box5674_7_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram24_run (by decide +kernel)

private def box5674_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram23_right.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a193a1737163904395a250a2a0924391a29192612190a397a097a1767693917390639043))).map Grid.toRows)
private def box5674_7_gram25_run0 : Option (Grid 12) := box5674_7_gram25_run0Rows.map Grid.ofRows
private theorem box5674_7_gram25_run0_eq : (box5674_7_gram23_right.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a193a1737163904395a250a2a0924391a29192612190a397a097a1767693917390639043)) = box5674_7_gram25_run0 := by decide +kernel

private def box5674_7_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram25_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a193a1737163904395a250a2a0924391a2919261))).map Grid.toRows)
private def box5674_7_gram25_run8 : Option (Grid 12) := box5674_7_gram25_run8Rows.map Grid.ofRows
private theorem box5674_7_gram25_run8_eq : (box5674_7_gram25_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a193a1737163904395a250a2a0924391a2919261)) = box5674_7_gram25_run8 := by decide +kernel

private def box5674_7_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram25_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a193a173))).map Grid.toRows)
private def box5674_7_gram25_run16 : Option (Grid 12) := box5674_7_gram25_run16Rows.map Grid.ofRows
private theorem box5674_7_gram25_run16_eq : (box5674_7_gram25_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a193a173)) = box5674_7_gram25_run16 := by decide +kernel

private def box5674_7_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram25_run16.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_7_gram25_run24 : Option (Grid 12) := box5674_7_gram25_run24Rows.map Grid.ofRows
private theorem box5674_7_gram25_run24_eq : (box5674_7_gram25_run16.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_7_gram25_run24 := by decide +kernel

private theorem box5674_7_gram25_run : box5674_7_gram23_right.bind (run row5674Orientation.signs 25 0x72a5a29595a2a291759072902190a193a1737163904395a250a2a0924391a29192612190a397a097a1767693917390639043) = box5674_7_gram25_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x72a5a29595a2a291759072902190a193a1737163904395a250a2a0924391a29192612190a397a097a1767693917390639043 box5674_7_gram25_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a29595a2a291759072902190a193a1737163904395a250a2a0924391a2919261 box5674_7_gram25_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a29595a2a291759072902190a193a173 box5674_7_gram25_run16_eq (box5674_7_gram25_run24_eq)))

def box5674_7_gram25 : Tree 12 := .close 25 0x72a5a29595a2a291759072902190a193a1737163904395a250a2a0924391a29192612190a397a097a1767693917390639043
private theorem box5674_7_gram25_checked : box5674_7_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram25_run (by decide +kernel)

def box5674_7_gram23 : Tree 12 := .split 8 0x4031a173716343919261a69776939173 3 9 (-187063097884383) box5674_7_gram24 box5674_7_gram25
private theorem box5674_7_gram23_checked : box5674_7_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram23_run box5674_7_gram23_left_eq box5674_7_gram23_right_eq box5674_7_gram24_checked box5674_7_gram25_checked

def box5674_7_gram19 : Tree 12 := .split 4 0xa063a697a3977693 7 9 (-137144582048528) box5674_7_gram20 box5674_7_gram23
private theorem box5674_7_gram19_checked : box5674_7_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram19_run box5674_7_gram19_left_eq box5674_7_gram19_right_eq box5674_7_gram20_checked box5674_7_gram23_checked

private def box5674_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram18_right.bind (run row5674Orientation.signs 5 0xb263b396b932b2939063))).map Grid.toRows)
private def box5674_7_gram26_run0 : Option (Grid 12) := box5674_7_gram26_run0Rows.map Grid.ofRows
private theorem box5674_7_gram26_run0_eq : (box5674_7_gram18_right.bind (run row5674Orientation.signs 5 0xb263b396b932b2939063)) = box5674_7_gram26_run0 := by decide +kernel

private theorem box5674_7_gram26_run : box5674_7_gram18_right.bind (run row5674Orientation.signs 5 0xb263b396b932b2939063) = box5674_7_gram26_run0 :=
  box5674_7_gram26_run0_eq

private def box5674_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram26_run0 0 0 7 9 (-137144582048528) false).map Grid.toRows)
private def box5674_7_gram26_left : Option (Grid 12) := box5674_7_gram26_leftRows.map Grid.ofRows
private theorem box5674_7_gram26_left_eq : splitChild? row5674Orientation.signs box5674_7_gram26_run0 0 0 7 9 (-137144582048528) false = box5674_7_gram26_left := by decide +kernel

private def box5674_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram26_run0 0 0 7 9 (-137144582048528) true).map Grid.toRows)
private def box5674_7_gram26_right : Option (Grid 12) := box5674_7_gram26_rightRows.map Grid.ofRows
private theorem box5674_7_gram26_right_eq : splitChild? row5674Orientation.signs box5674_7_gram26_run0 0 0 7 9 (-137144582048528) true = box5674_7_gram26_right := by decide +kernel

private def box5674_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram26_left.bind (run row5674Orientation.signs 6 0xa1b3a063b162a697a397b932))).map Grid.toRows)
private def box5674_7_gram27_run0 : Option (Grid 12) := box5674_7_gram27_run0Rows.map Grid.ofRows
private theorem box5674_7_gram27_run0_eq : (box5674_7_gram26_left.bind (run row5674Orientation.signs 6 0xa1b3a063b162a697a397b932)) = box5674_7_gram27_run0 := by decide +kernel

private theorem box5674_7_gram27_run : box5674_7_gram26_left.bind (run row5674Orientation.signs 6 0xa1b3a063b162a697a397b932) = box5674_7_gram27_run0 :=
  box5674_7_gram27_run0_eq

private def box5674_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram27_run0 0 0 1 9 (42544628525603) false).map Grid.toRows)
private def box5674_7_gram27_left : Option (Grid 12) := box5674_7_gram27_leftRows.map Grid.ofRows
private theorem box5674_7_gram27_left_eq : splitChild? row5674Orientation.signs box5674_7_gram27_run0 0 0 1 9 (42544628525603) false = box5674_7_gram27_left := by decide +kernel

private def box5674_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram27_run0 0 0 1 9 (42544628525603) true).map Grid.toRows)
private def box5674_7_gram27_right : Option (Grid 12) := box5674_7_gram27_rightRows.map Grid.ofRows
private theorem box5674_7_gram27_right_eq : splitChild? row5674Orientation.signs box5674_7_gram27_run0 0 0 1 9 (42544628525603) true = box5674_7_gram27_right := by decide +kernel

private def box5674_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram27_left.bind (run row5674Orientation.signs 6 0x95a280414031a29343919261))).map Grid.toRows)
private def box5674_7_gram28_run0 : Option (Grid 12) := box5674_7_gram28_run0Rows.map Grid.ofRows
private theorem box5674_7_gram28_run0_eq : (box5674_7_gram27_left.bind (run row5674Orientation.signs 6 0x95a280414031a29343919261)) = box5674_7_gram28_run0 := by decide +kernel

private theorem box5674_7_gram28_run : box5674_7_gram27_left.bind (run row5674Orientation.signs 6 0x95a280414031a29343919261) = box5674_7_gram28_run0 :=
  box5674_7_gram28_run0_eq

private def box5674_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram28_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5674_7_gram28_left : Option (Grid 12) := box5674_7_gram28_leftRows.map Grid.ofRows
private theorem box5674_7_gram28_left_eq : splitChild? row5674Orientation.signs box5674_7_gram28_run0 0 0 3 9 (-147702552865197) false = box5674_7_gram28_left := by decide +kernel

private def box5674_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram28_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5674_7_gram28_right : Option (Grid 12) := box5674_7_gram28_rightRows.map Grid.ofRows
private theorem box5674_7_gram28_right_eq : splitChild? row5674Orientation.signs box5674_7_gram28_run0 0 0 3 9 (-147702552865197) true = box5674_7_gram28_right := by decide +kernel

private def box5674_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram28_left.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194b2a3ba93a6937163906395a25062a132603292613261403121909870a397b396a295a2b3ba937693a293a19390634391))).map Grid.toRows)
private def box5674_7_gram29_run0 : Option (Grid 12) := box5674_7_gram29_run0Rows.map Grid.ofRows
private theorem box5674_7_gram29_run0_eq : (box5674_7_gram28_left.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194b2a3ba93a6937163906395a25062a132603292613261403121909870a397b396a295a2b3ba937693a293a19390634391)) = box5674_7_gram29_run0 := by decide +kernel

private def box5674_7_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram29_run0.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194b2a3ba93a6937163906395a25062a132603292613261403121909870a397b396))).map Grid.toRows)
private def box5674_7_gram29_run8 : Option (Grid 12) := box5674_7_gram29_run8Rows.map Grid.ofRows
private theorem box5674_7_gram29_run8_eq : (box5674_7_gram29_run0.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194b2a3ba93a6937163906395a25062a132603292613261403121909870a397b396)) = box5674_7_gram29_run8 := by decide +kernel

private def box5674_7_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram29_run8.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194b2a3ba93a6937163906395a25062a132))).map Grid.toRows)
private def box5674_7_gram29_run16 : Option (Grid 12) := box5674_7_gram29_run16Rows.map Grid.ofRows
private theorem box5674_7_gram29_run16_eq : (box5674_7_gram29_run8.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194b2a3ba93a6937163906395a25062a132)) = box5674_7_gram29_run16 := by decide +kernel

private def box5674_7_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram29_run16.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194))).map Grid.toRows)
private def box5674_7_gram29_run24 : Option (Grid 12) := box5674_7_gram29_run24Rows.map Grid.ofRows
private theorem box5674_7_gram29_run24_eq : (box5674_7_gram29_run16.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194)) = box5674_7_gram29_run24 := by decide +kernel

private def box5674_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram29_run24.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a291429192613261952142902190))).map Grid.toRows)
private def box5674_7_gram29_run32 : Option (Grid 12) := box5674_7_gram29_run32Rows.map Grid.ofRows
private theorem box5674_7_gram29_run32_eq : (box5674_7_gram29_run24.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a291429192613261952142902190)) = box5674_7_gram29_run32 := by decide +kernel

private def box5674_7_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram29_run32.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a132))).map Grid.toRows)
private def box5674_7_gram29_run40 : Option (Grid 12) := box5674_7_gram29_run40Rows.map Grid.ofRows
private theorem box5674_7_gram29_run40_eq : (box5674_7_gram29_run32.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a132)) = box5674_7_gram29_run40 := by decide +kernel

private def box5674_7_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram29_run40.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b1849063))).map Grid.toRows)
private def box5674_7_gram29_run48 : Option (Grid 12) := box5674_7_gram29_run48Rows.map Grid.ofRows
private theorem box5674_7_gram29_run48_eq : (box5674_7_gram29_run40.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b1849063)) = box5674_7_gram29_run48 := by decide +kernel

private def box5674_7_gram29_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram29_run48.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320))).map Grid.toRows)
private def box5674_7_gram29_run56 : Option (Grid 12) := box5674_7_gram29_run56Rows.map Grid.ofRows
private theorem box5674_7_gram29_run56_eq : (box5674_7_gram29_run48.bind (run row5674Orientation.signs 8 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320)) = box5674_7_gram29_run56 := by decide +kernel

private def box5674_7_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram29_run56.bind (run row5674Orientation.signs 6 0xb05353b250b250a2a092b062))).map Grid.toRows)
private def box5674_7_gram29_run64 : Option (Grid 12) := box5674_7_gram29_run64Rows.map Grid.ofRows
private theorem box5674_7_gram29_run64_eq : (box5674_7_gram29_run56.bind (run row5674Orientation.signs 6 0xb05353b250b250a2a092b062)) = box5674_7_gram29_run64 := by decide +kernel

private theorem box5674_7_gram29_run : box5674_7_gram28_left.bind (run row5674Orientation.signs 70 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194b2a3ba93a6937163906395a25062a132603292613261403121909870a397b396a295a2b3ba937693a293a19390634391) = box5674_7_gram29_run64 :=
  run_from_eq row5674Orientation.signs 8 62 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194b2a3ba93a6937163906395a25062a132603292613261403121909870a397b396a295a2b3ba937693a293a19390634391 box5674_7_gram29_run0_eq (run_from_eq row5674Orientation.signs 8 54 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194b2a3ba93a6937163906395a25062a132603292613261403121909870a397b396 box5674_7_gram29_run8_eq (run_from_eq row5674Orientation.signs 8 46 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194b2a3ba93a6937163906395a25062a132 box5674_7_gram29_run16_eq (run_from_eq row5674Orientation.signs 8 38 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194 box5674_7_gram29_run24_eq (run_from_eq row5674Orientation.signs 8 30 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a291429192613261952142902190 box5674_7_gram29_run32_eq (run_from_eq row5674Orientation.signs 8 22 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a132 box5674_7_gram29_run40_eq (run_from_eq row5674Orientation.signs 8 14 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b1849063 box5674_7_gram29_run48_eq (run_from_eq row5674Orientation.signs 8 6 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320 box5674_7_gram29_run56_eq (box5674_7_gram29_run64_eq))))))))

def box5674_7_gram29 : Tree 12 := .close 70 0xb05353b250b250a2a092b062b352a291b2619261b231b03121305320321053a932a9b396a176a295b184906395a27192b162b0625062b932b432a1326032a2914291926132619521429021905120321072a951a9a097a176a2958194b2a3ba93a6937163906395a25062a132603292613261403121909870a397b396a295a2b3ba937693a293a19390634391
private theorem box5674_7_gram29_checked : box5674_7_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram29_run (by decide +kernel)

private def box5674_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram28_right.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432824142302130431042103291409190319870))).map Grid.toRows)
private def box5674_7_gram30_run0 : Option (Grid 12) := box5674_7_gram30_run0Rows.map Grid.ofRows
private theorem box5674_7_gram30_run0_eq : (box5674_7_gram28_right.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432824142302130431042103291409190319870)) = box5674_7_gram30_run0 := by decide +kernel

private def box5674_7_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram30_run0.bind (run row5674Orientation.signs 6 0x21b6b184b2438192b4328241))).map Grid.toRows)
private def box5674_7_gram30_run8 : Option (Grid 12) := box5674_7_gram30_run8Rows.map Grid.ofRows
private theorem box5674_7_gram30_run8_eq : (box5674_7_gram30_run0.bind (run row5674Orientation.signs 6 0x21b6b184b2438192b4328241)) = box5674_7_gram30_run8 := by decide +kernel

private theorem box5674_7_gram30_run : box5674_7_gram28_right.bind (run row5674Orientation.signs 14 0x21b6b184b2438192b432824142302130431042103291409190319870) = box5674_7_gram30_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x21b6b184b2438192b432824142302130431042103291409190319870 box5674_7_gram30_run0_eq (box5674_7_gram30_run8_eq)

def box5674_7_gram30 : Tree 12 := .close 14 0x21b6b184b2438192b432824142302130431042103291409190319870
private theorem box5674_7_gram30_checked : box5674_7_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram30_run (by decide +kernel)

def box5674_7_gram28 : Tree 12 := .split 6 0x95a280414031a29343919261 3 9 (-147702552865197) box5674_7_gram29 box5674_7_gram30
private theorem box5674_7_gram28_checked : box5674_7_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram28_run box5674_7_gram28_left_eq box5674_7_gram28_right_eq box5674_7_gram29_checked box5674_7_gram30_checked

private def box5674_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram27_right.bind (run row5674Orientation.signs 4 0xa29595a2a291a193))).map Grid.toRows)
private def box5674_7_gram31_run0 : Option (Grid 12) := box5674_7_gram31_run0Rows.map Grid.ofRows
private theorem box5674_7_gram31_run0_eq : (box5674_7_gram27_right.bind (run row5674Orientation.signs 4 0xa29595a2a291a193)) = box5674_7_gram31_run0 := by decide +kernel

private theorem box5674_7_gram31_run : box5674_7_gram27_right.bind (run row5674Orientation.signs 4 0xa29595a2a291a193) = box5674_7_gram31_run0 :=
  box5674_7_gram31_run0_eq

private def box5674_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram31_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5674_7_gram31_left : Option (Grid 12) := box5674_7_gram31_leftRows.map Grid.ofRows
private theorem box5674_7_gram31_left_eq : splitChild? row5674Orientation.signs box5674_7_gram31_run0 0 0 3 9 (-147702552865197) false = box5674_7_gram31_left := by decide +kernel

private def box5674_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram31_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5674_7_gram31_right : Option (Grid 12) := box5674_7_gram31_rightRows.map Grid.ofRows
private theorem box5674_7_gram31_right_eq : splitChild? row5674Orientation.signs box5674_7_gram31_run0 0 0 3 9 (-147702552865197) true = box5674_7_gram31_right := by decide +kernel

private def box5674_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram31_left.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210a176a295b2a3ba93a693716395a2b932a2914091326180412190a397a097b3967693b293a19390638043439140919031))).map Grid.toRows)
private def box5674_7_gram32_run0 : Option (Grid 12) := box5674_7_gram32_run0Rows.map Grid.ofRows
private theorem box5674_7_gram32_run0_eq : (box5674_7_gram31_left.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210a176a295b2a3ba93a693716395a2b932a2914091326180412190a397a097b3967693b293a19390638043439140919031)) = box5674_7_gram32_run0 := by decide +kernel

private def box5674_7_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram32_run0.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210a176a295b2a3ba93a693716395a2b932a2914091326180412190a397a097b396))).map Grid.toRows)
private def box5674_7_gram32_run8 : Option (Grid 12) := box5674_7_gram32_run8Rows.map Grid.ofRows
private theorem box5674_7_gram32_run8_eq : (box5674_7_gram32_run0.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210a176a295b2a3ba93a693716395a2b932a2914091326180412190a397a097b396)) = box5674_7_gram32_run8 := by decide +kernel

private def box5674_7_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram32_run8.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210a176a295b2a3ba93a693716395a2b932))).map Grid.toRows)
private def box5674_7_gram32_run16 : Option (Grid 12) := box5674_7_gram32_run16Rows.map Grid.ofRows
private theorem box5674_7_gram32_run16_eq : (box5674_7_gram32_run8.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210a176a295b2a3ba93a693716395a2b932)) = box5674_7_gram32_run16 := by decide +kernel

private def box5674_7_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram32_run16.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210))).map Grid.toRows)
private def box5674_7_gram32_run24 : Option (Grid 12) := box5674_7_gram32_run24Rows.map Grid.ofRows
private theorem box5674_7_gram32_run24_eq : (box5674_7_gram32_run16.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210)) = box5674_7_gram32_run24 := by decide +kernel

private def box5674_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram32_run24.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3))).map Grid.toRows)
private def box5674_7_gram32_run32 : Option (Grid 12) := box5674_7_gram32_run32Rows.map Grid.ofRows
private theorem box5674_7_gram32_run32_eq : (box5674_7_gram32_run24.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3)) = box5674_7_gram32_run32 := by decide +kernel

private def box5674_7_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram32_run32.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162))).map Grid.toRows)
private def box5674_7_gram32_run40 : Option (Grid 12) := box5674_7_gram32_run40Rows.map Grid.ofRows
private theorem box5674_7_gram32_run40_eq : (box5674_7_gram32_run32.bind (run row5674Orientation.signs 8 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162)) = box5674_7_gram32_run40 := by decide +kernel

private def box5674_7_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram32_run40.bind (run row5674Orientation.signs 7 0x312032a992b621b6a295b184b961))).map Grid.toRows)
private def box5674_7_gram32_run48 : Option (Grid 12) := box5674_7_gram32_run48Rows.map Grid.ofRows
private theorem box5674_7_gram32_run48_eq : (box5674_7_gram32_run40.bind (run row5674Orientation.signs 7 0x312032a992b621b6a295b184b961)) = box5674_7_gram32_run48 := by decide +kernel

private theorem box5674_7_gram32_run : box5674_7_gram31_left.bind (run row5674Orientation.signs 55 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210a176a295b2a3ba93a693716395a2b932a2914091326180412190a397a097b3967693b293a19390638043439140919031) = box5674_7_gram32_run48 :=
  run_from_eq row5674Orientation.signs 8 47 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210a176a295b2a3ba93a693716395a2b932a2914091326180412190a397a097b3967693b293a19390638043439140919031 box5674_7_gram32_run0_eq (run_from_eq row5674Orientation.signs 8 39 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210a176a295b2a3ba93a693716395a2b932a2914091326180412190a397a097b396 box5674_7_gram32_run8_eq (run_from_eq row5674Orientation.signs 8 31 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210a176a295b2a3ba93a693716395a2b932 box5674_7_gram32_run16_eq (run_from_eq row5674Orientation.signs 8 23 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210 box5674_7_gram32_run24_eq (run_from_eq row5674Orientation.signs 8 15 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3 box5674_7_gram32_run32_eq (run_from_eq row5674Orientation.signs 8 7 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162 box5674_7_gram32_run40_eq (box5674_7_gram32_run48_eq))))))

def box5674_7_gram32 : Tree 12 := .close 55 0x312032a992b621b6a295b184b961b261b231b921b430b396b18495a2b162b062b932b430b0a6b396a2958194b2a3ba9395a2b062b9326032a29198703210a176a295b2a3ba93a693716395a2b932a2914091326180412190a397a097b3967693b293a19390638043439140919031
private theorem box5674_7_gram32_checked : box5674_7_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram32_run (by decide +kernel)

private def box5674_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram31_right.bind (run row5674Orientation.signs 8 0x92a5a2b3ba3295212130321051a9a295a2b351b3b2a395a2b162ba52a1322130b396a295a2b3b2a3ba9395a2b932a397b3963296a2b3b2a3ba93a293b932))).map Grid.toRows)
private def box5674_7_gram33_run0 : Option (Grid 12) := box5674_7_gram33_run0Rows.map Grid.ofRows
private theorem box5674_7_gram33_run0_eq : (box5674_7_gram31_right.bind (run row5674Orientation.signs 8 0x92a5a2b3ba3295212130321051a9a295a2b351b3b2a395a2b162ba52a1322130b396a295a2b3b2a3ba9395a2b932a397b3963296a2b3b2a3ba93a293b932)) = box5674_7_gram33_run0 := by decide +kernel

private def box5674_7_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram33_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3ba3295212130321051a9a295a2b351b3b2a395a2b162ba52a1322130b396a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_7_gram33_run8 : Option (Grid 12) := box5674_7_gram33_run8Rows.map Grid.ofRows
private theorem box5674_7_gram33_run8_eq : (box5674_7_gram33_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3ba3295212130321051a9a295a2b351b3b2a395a2b162ba52a1322130b396a295a2b3b2a3ba9395a2b932)) = box5674_7_gram33_run8 := by decide +kernel

private def box5674_7_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram33_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3ba3295212130321051a9a295a2b351b3b2a395a2b162ba52a132))).map Grid.toRows)
private def box5674_7_gram33_run16 : Option (Grid 12) := box5674_7_gram33_run16Rows.map Grid.ofRows
private theorem box5674_7_gram33_run16_eq : (box5674_7_gram33_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3ba3295212130321051a9a295a2b351b3b2a395a2b162ba52a132)) = box5674_7_gram33_run16 := by decide +kernel

private def box5674_7_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram33_run16.bind (run row5674Orientation.signs 7 0x92a5a2b3ba3295212130321051a9))).map Grid.toRows)
private def box5674_7_gram33_run24 : Option (Grid 12) := box5674_7_gram33_run24Rows.map Grid.ofRows
private theorem box5674_7_gram33_run24_eq : (box5674_7_gram33_run16.bind (run row5674Orientation.signs 7 0x92a5a2b3ba3295212130321051a9)) = box5674_7_gram33_run24 := by decide +kernel

private theorem box5674_7_gram33_run : box5674_7_gram31_right.bind (run row5674Orientation.signs 31 0x92a5a2b3ba3295212130321051a9a295a2b351b3b2a395a2b162ba52a1322130b396a295a2b3b2a3ba9395a2b932a397b3963296a2b3b2a3ba93a293b932) = box5674_7_gram33_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x92a5a2b3ba3295212130321051a9a295a2b351b3b2a395a2b162ba52a1322130b396a295a2b3b2a3ba9395a2b932a397b3963296a2b3b2a3ba93a293b932 box5674_7_gram33_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x92a5a2b3ba3295212130321051a9a295a2b351b3b2a395a2b162ba52a1322130b396a295a2b3b2a3ba9395a2b932 box5674_7_gram33_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x92a5a2b3ba3295212130321051a9a295a2b351b3b2a395a2b162ba52a132 box5674_7_gram33_run16_eq (box5674_7_gram33_run24_eq)))

def box5674_7_gram33 : Tree 12 := .close 31 0x92a5a2b3ba3295212130321051a9a295a2b351b3b2a395a2b162ba52a1322130b396a295a2b3b2a3ba9395a2b932a397b3963296a2b3b2a3ba93a293b932
private theorem box5674_7_gram33_checked : box5674_7_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram33_run (by decide +kernel)

def box5674_7_gram31 : Tree 12 := .split 4 0xa29595a2a291a193 3 9 (-147702552865197) box5674_7_gram32 box5674_7_gram33
private theorem box5674_7_gram31_checked : box5674_7_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram31_run box5674_7_gram31_left_eq box5674_7_gram31_right_eq box5674_7_gram32_checked box5674_7_gram33_checked

def box5674_7_gram27 : Tree 12 := .split 6 0xa1b3a063b162a697a397b932 1 9 (42544628525603) box5674_7_gram28 box5674_7_gram31
private theorem box5674_7_gram27_checked : box5674_7_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram27_run box5674_7_gram27_left_eq box5674_7_gram27_right_eq box5674_7_gram28_checked box5674_7_gram31_checked

private def box5674_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram26_right.bind (run row5674Orientation.signs 3 0xa1b3a397b162))).map Grid.toRows)
private def box5674_7_gram34_run0 : Option (Grid 12) := box5674_7_gram34_run0Rows.map Grid.ofRows
private theorem box5674_7_gram34_run0_eq : (box5674_7_gram26_right.bind (run row5674Orientation.signs 3 0xa1b3a397b162)) = box5674_7_gram34_run0 := by decide +kernel

private theorem box5674_7_gram34_run : box5674_7_gram26_right.bind (run row5674Orientation.signs 3 0xa1b3a397b162) = box5674_7_gram34_run0 :=
  box5674_7_gram34_run0_eq

private def box5674_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram34_run0 0 0 1 9 (42544628525603) false).map Grid.toRows)
private def box5674_7_gram34_left : Option (Grid 12) := box5674_7_gram34_leftRows.map Grid.ofRows
private theorem box5674_7_gram34_left_eq : splitChild? row5674Orientation.signs box5674_7_gram34_run0 0 0 1 9 (42544628525603) false = box5674_7_gram34_left := by decide +kernel

private def box5674_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram34_run0 0 0 1 9 (42544628525603) true).map Grid.toRows)
private def box5674_7_gram34_right : Option (Grid 12) := box5674_7_gram34_rightRows.map Grid.ofRows
private theorem box5674_7_gram34_right_eq : splitChild? row5674Orientation.signs box5674_7_gram34_run0 0 0 1 9 (42544628525603) true = box5674_7_gram34_right := by decide +kernel

private def box5674_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram34_left.bind (run row5674Orientation.signs 3 0x403143919261))).map Grid.toRows)
private def box5674_7_gram35_run0 : Option (Grid 12) := box5674_7_gram35_run0Rows.map Grid.ofRows
private theorem box5674_7_gram35_run0_eq : (box5674_7_gram34_left.bind (run row5674Orientation.signs 3 0x403143919261)) = box5674_7_gram35_run0 := by decide +kernel

private theorem box5674_7_gram35_run : box5674_7_gram34_left.bind (run row5674Orientation.signs 3 0x403143919261) = box5674_7_gram35_run0 :=
  box5674_7_gram35_run0_eq

private def box5674_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram35_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5674_7_gram35_left : Option (Grid 12) := box5674_7_gram35_leftRows.map Grid.ofRows
private theorem box5674_7_gram35_left_eq : splitChild? row5674Orientation.signs box5674_7_gram35_run0 0 0 3 9 (-147702552865197) false = box5674_7_gram35_left := by decide +kernel

private def box5674_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram35_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5674_7_gram35_right : Option (Grid 12) := box5674_7_gram35_rightRows.map Grid.ofRows
private theorem box5674_7_gram35_right_eq : splitChild? row5674Orientation.signs box5674_7_gram35_run0 0 0 3 9 (-147702552865197) true = box5674_7_gram35_right := by decide +kernel

private def box5674_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram35_left.bind (run row5674Orientation.signs 8 0x72a57293a2917590906395a25062a1326032a291326121903210a176a295716395a26592a29192612190a6977693a1939063))).map Grid.toRows)
private def box5674_7_gram36_run0 : Option (Grid 12) := box5674_7_gram36_run0Rows.map Grid.ofRows
private theorem box5674_7_gram36_run0_eq : (box5674_7_gram35_left.bind (run row5674Orientation.signs 8 0x72a57293a2917590906395a25062a1326032a291326121903210a176a295716395a26592a29192612190a6977693a1939063)) = box5674_7_gram36_run0 := by decide +kernel

private def box5674_7_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram36_run0.bind (run row5674Orientation.signs 8 0x72a57293a2917590906395a25062a1326032a291326121903210a176a295716395a2))).map Grid.toRows)
private def box5674_7_gram36_run8 : Option (Grid 12) := box5674_7_gram36_run8Rows.map Grid.ofRows
private theorem box5674_7_gram36_run8_eq : (box5674_7_gram36_run0.bind (run row5674Orientation.signs 8 0x72a57293a2917590906395a25062a1326032a291326121903210a176a295716395a2)) = box5674_7_gram36_run8 := by decide +kernel

private def box5674_7_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram36_run8.bind (run row5674Orientation.signs 8 0x72a57293a2917590906395a25062a1326032))).map Grid.toRows)
private def box5674_7_gram36_run16 : Option (Grid 12) := box5674_7_gram36_run16Rows.map Grid.ofRows
private theorem box5674_7_gram36_run16_eq : (box5674_7_gram36_run8.bind (run row5674Orientation.signs 8 0x72a57293a2917590906395a25062a1326032)) = box5674_7_gram36_run16 := by decide +kernel

private def box5674_7_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram36_run16.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_7_gram36_run24 : Option (Grid 12) := box5674_7_gram36_run24Rows.map Grid.ofRows
private theorem box5674_7_gram36_run24_eq : (box5674_7_gram36_run16.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_7_gram36_run24 := by decide +kernel

private theorem box5674_7_gram36_run : box5674_7_gram35_left.bind (run row5674Orientation.signs 25 0x72a57293a2917590906395a25062a1326032a291326121903210a176a295716395a26592a29192612190a6977693a1939063) = box5674_7_gram36_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x72a57293a2917590906395a25062a1326032a291326121903210a176a295716395a26592a29192612190a6977693a1939063 box5674_7_gram36_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x72a57293a2917590906395a25062a1326032a291326121903210a176a295716395a2 box5674_7_gram36_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x72a57293a2917590906395a25062a1326032 box5674_7_gram36_run16_eq (box5674_7_gram36_run24_eq)))

def box5674_7_gram36 : Tree 12 := .close 25 0x72a57293a2917590906395a25062a1326032a291326121903210a176a295716395a26592a29192612190a6977693a1939063
private theorem box5674_7_gram36_checked : box5674_7_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram36_run (by decide +kernel)

private def box5674_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram35_right.bind (run row5674Orientation.signs 8 0x21b6b1846193b2438192b43282913291824193219870423021304310921042103210b396b29321939063b9326032329140919031))).map Grid.toRows)
private def box5674_7_gram37_run0 : Option (Grid 12) := box5674_7_gram37_run0Rows.map Grid.ofRows
private theorem box5674_7_gram37_run0_eq : (box5674_7_gram35_right.bind (run row5674Orientation.signs 8 0x21b6b1846193b2438192b43282913291824193219870423021304310921042103210b396b29321939063b9326032329140919031)) = box5674_7_gram37_run0 := by decide +kernel

private def box5674_7_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram37_run0.bind (run row5674Orientation.signs 8 0x21b6b1846193b2438192b43282913291824193219870423021304310921042103210b396))).map Grid.toRows)
private def box5674_7_gram37_run8 : Option (Grid 12) := box5674_7_gram37_run8Rows.map Grid.ofRows
private theorem box5674_7_gram37_run8_eq : (box5674_7_gram37_run0.bind (run row5674Orientation.signs 8 0x21b6b1846193b2438192b43282913291824193219870423021304310921042103210b396)) = box5674_7_gram37_run8 := by decide +kernel

private def box5674_7_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram37_run8.bind (run row5674Orientation.signs 8 0x21b6b1846193b2438192b4328291329182419321))).map Grid.toRows)
private def box5674_7_gram37_run16 : Option (Grid 12) := box5674_7_gram37_run16Rows.map Grid.ofRows
private theorem box5674_7_gram37_run16_eq : (box5674_7_gram37_run8.bind (run row5674Orientation.signs 8 0x21b6b1846193b2438192b4328291329182419321)) = box5674_7_gram37_run16 := by decide +kernel

private def box5674_7_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram37_run16.bind (run row5674Orientation.signs 2 0x21b6b184))).map Grid.toRows)
private def box5674_7_gram37_run24 : Option (Grid 12) := box5674_7_gram37_run24Rows.map Grid.ofRows
private theorem box5674_7_gram37_run24_eq : (box5674_7_gram37_run16.bind (run row5674Orientation.signs 2 0x21b6b184)) = box5674_7_gram37_run24 := by decide +kernel

private theorem box5674_7_gram37_run : box5674_7_gram35_right.bind (run row5674Orientation.signs 26 0x21b6b1846193b2438192b43282913291824193219870423021304310921042103210b396b29321939063b9326032329140919031) = box5674_7_gram37_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x21b6b1846193b2438192b43282913291824193219870423021304310921042103210b396b29321939063b9326032329140919031 box5674_7_gram37_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x21b6b1846193b2438192b43282913291824193219870423021304310921042103210b396 box5674_7_gram37_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x21b6b1846193b2438192b4328291329182419321 box5674_7_gram37_run16_eq (box5674_7_gram37_run24_eq)))

def box5674_7_gram37 : Tree 12 := .close 26 0x21b6b1846193b2438192b43282913291824193219870423021304310921042103210b396b29321939063b9326032329140919031
private theorem box5674_7_gram37_checked : box5674_7_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram37_run (by decide +kernel)

def box5674_7_gram35 : Tree 12 := .split 3 0x403143919261 3 9 (-147702552865197) box5674_7_gram36 box5674_7_gram37
private theorem box5674_7_gram35_checked : box5674_7_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram35_run box5674_7_gram35_left_eq box5674_7_gram35_right_eq box5674_7_gram36_checked box5674_7_gram37_checked

private def box5674_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram34_right.bind (run row5674Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box5674_7_gram38_run0 : Option (Grid 12) := box5674_7_gram38_run0Rows.map Grid.ofRows
private theorem box5674_7_gram38_run0_eq : (box5674_7_gram34_right.bind (run row5674Orientation.signs 2 0x40314391)) = box5674_7_gram38_run0 := by decide +kernel

private theorem box5674_7_gram38_run : box5674_7_gram34_right.bind (run row5674Orientation.signs 2 0x40314391) = box5674_7_gram38_run0 :=
  box5674_7_gram38_run0_eq

private def box5674_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram38_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5674_7_gram38_left : Option (Grid 12) := box5674_7_gram38_leftRows.map Grid.ofRows
private theorem box5674_7_gram38_left_eq : splitChild? row5674Orientation.signs box5674_7_gram38_run0 0 0 3 9 (-147702552865197) false = box5674_7_gram38_left := by decide +kernel

private def box5674_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram38_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5674_7_gram38_right : Option (Grid 12) := box5674_7_gram38_rightRows.map Grid.ofRows
private theorem box5674_7_gram38_right_eq : splitChild? row5674Orientation.signs box5674_7_gram38_run0 0 0 3 9 (-147702552865197) true = box5674_7_gram38_right := by decide +kernel

private def box5674_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram38_left.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a29121903210a176a2959173b263716395a2a2914091326180412190b3968276a69376937293a19390638043439140919031))).map Grid.toRows)
private def box5674_7_gram39_run0 : Option (Grid 12) := box5674_7_gram39_run0Rows.map Grid.ofRows
private theorem box5674_7_gram39_run0_eq : (box5674_7_gram38_left.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a29121903210a176a2959173b263716395a2a2914091326180412190b3968276a69376937293a19390638043439140919031)) = box5674_7_gram39_run0 := by decide +kernel

private def box5674_7_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram39_run0.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a29121903210a176a2959173b263716395a2a2914091326180412190b3968276a693))).map Grid.toRows)
private def box5674_7_gram39_run8 : Option (Grid 12) := box5674_7_gram39_run8Rows.map Grid.ofRows
private theorem box5674_7_gram39_run8_eq : (box5674_7_gram39_run0.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a29121903210a176a2959173b263716395a2a2914091326180412190b3968276a693)) = box5674_7_gram39_run8 := by decide +kernel

private def box5674_7_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram39_run8.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a29121903210a176a2959173b263716395a2))).map Grid.toRows)
private def box5674_7_gram39_run16 : Option (Grid 12) := box5674_7_gram39_run16Rows.map Grid.ofRows
private theorem box5674_7_gram39_run16_eq : (box5674_7_gram39_run8.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a29121903210a176a2959173b263716395a2)) = box5674_7_gram39_run16 := by decide +kernel

private def box5674_7_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram39_run16.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a291))).map Grid.toRows)
private def box5674_7_gram39_run24 : Option (Grid 12) := box5674_7_gram39_run24Rows.map Grid.ofRows
private theorem box5674_7_gram39_run24_eq : (box5674_7_gram39_run16.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a291)) = box5674_7_gram39_run24 := by decide +kernel

private def box5674_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram39_run24.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a275907490))).map Grid.toRows)
private def box5674_7_gram39_run32 : Option (Grid 12) := box5674_7_gram39_run32Rows.map Grid.ofRows
private theorem box5674_7_gram39_run32_eq : (box5674_7_gram39_run24.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a275907490)) = box5674_7_gram39_run32 := by decide +kernel

private def box5674_7_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram39_run32.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b4304230))).map Grid.toRows)
private def box5674_7_gram39_run40 : Option (Grid 12) := box5674_7_gram39_run40Rows.map Grid.ofRows
private theorem box5674_7_gram39_run40_eq : (box5674_7_gram39_run32.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b4304230)) = box5674_7_gram39_run40 := by decide +kernel

private def box5674_7_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram39_run40.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032))).map Grid.toRows)
private def box5674_7_gram39_run48 : Option (Grid 12) := box5674_7_gram39_run48Rows.map Grid.ofRows
private theorem box5674_7_gram39_run48_eq : (box5674_7_gram39_run40.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032)) = box5674_7_gram39_run48 := by decide +kernel

private def box5674_7_gram39_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram39_run48.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b184))).map Grid.toRows)
private def box5674_7_gram39_run56 : Option (Grid 12) := box5674_7_gram39_run56Rows.map Grid.ofRows
private theorem box5674_7_gram39_run56_eq : (box5674_7_gram39_run48.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b184)) = box5674_7_gram39_run56 := by decide +kernel

private def box5674_7_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram39_run56.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b921))).map Grid.toRows)
private def box5674_7_gram39_run64 : Option (Grid 12) := box5674_7_gram39_run64Rows.map Grid.ofRows
private theorem box5674_7_gram39_run64_eq : (box5674_7_gram39_run56.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b921)) = box5674_7_gram39_run64 := by decide +kernel

private def box5674_7_gram39_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram39_run64.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a28192))).map Grid.toRows)
private def box5674_7_gram39_run72 : Option (Grid 12) := box5674_7_gram39_run72Rows.map Grid.ofRows
private theorem box5674_7_gram39_run72_eq : (box5674_7_gram39_run64.bind (run row5674Orientation.signs 8 0x713232b1b261213032103297b39672a5a295b184729395a28192)) = box5674_7_gram39_run72 := by decide +kernel

private def box5674_7_gram39_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram39_run72.bind (run row5674Orientation.signs 5 0x713232b1b26121303210))).map Grid.toRows)
private def box5674_7_gram39_run80 : Option (Grid 12) := box5674_7_gram39_run80Rows.map Grid.ofRows
private theorem box5674_7_gram39_run80_eq : (box5674_7_gram39_run72.bind (run row5674Orientation.signs 5 0x713232b1b26121303210)) = box5674_7_gram39_run80 := by decide +kernel

private theorem box5674_7_gram39_run : box5674_7_gram38_left.bind (run row5674Orientation.signs 85 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a29121903210a176a2959173b263716395a2a2914091326180412190b3968276a69376937293a19390638043439140919031) = box5674_7_gram39_run80 :=
  run_from_eq row5674Orientation.signs 8 77 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a29121903210a176a2959173b263716395a2a2914091326180412190b3968276a69376937293a19390638043439140919031 box5674_7_gram39_run0_eq (run_from_eq row5674Orientation.signs 8 69 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a29121903210a176a2959173b263716395a2a2914091326180412190b3968276a693 box5674_7_gram39_run8_eq (run_from_eq row5674Orientation.signs 8 61 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a29121903210a176a2959173b263716395a2 box5674_7_gram39_run16_eq (run_from_eq row5674Orientation.signs 8 53 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a291 box5674_7_gram39_run24_eq (run_from_eq row5674Orientation.signs 8 45 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a275907490 box5674_7_gram39_run32_eq (run_from_eq row5674Orientation.signs 8 37 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b4304230 box5674_7_gram39_run40_eq (run_from_eq row5674Orientation.signs 8 29 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032 box5674_7_gram39_run48_eq (run_from_eq row5674Orientation.signs 8 21 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b184 box5674_7_gram39_run56_eq (run_from_eq row5674Orientation.signs 8 13 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b921 box5674_7_gram39_run64_eq (run_from_eq row5674Orientation.signs 8 5 0x713232b1b261213032103297b39672a5a295b184729395a28192 box5674_7_gram39_run72_eq (box5674_7_gram39_run80_eq))))))))))

def box5674_7_gram39 : Tree 12 := .close 85 0x713232b1b261213032103297b39672a5a295b184729395a281927192b162b432b291a29182914291b9217590213032103297b39672a5a295b1847293b24395a281925062b932b4326032a29182914291759098704270b430423021303210329772a5a29595a2759074904290a29595a2b162b06250626032a29121903210a176a2959173b263716395a2a2914091326180412190b3968276a69376937293a19390638043439140919031
private theorem box5674_7_gram39_checked : box5674_7_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram39_run (by decide +kernel)

private def box5674_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram38_right.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba9395a2b932429021303210b396a295a2b3b2a3ba9395a2b9322130a697a397b396329682767693b293a2937293a193b932))).map Grid.toRows)
private def box5674_7_gram40_run0 : Option (Grid 12) := box5674_7_gram40_run0Rows.map Grid.ofRows
private theorem box5674_7_gram40_run0_eq : (box5674_7_gram38_right.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba9395a2b932429021303210b396a295a2b3b2a3ba9395a2b9322130a697a397b396329682767693b293a2937293a193b932)) = box5674_7_gram40_run0 := by decide +kernel

private def box5674_7_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram40_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba9395a2b932429021303210b396a295a2b3b2a3ba9395a2b9322130a697a397b396))).map Grid.toRows)
private def box5674_7_gram40_run8 : Option (Grid 12) := box5674_7_gram40_run8Rows.map Grid.ofRows
private theorem box5674_7_gram40_run8_eq : (box5674_7_gram40_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba9395a2b932429021303210b396a295a2b3b2a3ba9395a2b9322130a697a397b396)) = box5674_7_gram40_run8 := by decide +kernel

private def box5674_7_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram40_run8.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba9395a2b932429021303210b396a295a2b3))).map Grid.toRows)
private def box5674_7_gram40_run16 : Option (Grid 12) := box5674_7_gram40_run16Rows.map Grid.ofRows
private theorem box5674_7_gram40_run16_eq : (box5674_7_gram40_run8.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba9395a2b932429021303210b396a295a2b3)) = box5674_7_gram40_run16 := by decide +kernel

private def box5674_7_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram40_run16.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_7_gram40_run24 : Option (Grid 12) := box5674_7_gram40_run24Rows.map Grid.ofRows
private theorem box5674_7_gram40_run24_eq : (box5674_7_gram40_run16.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba93)) = box5674_7_gram40_run24 := by decide +kernel

private def box5674_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram40_run24.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132))).map Grid.toRows)
private def box5674_7_gram40_run32 : Option (Grid 12) := box5674_7_gram40_run32Rows.map Grid.ofRows
private theorem box5674_7_gram40_run32_eq : (box5674_7_gram40_run24.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132)) = box5674_7_gram40_run32 := by decide +kernel

private def box5674_7_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram40_run32.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3))).map Grid.toRows)
private def box5674_7_gram40_run40 : Option (Grid 12) := box5674_7_gram40_run40Rows.map Grid.ofRows
private theorem box5674_7_gram40_run40_eq : (box5674_7_gram40_run32.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3)) = box5674_7_gram40_run40 := by decide +kernel

private def box5674_7_gram40_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram40_run40.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b396))).map Grid.toRows)
private def box5674_7_gram40_run48 : Option (Grid 12) := box5674_7_gram40_run48Rows.map Grid.ofRows
private theorem box5674_7_gram40_run48_eq : (box5674_7_gram40_run40.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b396)) = box5674_7_gram40_run48 := by decide +kernel

private def box5674_7_gram40_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram40_run48.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932))).map Grid.toRows)
private def box5674_7_gram40_run56 : Option (Grid 12) := box5674_7_gram40_run56Rows.map Grid.ofRows
private theorem box5674_7_gram40_run56_eq : (box5674_7_gram40_run48.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932)) = box5674_7_gram40_run56 := by decide +kernel

private def box5674_7_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram40_run56.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396))).map Grid.toRows)
private def box5674_7_gram40_run64 : Option (Grid 12) := box5674_7_gram40_run64Rows.map Grid.ofRows
private theorem box5674_7_gram40_run64_eq : (box5674_7_gram40_run56.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396)) = box5674_7_gram40_run64 := by decide +kernel

private def box5674_7_gram40_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram40_run64.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a29182914291))).map Grid.toRows)
private def box5674_7_gram40_run72 : Option (Grid 12) := box5674_7_gram40_run72Rows.map Grid.ofRows
private theorem box5674_7_gram40_run72_eq : (box5674_7_gram40_run64.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a29182914291)) = box5674_7_gram40_run72 := by decide +kernel

private def box5674_7_gram40_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram40_run72.bind (run row5674Orientation.signs 2 0x21b6b2a5))).map Grid.toRows)
private def box5674_7_gram40_run80 : Option (Grid 12) := box5674_7_gram40_run80Rows.map Grid.ofRows
private theorem box5674_7_gram40_run80_eq : (box5674_7_gram40_run72.bind (run row5674Orientation.signs 2 0x21b6b2a5)) = box5674_7_gram40_run80 := by decide +kernel

private theorem box5674_7_gram40_run : box5674_7_gram38_right.bind (run row5674Orientation.signs 82 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba9395a2b932429021303210b396a295a2b3b2a3ba9395a2b9322130a697a397b396329682767693b293a2937293a193b932) = box5674_7_gram40_run80 :=
  run_from_eq row5674Orientation.signs 8 74 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba9395a2b932429021303210b396a295a2b3b2a3ba9395a2b9322130a697a397b396329682767693b293a2937293a193b932 box5674_7_gram40_run0_eq (run_from_eq row5674Orientation.signs 8 66 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba9395a2b932429021303210b396a295a2b3b2a3ba9395a2b9322130a697a397b396 box5674_7_gram40_run8_eq (run_from_eq row5674Orientation.signs 8 58 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba9395a2b932429021303210b396a295a2b3 box5674_7_gram40_run16_eq (run_from_eq row5674Orientation.signs 8 50 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba93 box5674_7_gram40_run24_eq (run_from_eq row5674Orientation.signs 8 42 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132 box5674_7_gram40_run32_eq (run_from_eq row5674Orientation.signs 8 34 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3 box5674_7_gram40_run40_eq (run_from_eq row5674Orientation.signs 8 26 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b396 box5674_7_gram40_run48_eq (run_from_eq row5674Orientation.signs 8 18 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932 box5674_7_gram40_run56_eq (run_from_eq row5674Orientation.signs 8 10 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396 box5674_7_gram40_run64_eq (run_from_eq row5674Orientation.signs 8 2 0x21b6b2a5b184a2b38192ba32b432a29182914291 box5674_7_gram40_run72_eq (box5674_7_gram40_run80_eq))))))))))

def box5674_7_gram40 : Tree 12 := .close 82 0x21b6b2a5b184a2b38192ba32b432a2918291429192619870b4304230213032103297b396a17672a5b2a3ba9372937192b062b932a132a29180417590213032103297b39672a5a29595a27590a295a2b3a1b3b2a3ba937293906395a2b1625062b932a132603221303210b396a295a2b3b2a3ba9395a2b932429021303210b396a295a2b3b2a3ba9395a2b9322130a697a397b396329682767693b293a2937293a193b932
private theorem box5674_7_gram40_checked : box5674_7_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram40_run (by decide +kernel)

def box5674_7_gram38 : Tree 12 := .split 2 0x40314391 3 9 (-147702552865197) box5674_7_gram39 box5674_7_gram40
private theorem box5674_7_gram38_checked : box5674_7_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram38_run box5674_7_gram38_left_eq box5674_7_gram38_right_eq box5674_7_gram39_checked box5674_7_gram40_checked

def box5674_7_gram34 : Tree 12 := .split 3 0xa1b3a397b162 1 9 (42544628525603) box5674_7_gram35 box5674_7_gram38
private theorem box5674_7_gram34_checked : box5674_7_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram34_run box5674_7_gram34_left_eq box5674_7_gram34_right_eq box5674_7_gram35_checked box5674_7_gram38_checked

def box5674_7_gram26 : Tree 12 := .split 5 0xb263b396b932b2939063 7 9 (-137144582048528) box5674_7_gram27 box5674_7_gram34
private theorem box5674_7_gram26_checked : box5674_7_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram26_run box5674_7_gram26_left_eq box5674_7_gram26_right_eq box5674_7_gram27_checked box5674_7_gram34_checked

def box5674_7_gram18 : Tree 12 := .split 0 0x0 3 9 (-167382825374790) box5674_7_gram19 box5674_7_gram26
private theorem box5674_7_gram18_checked : box5674_7_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram18_run box5674_7_gram18_left_eq box5674_7_gram18_right_eq box5674_7_gram19_checked box5674_7_gram26_checked

private theorem box5674_7_gram41_run : box5674_7_gram17_right.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram17_right :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram17_right

private def box5674_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram17_right 0 0 3 9 (-157746075917059) false).map Grid.toRows)
private def box5674_7_gram41_left : Option (Grid 12) := box5674_7_gram41_leftRows.map Grid.ofRows
private theorem box5674_7_gram41_left_eq : splitChild? row5674Orientation.signs box5674_7_gram17_right 0 0 3 9 (-157746075917059) false = box5674_7_gram41_left := by decide +kernel

private def box5674_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram17_right 0 0 3 9 (-157746075917059) true).map Grid.toRows)
private def box5674_7_gram41_right : Option (Grid 12) := box5674_7_gram41_rightRows.map Grid.ofRows
private theorem box5674_7_gram41_right_eq : splitChild? row5674Orientation.signs box5674_7_gram17_right 0 0 3 9 (-157746075917059) true = box5674_7_gram41_right := by decide +kernel

private def box5674_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram41_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram42_run0 : Option (Grid 12) := box5674_7_gram42_run0Rows.map Grid.ofRows
private theorem box5674_7_gram42_run0_eq : (box5674_7_gram41_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram42_run0 := by decide +kernel

private theorem box5674_7_gram42_run : box5674_7_gram41_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram42_run0 :=
  box5674_7_gram42_run0_eq

def box5674_7_gram42 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram42_checked : box5674_7_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram42_run (by decide +kernel)

private def box5674_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram41_right.bind (run row5674Orientation.signs 4 0xb162b29372939063))).map Grid.toRows)
private def box5674_7_gram43_run0 : Option (Grid 12) := box5674_7_gram43_run0Rows.map Grid.ofRows
private theorem box5674_7_gram43_run0_eq : (box5674_7_gram41_right.bind (run row5674Orientation.signs 4 0xb162b29372939063)) = box5674_7_gram43_run0 := by decide +kernel

private theorem box5674_7_gram43_run : box5674_7_gram41_right.bind (run row5674Orientation.signs 4 0xb162b29372939063) = box5674_7_gram43_run0 :=
  box5674_7_gram43_run0_eq

private def box5674_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram43_run0 0 0 7 9 (-137144582048528) false).map Grid.toRows)
private def box5674_7_gram43_left : Option (Grid 12) := box5674_7_gram43_leftRows.map Grid.ofRows
private theorem box5674_7_gram43_left_eq : splitChild? row5674Orientation.signs box5674_7_gram43_run0 0 0 7 9 (-137144582048528) false = box5674_7_gram43_left := by decide +kernel

private def box5674_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram43_run0 0 0 7 9 (-137144582048528) true).map Grid.toRows)
private def box5674_7_gram43_right : Option (Grid 12) := box5674_7_gram43_rightRows.map Grid.ofRows
private theorem box5674_7_gram43_right_eq : splitChild? row5674Orientation.signs box5674_7_gram43_run0 0 0 7 9 (-137144582048528) true = box5674_7_gram43_right := by decide +kernel

private def box5674_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram43_left.bind (run row5674Orientation.signs 4 0xa293a39782767693))).map Grid.toRows)
private def box5674_7_gram44_run0 : Option (Grid 12) := box5674_7_gram44_run0Rows.map Grid.ofRows
private theorem box5674_7_gram44_run0_eq : (box5674_7_gram43_left.bind (run row5674Orientation.signs 4 0xa293a39782767693)) = box5674_7_gram44_run0 := by decide +kernel

private theorem box5674_7_gram44_run : box5674_7_gram43_left.bind (run row5674Orientation.signs 4 0xa293a39782767693) = box5674_7_gram44_run0 :=
  box5674_7_gram44_run0_eq

private def box5674_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram44_run0 0 0 1 9 (85340682631251) false).map Grid.toRows)
private def box5674_7_gram44_left : Option (Grid 12) := box5674_7_gram44_leftRows.map Grid.ofRows
private theorem box5674_7_gram44_left_eq : splitChild? row5674Orientation.signs box5674_7_gram44_run0 0 0 1 9 (85340682631251) false = box5674_7_gram44_left := by decide +kernel

private def box5674_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram44_run0 0 0 1 9 (85340682631251) true).map Grid.toRows)
private def box5674_7_gram44_right : Option (Grid 12) := box5674_7_gram44_rightRows.map Grid.ofRows
private theorem box5674_7_gram44_right_eq : splitChild? row5674Orientation.signs box5674_7_gram44_run0 0 0 1 9 (85340682631251) true = box5674_7_gram44_right := by decide +kernel

private def box5674_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram44_left.bind (run row5674Orientation.signs 8 0x95a28192b0628291a295a2b3b2a3ba9395a2b9329870a2b380417490b396a295b2a3ba93804395a2b932439140919031))).map Grid.toRows)
private def box5674_7_gram45_run0 : Option (Grid 12) := box5674_7_gram45_run0Rows.map Grid.ofRows
private theorem box5674_7_gram45_run0_eq : (box5674_7_gram44_left.bind (run row5674Orientation.signs 8 0x95a28192b0628291a295a2b3b2a3ba9395a2b9329870a2b380417490b396a295b2a3ba93804395a2b932439140919031)) = box5674_7_gram45_run0 := by decide +kernel

private def box5674_7_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram45_run0.bind (run row5674Orientation.signs 8 0x95a28192b0628291a295a2b3b2a3ba9395a2b9329870a2b380417490b396a295))).map Grid.toRows)
private def box5674_7_gram45_run8 : Option (Grid 12) := box5674_7_gram45_run8Rows.map Grid.ofRows
private theorem box5674_7_gram45_run8_eq : (box5674_7_gram45_run0.bind (run row5674Orientation.signs 8 0x95a28192b0628291a295a2b3b2a3ba9395a2b9329870a2b380417490b396a295)) = box5674_7_gram45_run8 := by decide +kernel

private def box5674_7_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram45_run8.bind (run row5674Orientation.signs 8 0x95a28192b0628291a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_7_gram45_run16 : Option (Grid 12) := box5674_7_gram45_run16Rows.map Grid.ofRows
private theorem box5674_7_gram45_run16_eq : (box5674_7_gram45_run8.bind (run row5674Orientation.signs 8 0x95a28192b0628291a295a2b3b2a3ba93)) = box5674_7_gram45_run16 := by decide +kernel

private theorem box5674_7_gram45_run : box5674_7_gram44_left.bind (run row5674Orientation.signs 24 0x95a28192b0628291a295a2b3b2a3ba9395a2b9329870a2b380417490b396a295b2a3ba93804395a2b932439140919031) = box5674_7_gram45_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x95a28192b0628291a295a2b3b2a3ba9395a2b9329870a2b380417490b396a295b2a3ba93804395a2b932439140919031 box5674_7_gram45_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x95a28192b0628291a295a2b3b2a3ba9395a2b9329870a2b380417490b396a295 box5674_7_gram45_run8_eq (box5674_7_gram45_run16_eq))

private def box5674_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram45_run16 0 0 3 9 (-142884178136332) false).map Grid.toRows)
private def box5674_7_gram45_left : Option (Grid 12) := box5674_7_gram45_leftRows.map Grid.ofRows
private theorem box5674_7_gram45_left_eq : splitChild? row5674Orientation.signs box5674_7_gram45_run16 0 0 3 9 (-142884178136332) false = box5674_7_gram45_left := by decide +kernel

private def box5674_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram45_run16 0 0 3 9 (-142884178136332) true).map Grid.toRows)
private def box5674_7_gram45_right : Option (Grid 12) := box5674_7_gram45_rightRows.map Grid.ofRows
private theorem box5674_7_gram45_right_eq : splitChild? row5674Orientation.signs box5674_7_gram45_run16 0 0 3 9 (-142884178136332) true = box5674_7_gram45_right := by decide +kernel

private def box5674_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram45_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram46_run0 : Option (Grid 12) := box5674_7_gram46_run0Rows.map Grid.ofRows
private theorem box5674_7_gram46_run0_eq : (box5674_7_gram45_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram46_run0 := by decide +kernel

private theorem box5674_7_gram46_run : box5674_7_gram45_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram46_run0 :=
  box5674_7_gram46_run0_eq

def box5674_7_gram46 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram46_checked : box5674_7_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram46_run (by decide +kernel)

private def box5674_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram45_right.bind (run row5674Orientation.signs 8 0xb532b26121305320321053a921b6b18495b38192b1625062b932603282919870b470213053a9a397b3963296b2a3ba93b7939063b932))).map Grid.toRows)
private def box5674_7_gram47_run0 : Option (Grid 12) := box5674_7_gram47_run0Rows.map Grid.ofRows
private theorem box5674_7_gram47_run0_eq : (box5674_7_gram45_right.bind (run row5674Orientation.signs 8 0xb532b26121305320321053a921b6b18495b38192b1625062b932603282919870b470213053a9a397b3963296b2a3ba93b7939063b932)) = box5674_7_gram47_run0 := by decide +kernel

private def box5674_7_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram47_run0.bind (run row5674Orientation.signs 8 0xb532b26121305320321053a921b6b18495b38192b1625062b932603282919870b470213053a9))).map Grid.toRows)
private def box5674_7_gram47_run8 : Option (Grid 12) := box5674_7_gram47_run8Rows.map Grid.ofRows
private theorem box5674_7_gram47_run8_eq : (box5674_7_gram47_run0.bind (run row5674Orientation.signs 8 0xb532b26121305320321053a921b6b18495b38192b1625062b932603282919870b470213053a9)) = box5674_7_gram47_run8 := by decide +kernel

private def box5674_7_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram47_run8.bind (run row5674Orientation.signs 8 0xb532b26121305320321053a921b6b18495b38192b162))).map Grid.toRows)
private def box5674_7_gram47_run16 : Option (Grid 12) := box5674_7_gram47_run16Rows.map Grid.ofRows
private theorem box5674_7_gram47_run16_eq : (box5674_7_gram47_run8.bind (run row5674Orientation.signs 8 0xb532b26121305320321053a921b6b18495b38192b162)) = box5674_7_gram47_run16 := by decide +kernel

private def box5674_7_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram47_run16.bind (run row5674Orientation.signs 3 0xb532b2612130))).map Grid.toRows)
private def box5674_7_gram47_run24 : Option (Grid 12) := box5674_7_gram47_run24Rows.map Grid.ofRows
private theorem box5674_7_gram47_run24_eq : (box5674_7_gram47_run16.bind (run row5674Orientation.signs 3 0xb532b2612130)) = box5674_7_gram47_run24 := by decide +kernel

private theorem box5674_7_gram47_run : box5674_7_gram45_right.bind (run row5674Orientation.signs 27 0xb532b26121305320321053a921b6b18495b38192b1625062b932603282919870b470213053a9a397b3963296b2a3ba93b7939063b932) = box5674_7_gram47_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0xb532b26121305320321053a921b6b18495b38192b1625062b932603282919870b470213053a9a397b3963296b2a3ba93b7939063b932 box5674_7_gram47_run0_eq (run_from_eq row5674Orientation.signs 8 11 0xb532b26121305320321053a921b6b18495b38192b1625062b932603282919870b470213053a9 box5674_7_gram47_run8_eq (run_from_eq row5674Orientation.signs 8 3 0xb532b26121305320321053a921b6b18495b38192b162 box5674_7_gram47_run16_eq (box5674_7_gram47_run24_eq)))

def box5674_7_gram47 : Tree 12 := .close 27 0xb532b26121305320321053a921b6b18495b38192b1625062b932603282919870b470213053a9a397b3963296b2a3ba93b7939063b932
private theorem box5674_7_gram47_checked : box5674_7_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram47_run (by decide +kernel)

def box5674_7_gram45 : Tree 12 := .split 24 0x95a28192b0628291a295a2b3b2a3ba9395a2b9329870a2b380417490b396a295b2a3ba93804395a2b932439140919031 3 9 (-142884178136332) box5674_7_gram46 box5674_7_gram47
private theorem box5674_7_gram45_checked : box5674_7_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram45_run box5674_7_gram45_left_eq box5674_7_gram45_right_eq box5674_7_gram46_checked box5674_7_gram47_checked

private def box5674_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram44_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram48_run0 : Option (Grid 12) := box5674_7_gram48_run0Rows.map Grid.ofRows
private theorem box5674_7_gram48_run0_eq : (box5674_7_gram44_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram48_run0 := by decide +kernel

private theorem box5674_7_gram48_run : box5674_7_gram44_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram48_run0 :=
  box5674_7_gram48_run0_eq

def box5674_7_gram48 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram48_checked : box5674_7_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram48_run (by decide +kernel)

def box5674_7_gram44 : Tree 12 := .split 4 0xa293a39782767693 1 9 (85340682631251) box5674_7_gram45 box5674_7_gram48
private theorem box5674_7_gram44_checked : box5674_7_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram44_run box5674_7_gram44_left_eq box5674_7_gram44_right_eq box5674_7_gram45_checked box5674_7_gram48_checked

private def box5674_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram43_right.bind (run row5674Orientation.signs 8 0x429040919031a1b3a19391737163a3977693))).map Grid.toRows)
private def box5674_7_gram49_run0 : Option (Grid 12) := box5674_7_gram49_run0Rows.map Grid.ofRows
private theorem box5674_7_gram49_run0_eq : (box5674_7_gram43_right.bind (run row5674Orientation.signs 8 0x429040919031a1b3a19391737163a3977693)) = box5674_7_gram49_run0 := by decide +kernel

private def box5674_7_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram49_run0.bind (run row5674Orientation.signs 1 0x4290))).map Grid.toRows)
private def box5674_7_gram49_run8 : Option (Grid 12) := box5674_7_gram49_run8Rows.map Grid.ofRows
private theorem box5674_7_gram49_run8_eq : (box5674_7_gram49_run0.bind (run row5674Orientation.signs 1 0x4290)) = box5674_7_gram49_run8 := by decide +kernel

private theorem box5674_7_gram49_run : box5674_7_gram43_right.bind (run row5674Orientation.signs 9 0x429040919031a1b3a19391737163a3977693) = box5674_7_gram49_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x429040919031a1b3a19391737163a3977693 box5674_7_gram49_run0_eq (box5674_7_gram49_run8_eq)

private def box5674_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram49_run8 0 0 1 9 (80466864483759) false).map Grid.toRows)
private def box5674_7_gram49_left : Option (Grid 12) := box5674_7_gram49_leftRows.map Grid.ofRows
private theorem box5674_7_gram49_left_eq : splitChild? row5674Orientation.signs box5674_7_gram49_run8 0 0 1 9 (80466864483759) false = box5674_7_gram49_left := by decide +kernel

private def box5674_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram49_run8 0 0 1 9 (80466864483759) true).map Grid.toRows)
private def box5674_7_gram49_right : Option (Grid 12) := box5674_7_gram49_rightRows.map Grid.ofRows
private theorem box5674_7_gram49_right_eq : splitChild? row5674Orientation.signs box5674_7_gram49_run8 0 0 1 9 (80466864483759) true = box5674_7_gram49_right := by decide +kernel

private def box5674_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram49_left.bind (run row5674Orientation.signs 8 0xa1b3b162a295b2a3ba9395a2b396b9328041a2958294804395a24391a291429140919031))).map Grid.toRows)
private def box5674_7_gram50_run0 : Option (Grid 12) := box5674_7_gram50_run0Rows.map Grid.ofRows
private theorem box5674_7_gram50_run0_eq : (box5674_7_gram49_left.bind (run row5674Orientation.signs 8 0xa1b3b162a295b2a3ba9395a2b396b9328041a2958294804395a24391a291429140919031)) = box5674_7_gram50_run0 := by decide +kernel

private def box5674_7_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram50_run0.bind (run row5674Orientation.signs 8 0xa1b3b162a295b2a3ba9395a2b396b9328041a295))).map Grid.toRows)
private def box5674_7_gram50_run8 : Option (Grid 12) := box5674_7_gram50_run8Rows.map Grid.ofRows
private theorem box5674_7_gram50_run8_eq : (box5674_7_gram50_run0.bind (run row5674Orientation.signs 8 0xa1b3b162a295b2a3ba9395a2b396b9328041a295)) = box5674_7_gram50_run8 := by decide +kernel

private def box5674_7_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram50_run8.bind (run row5674Orientation.signs 2 0xa1b3b162))).map Grid.toRows)
private def box5674_7_gram50_run16 : Option (Grid 12) := box5674_7_gram50_run16Rows.map Grid.ofRows
private theorem box5674_7_gram50_run16_eq : (box5674_7_gram50_run8.bind (run row5674Orientation.signs 2 0xa1b3b162)) = box5674_7_gram50_run16 := by decide +kernel

private theorem box5674_7_gram50_run : box5674_7_gram49_left.bind (run row5674Orientation.signs 18 0xa1b3b162a295b2a3ba9395a2b396b9328041a2958294804395a24391a291429140919031) = box5674_7_gram50_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0xa1b3b162a295b2a3ba9395a2b396b9328041a2958294804395a24391a291429140919031 box5674_7_gram50_run0_eq (run_from_eq row5674Orientation.signs 8 2 0xa1b3b162a295b2a3ba9395a2b396b9328041a295 box5674_7_gram50_run8_eq (box5674_7_gram50_run16_eq))

private def box5674_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram50_run16 0 0 3 9 (-142884178136332) false).map Grid.toRows)
private def box5674_7_gram50_left : Option (Grid 12) := box5674_7_gram50_leftRows.map Grid.ofRows
private theorem box5674_7_gram50_left_eq : splitChild? row5674Orientation.signs box5674_7_gram50_run16 0 0 3 9 (-142884178136332) false = box5674_7_gram50_left := by decide +kernel

private def box5674_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram50_run16 0 0 3 9 (-142884178136332) true).map Grid.toRows)
private def box5674_7_gram50_right : Option (Grid 12) := box5674_7_gram50_rightRows.map Grid.ofRows
private theorem box5674_7_gram50_right_eq : splitChild? row5674Orientation.signs box5674_7_gram50_run16 0 0 3 9 (-142884178136332) true = box5674_7_gram50_right := by decide +kernel

private def box5674_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram50_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram51_run0 : Option (Grid 12) := box5674_7_gram51_run0Rows.map Grid.ofRows
private theorem box5674_7_gram51_run0_eq : (box5674_7_gram50_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram51_run0 := by decide +kernel

private theorem box5674_7_gram51_run : box5674_7_gram50_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram51_run0 :=
  box5674_7_gram51_run0_eq

def box5674_7_gram51 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram51_checked : box5674_7_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram51_run (by decide +kernel)

private def box5674_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram50_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b43021303210b396a295a1b3b2a3ba93a19395a28192b162b0625062b9326032a29198702130a397b3963296b293a1939063b932))).map Grid.toRows)
private def box5674_7_gram52_run0 : Option (Grid 12) := box5674_7_gram52_run0Rows.map Grid.ofRows
private theorem box5674_7_gram52_run0_eq : (box5674_7_gram50_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b43021303210b396a295a1b3b2a3ba93a19395a28192b162b0625062b9326032a29198702130a397b3963296b293a1939063b932)) = box5674_7_gram52_run0 := by decide +kernel

private def box5674_7_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram52_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b43021303210b396a295a1b3b2a3ba93a19395a28192b162b0625062b9326032a2919870))).map Grid.toRows)
private def box5674_7_gram52_run8 : Option (Grid 12) := box5674_7_gram52_run8Rows.map Grid.ofRows
private theorem box5674_7_gram52_run8_eq : (box5674_7_gram52_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b43021303210b396a295a1b3b2a3ba93a19395a28192b162b0625062b9326032a2919870)) = box5674_7_gram52_run8 := by decide +kernel

private def box5674_7_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram52_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b43021303210b396a295a1b3b2a3ba93a19395a2))).map Grid.toRows)
private def box5674_7_gram52_run16 : Option (Grid 12) := box5674_7_gram52_run16Rows.map Grid.ofRows
private theorem box5674_7_gram52_run16_eq : (box5674_7_gram52_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b43021303210b396a295a1b3b2a3ba93a19395a2)) = box5674_7_gram52_run16 := by decide +kernel

private def box5674_7_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram52_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b4302130))).map Grid.toRows)
private def box5674_7_gram52_run24 : Option (Grid 12) := box5674_7_gram52_run24Rows.map Grid.ofRows
private theorem box5674_7_gram52_run24_eq : (box5674_7_gram52_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b4302130)) = box5674_7_gram52_run24 := by decide +kernel

private def box5674_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram52_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932))).map Grid.toRows)
private def box5674_7_gram52_run32 : Option (Grid 12) := box5674_7_gram52_run32Rows.map Grid.ofRows
private theorem box5674_7_gram52_run32_eq : (box5674_7_gram52_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932)) = box5674_7_gram52_run32 := by decide +kernel

private def box5674_7_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram52_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3))).map Grid.toRows)
private def box5674_7_gram52_run40 : Option (Grid 12) := box5674_7_gram52_run40Rows.map Grid.ofRows
private theorem box5674_7_gram52_run40_eq : (box5674_7_gram52_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3)) = box5674_7_gram52_run40 := by decide +kernel

private def box5674_7_gram52_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram52_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590))).map Grid.toRows)
private def box5674_7_gram52_run48 : Option (Grid 12) := box5674_7_gram52_run48Rows.map Grid.ofRows
private theorem box5674_7_gram52_run48_eq : (box5674_7_gram52_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b3729395a2ba32b2617590)) = box5674_7_gram52_run48 := by decide +kernel

private theorem box5674_7_gram52_run : box5674_7_gram50_right.bind (run row5674Orientation.signs 56 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b43021303210b396a295a1b3b2a3ba93a19395a28192b162b0625062b9326032a29198702130a397b3963296b293a1939063b932) = box5674_7_gram52_run48 :=
  run_from_eq row5674Orientation.signs 8 48 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b43021303210b396a295a1b3b2a3ba93a19395a28192b162b0625062b9326032a29198702130a397b3963296b293a1939063b932 box5674_7_gram52_run0_eq (run_from_eq row5674Orientation.signs 8 40 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b43021303210b396a295a1b3b2a3ba93a19395a28192b162b0625062b9326032a2919870 box5674_7_gram52_run8_eq (run_from_eq row5674Orientation.signs 8 32 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b43021303210b396a295a1b3b2a3ba93a19395a2 box5674_7_gram52_run16_eq (run_from_eq row5674Orientation.signs 8 24 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b4302130 box5674_7_gram52_run24_eq (run_from_eq row5674Orientation.signs 8 16 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932 box5674_7_gram52_run32_eq (run_from_eq row5674Orientation.signs 8 8 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3 box5674_7_gram52_run40_eq (box5674_7_gram52_run48_eq))))))

def box5674_7_gram52 : Tree 12 := .close 56 0x72a5a295a2b3729395a2ba32b2617590213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b1625062b932b4326032a291829142917590b43021303210b396a295a1b3b2a3ba93a19395a28192b162b0625062b9326032a29198702130a397b3963296b293a1939063b932
private theorem box5674_7_gram52_checked : box5674_7_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram52_run (by decide +kernel)

def box5674_7_gram50 : Tree 12 := .split 18 0xa1b3b162a295b2a3ba9395a2b396b9328041a2958294804395a24391a291429140919031 3 9 (-142884178136332) box5674_7_gram51 box5674_7_gram52
private theorem box5674_7_gram50_checked : box5674_7_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram50_run box5674_7_gram50_left_eq box5674_7_gram50_right_eq box5674_7_gram51_checked box5674_7_gram52_checked

private def box5674_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram49_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram53_run0 : Option (Grid 12) := box5674_7_gram53_run0Rows.map Grid.ofRows
private theorem box5674_7_gram53_run0_eq : (box5674_7_gram49_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram53_run0 := by decide +kernel

private theorem box5674_7_gram53_run : box5674_7_gram49_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram53_run0 :=
  box5674_7_gram53_run0_eq

def box5674_7_gram53 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram53_checked : box5674_7_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram53_run (by decide +kernel)

def box5674_7_gram49 : Tree 12 := .split 9 0x429040919031a1b3a19391737163a3977693 1 9 (80466864483759) box5674_7_gram50 box5674_7_gram53
private theorem box5674_7_gram49_checked : box5674_7_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram49_run box5674_7_gram49_left_eq box5674_7_gram49_right_eq box5674_7_gram50_checked box5674_7_gram53_checked

def box5674_7_gram43 : Tree 12 := .split 4 0xb162b29372939063 7 9 (-137144582048528) box5674_7_gram44 box5674_7_gram49
private theorem box5674_7_gram43_checked : box5674_7_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram43_run box5674_7_gram43_left_eq box5674_7_gram43_right_eq box5674_7_gram44_checked box5674_7_gram49_checked

def box5674_7_gram41 : Tree 12 := .split 0 0x0 3 9 (-157746075917059) box5674_7_gram42 box5674_7_gram43
private theorem box5674_7_gram41_checked : box5674_7_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram41_run box5674_7_gram41_left_eq box5674_7_gram41_right_eq box5674_7_gram42_checked box5674_7_gram43_checked

def box5674_7_gram17 : Tree 12 := .split 0 0x0 1 9 (63942655578427) box5674_7_gram18 box5674_7_gram41
theorem box5674_7_gram17_checked : box5674_7_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram17_run box5674_7_gram17_left_eq box5674_7_gram17_right_eq box5674_7_gram18_checked box5674_7_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
