module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11107_8_start : Option (Grid 12) := box11107_8_startRows.map Grid.ofRows
private theorem box11107_8_start_eq : (some (angleStart row11107Pattern row11107Cuts (207112806300908, 207482242207841))) = box11107_8_start := by decide +kernel

private def box11107_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_start.bind (run row11107Orientation.signs 5 0xa3b7b8a791a7a7b9b387))).map Grid.toRows)
private def box11107_8_gram0_run0 : Option (Grid 12) := box11107_8_gram0_run0Rows.map Grid.ofRows
private theorem box11107_8_gram0_run0_eq : (box11107_8_start.bind (run row11107Orientation.signs 5 0xa3b7b8a791a7a7b9b387)) = box11107_8_gram0_run0 := by decide +kernel

private theorem box11107_8_gram0_run : box11107_8_start.bind (run row11107Orientation.signs 5 0xa3b7b8a791a7a7b9b387) = box11107_8_gram0_run0 :=
  box11107_8_gram0_run0_eq

private def box11107_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram0_run0 0 0 3 9 (117528569079968) false).map Grid.toRows)
private def box11107_8_gram0_left : Option (Grid 12) := box11107_8_gram0_leftRows.map Grid.ofRows
private theorem box11107_8_gram0_left_eq : splitChild? row11107Orientation.signs box11107_8_gram0_run0 0 0 3 9 (117528569079968) false = box11107_8_gram0_left := by decide +kernel

private def box11107_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram0_run0 0 0 3 9 (117528569079968) true).map Grid.toRows)
private def box11107_8_gram0_right : Option (Grid 12) := box11107_8_gram0_rightRows.map Grid.ofRows
private theorem box11107_8_gram0_right_eq : splitChild? row11107Orientation.signs box11107_8_gram0_run0 0 0 3 9 (117528569079968) true = box11107_8_gram0_right := by decide +kernel

private def box11107_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram0_left.bind (run row11107Orientation.signs 1 0xa397))).map Grid.toRows)
private def box11107_8_gram1_run0 : Option (Grid 12) := box11107_8_gram1_run0Rows.map Grid.ofRows
private theorem box11107_8_gram1_run0_eq : (box11107_8_gram0_left.bind (run row11107Orientation.signs 1 0xa397)) = box11107_8_gram1_run0 := by decide +kernel

private theorem box11107_8_gram1_run : box11107_8_gram0_left.bind (run row11107Orientation.signs 1 0xa397) = box11107_8_gram1_run0 :=
  box11107_8_gram1_run0_eq

private def box11107_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram1_run0 0 0 3 9 (72551732516032) false).map Grid.toRows)
private def box11107_8_gram1_left : Option (Grid 12) := box11107_8_gram1_leftRows.map Grid.ofRows
private theorem box11107_8_gram1_left_eq : splitChild? row11107Orientation.signs box11107_8_gram1_run0 0 0 3 9 (72551732516032) false = box11107_8_gram1_left := by decide +kernel

private def box11107_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram1_run0 0 0 3 9 (72551732516032) true).map Grid.toRows)
private def box11107_8_gram1_right : Option (Grid 12) := box11107_8_gram1_rightRows.map Grid.ofRows
private theorem box11107_8_gram1_right_eq : splitChild? row11107Orientation.signs box11107_8_gram1_run0 0 0 3 9 (72551732516032) true = box11107_8_gram1_right := by decide +kernel

private def box11107_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893))).map Grid.toRows)
private def box11107_8_gram2_run0 : Option (Grid 12) := box11107_8_gram2_run0Rows.map Grid.ofRows
private theorem box11107_8_gram2_run0_eq : (box11107_8_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893)) = box11107_8_gram2_run0 := by decide +kernel

private theorem box11107_8_gram2_run : box11107_8_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893) = box11107_8_gram2_run0 :=
  box11107_8_gram2_run0_eq

def box11107_8_gram2 : Tree 12 := .close 6 0xb873b8a9b3a9a398b397a893
private theorem box11107_8_gram2_checked : box11107_8_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box11107_8_gram2_run (by decide +kernel)

private def box11107_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram1_right.bind (run row11107Orientation.signs 20 0xb971b93171b991b791b6b1a4b493b197b183b873b17343a1a34191a7b397a397a197819397834391))).map Grid.toRows)
private def box11107_8_gram3_run0 : Option (Grid 12) := box11107_8_gram3_run0Rows.map Grid.ofRows
private theorem box11107_8_gram3_run0_eq : (box11107_8_gram1_right.bind (run row11107Orientation.signs 20 0xb971b93171b991b791b6b1a4b493b197b183b873b17343a1a34191a7b397a397a197819397834391)) = box11107_8_gram3_run0 := by decide +kernel

private theorem box11107_8_gram3_run : box11107_8_gram1_right.bind (run row11107Orientation.signs 20 0xb971b93171b991b791b6b1a4b493b197b183b873b17343a1a34191a7b397a397a197819397834391) = box11107_8_gram3_run0 :=
  box11107_8_gram3_run0_eq

def box11107_8_gram3 : Tree 12 := .close 20 0xb971b93171b991b791b6b1a4b493b197b183b873b17343a1a34191a7b397a397a197819397834391
private theorem box11107_8_gram3_checked : box11107_8_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box11107_8_gram3_run (by decide +kernel)

def box11107_8_gram1 : Tree 12 := .split 1 0xa397 3 9 (72551732516032) box11107_8_gram2 box11107_8_gram3
private theorem box11107_8_gram1_checked : box11107_8_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11107_8_gram1_run box11107_8_gram1_left_eq box11107_8_gram1_right_eq box11107_8_gram2_checked box11107_8_gram3_checked

private def box11107_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram0_right.bind (run row11107Orientation.signs 1 0xb387))).map Grid.toRows)
private def box11107_8_gram4_run0 : Option (Grid 12) := box11107_8_gram4_run0Rows.map Grid.ofRows
private theorem box11107_8_gram4_run0_eq : (box11107_8_gram0_right.bind (run row11107Orientation.signs 1 0xb387)) = box11107_8_gram4_run0 := by decide +kernel

private theorem box11107_8_gram4_run : box11107_8_gram0_right.bind (run row11107Orientation.signs 1 0xb387) = box11107_8_gram4_run0 :=
  box11107_8_gram4_run0_eq

private def box11107_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram4_run0 0 0 3 9 (162505405643904) false).map Grid.toRows)
private def box11107_8_gram4_left : Option (Grid 12) := box11107_8_gram4_leftRows.map Grid.ofRows
private theorem box11107_8_gram4_left_eq : splitChild? row11107Orientation.signs box11107_8_gram4_run0 0 0 3 9 (162505405643904) false = box11107_8_gram4_left := by decide +kernel

private def box11107_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram4_run0 0 0 3 9 (162505405643904) true).map Grid.toRows)
private def box11107_8_gram4_right : Option (Grid 12) := box11107_8_gram4_rightRows.map Grid.ofRows
private theorem box11107_8_gram4_right_eq : splitChild? row11107Orientation.signs box11107_8_gram4_run0 0 0 3 9 (162505405643904) true = box11107_8_gram4_right := by decide +kernel

private def box11107_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram4_left.bind (run row11107Orientation.signs 6 0x91a7a197b173a7b9b3979783))).map Grid.toRows)
private def box11107_8_gram5_run0 : Option (Grid 12) := box11107_8_gram5_run0Rows.map Grid.ofRows
private theorem box11107_8_gram5_run0_eq : (box11107_8_gram4_left.bind (run row11107Orientation.signs 6 0x91a7a197b173a7b9b3979783)) = box11107_8_gram5_run0 := by decide +kernel

private theorem box11107_8_gram5_run : box11107_8_gram4_left.bind (run row11107Orientation.signs 6 0x91a7a197b173a7b9b3979783) = box11107_8_gram5_run0 :=
  box11107_8_gram5_run0_eq

private def box11107_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram5_run0 0 0 1 9 (171657161468598) false).map Grid.toRows)
private def box11107_8_gram5_left : Option (Grid 12) := box11107_8_gram5_leftRows.map Grid.ofRows
private theorem box11107_8_gram5_left_eq : splitChild? row11107Orientation.signs box11107_8_gram5_run0 0 0 1 9 (171657161468598) false = box11107_8_gram5_left := by decide +kernel

private def box11107_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram5_run0 0 0 1 9 (171657161468598) true).map Grid.toRows)
private def box11107_8_gram5_right : Option (Grid 12) := box11107_8_gram5_rightRows.map Grid.ofRows
private theorem box11107_8_gram5_right_eq : splitChild? row11107Orientation.signs box11107_8_gram5_run0 0 0 1 9 (171657161468598) true = box11107_8_gram5_right := by decide +kernel

private def box11107_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram5_left.bind (run row11107Orientation.signs 5 0x91b7b197b196619497a1))).map Grid.toRows)
private def box11107_8_gram6_run0 : Option (Grid 12) := box11107_8_gram6_run0Rows.map Grid.ofRows
private theorem box11107_8_gram6_run0_eq : (box11107_8_gram5_left.bind (run row11107Orientation.signs 5 0x91b7b197b196619497a1)) = box11107_8_gram6_run0 := by decide +kernel

private theorem box11107_8_gram6_run : box11107_8_gram5_left.bind (run row11107Orientation.signs 5 0x91b7b197b196619497a1) = box11107_8_gram6_run0 :=
  box11107_8_gram6_run0_eq

def box11107_8_gram6 : Tree 12 := .close 5 0x91b7b197b196619497a1
private theorem box11107_8_gram6_checked : box11107_8_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box11107_8_gram6_run (by decide +kernel)

private def box11107_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram5_right.bind (run row11107Orientation.signs 11 0xb197b19691b3b193b17393b1b931b397978393b1b196))).map Grid.toRows)
private def box11107_8_gram7_run0 : Option (Grid 12) := box11107_8_gram7_run0Rows.map Grid.ofRows
private theorem box11107_8_gram7_run0_eq : (box11107_8_gram5_right.bind (run row11107Orientation.signs 11 0xb197b19691b3b193b17393b1b931b397978393b1b196)) = box11107_8_gram7_run0 := by decide +kernel

private theorem box11107_8_gram7_run : box11107_8_gram5_right.bind (run row11107Orientation.signs 11 0xb197b19691b3b193b17393b1b931b397978393b1b196) = box11107_8_gram7_run0 :=
  box11107_8_gram7_run0_eq

def box11107_8_gram7 : Tree 12 := .close 11 0xb197b19691b3b193b17393b1b931b397978393b1b196
private theorem box11107_8_gram7_checked : box11107_8_gram7.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box11107_8_gram7_run (by decide +kernel)

def box11107_8_gram5 : Tree 12 := .split 6 0x91a7a197b173a7b9b3979783 1 9 (171657161468598) box11107_8_gram6 box11107_8_gram7
private theorem box11107_8_gram5_checked : box11107_8_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box11107_8_gram5_run box11107_8_gram5_left_eq box11107_8_gram5_right_eq box11107_8_gram6_checked box11107_8_gram7_checked

private def box11107_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram4_right.bind (run row11107Orientation.signs 1 0xa197))).map Grid.toRows)
private def box11107_8_gram8_run0 : Option (Grid 12) := box11107_8_gram8_run0Rows.map Grid.ofRows
private theorem box11107_8_gram8_run0_eq : (box11107_8_gram4_right.bind (run row11107Orientation.signs 1 0xa197)) = box11107_8_gram8_run0 := by decide +kernel

private theorem box11107_8_gram8_run : box11107_8_gram4_right.bind (run row11107Orientation.signs 1 0xa197) = box11107_8_gram8_run0 :=
  box11107_8_gram8_run0_eq

private def box11107_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram8_run0 0 0 1 9 (166459684460781) false).map Grid.toRows)
private def box11107_8_gram8_left : Option (Grid 12) := box11107_8_gram8_leftRows.map Grid.ofRows
private theorem box11107_8_gram8_left_eq : splitChild? row11107Orientation.signs box11107_8_gram8_run0 0 0 1 9 (166459684460781) false = box11107_8_gram8_left := by decide +kernel

private def box11107_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram8_run0 0 0 1 9 (166459684460781) true).map Grid.toRows)
private def box11107_8_gram8_right : Option (Grid 12) := box11107_8_gram8_rightRows.map Grid.ofRows
private theorem box11107_8_gram8_right_eq : splitChild? row11107Orientation.signs box11107_8_gram8_run0 0 0 1 9 (166459684460781) true = box11107_8_gram8_right := by decide +kernel

private def box11107_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram8_left.bind (run row11107Orientation.signs 3 0x938797a1a971))).map Grid.toRows)
private def box11107_8_gram9_run0 : Option (Grid 12) := box11107_8_gram9_run0Rows.map Grid.ofRows
private theorem box11107_8_gram9_run0_eq : (box11107_8_gram8_left.bind (run row11107Orientation.signs 3 0x938797a1a971)) = box11107_8_gram9_run0 := by decide +kernel

private theorem box11107_8_gram9_run : box11107_8_gram8_left.bind (run row11107Orientation.signs 3 0x938797a1a971) = box11107_8_gram9_run0 :=
  box11107_8_gram9_run0_eq

def box11107_8_gram9 : Tree 12 := .close 3 0x938797a1a971
private theorem box11107_8_gram9_checked : box11107_8_gram9.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box11107_8_gram9_run (by decide +kernel)

private def box11107_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram8_right.bind (run row11107Orientation.signs 5 0xa3b7b387b196b8734391))).map Grid.toRows)
private def box11107_8_gram10_run0 : Option (Grid 12) := box11107_8_gram10_run0Rows.map Grid.ofRows
private theorem box11107_8_gram10_run0_eq : (box11107_8_gram8_right.bind (run row11107Orientation.signs 5 0xa3b7b387b196b8734391)) = box11107_8_gram10_run0 := by decide +kernel

private theorem box11107_8_gram10_run : box11107_8_gram8_right.bind (run row11107Orientation.signs 5 0xa3b7b387b196b8734391) = box11107_8_gram10_run0 :=
  box11107_8_gram10_run0_eq

private def box11107_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram10_run0 0 0 3 9 (184993823925872) false).map Grid.toRows)
private def box11107_8_gram10_left : Option (Grid 12) := box11107_8_gram10_leftRows.map Grid.ofRows
private theorem box11107_8_gram10_left_eq : splitChild? row11107Orientation.signs box11107_8_gram10_run0 0 0 3 9 (184993823925872) false = box11107_8_gram10_left := by decide +kernel

private def box11107_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_8_gram10_run0 0 0 3 9 (184993823925872) true).map Grid.toRows)
private def box11107_8_gram10_right : Option (Grid 12) := box11107_8_gram10_rightRows.map Grid.ofRows
private theorem box11107_8_gram10_right_eq : splitChild? row11107Orientation.signs box11107_8_gram10_run0 0 0 3 9 (184993823925872) true = box11107_8_gram10_right := by decide +kernel

private def box11107_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram10_left.bind (run row11107Orientation.signs 16 0xb187b196819491b381b3b893b193b387b8938493b873b173b397819397834391))).map Grid.toRows)
private def box11107_8_gram11_run0 : Option (Grid 12) := box11107_8_gram11_run0Rows.map Grid.ofRows
private theorem box11107_8_gram11_run0_eq : (box11107_8_gram10_left.bind (run row11107Orientation.signs 16 0xb187b196819491b381b3b893b193b387b8938493b873b173b397819397834391)) = box11107_8_gram11_run0 := by decide +kernel

private theorem box11107_8_gram11_run : box11107_8_gram10_left.bind (run row11107Orientation.signs 16 0xb187b196819491b381b3b893b193b387b8938493b873b173b397819397834391) = box11107_8_gram11_run0 :=
  box11107_8_gram11_run0_eq

def box11107_8_gram11 : Tree 12 := .close 16 0xb187b196819491b381b3b893b193b387b8938493b873b173b397819397834391
private theorem box11107_8_gram11_checked : box11107_8_gram11.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box11107_8_gram11_run (by decide +kernel)

private def box11107_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_8_gram10_right.bind (run row11107Orientation.signs 20 0xb97171b9b197b187b8a7a873a3414310439840818490b1a984914031a7b94398a197819397839031))).map Grid.toRows)
private def box11107_8_gram12_run0 : Option (Grid 12) := box11107_8_gram12_run0Rows.map Grid.ofRows
private theorem box11107_8_gram12_run0_eq : (box11107_8_gram10_right.bind (run row11107Orientation.signs 20 0xb97171b9b197b187b8a7a873a3414310439840818490b1a984914031a7b94398a197819397839031)) = box11107_8_gram12_run0 := by decide +kernel

private theorem box11107_8_gram12_run : box11107_8_gram10_right.bind (run row11107Orientation.signs 20 0xb97171b9b197b187b8a7a873a3414310439840818490b1a984914031a7b94398a197819397839031) = box11107_8_gram12_run0 :=
  box11107_8_gram12_run0_eq

def box11107_8_gram12 : Tree 12 := .close 20 0xb97171b9b197b187b8a7a873a3414310439840818490b1a984914031a7b94398a197819397839031
private theorem box11107_8_gram12_checked : box11107_8_gram12.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box11107_8_gram12_run (by decide +kernel)

def box11107_8_gram10 : Tree 12 := .split 5 0xa3b7b387b196b8734391 3 9 (184993823925872) box11107_8_gram11 box11107_8_gram12
private theorem box11107_8_gram10_checked : box11107_8_gram10.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box11107_8_gram10_run box11107_8_gram10_left_eq box11107_8_gram10_right_eq box11107_8_gram11_checked box11107_8_gram12_checked

def box11107_8_gram8 : Tree 12 := .split 1 0xa197 1 9 (166459684460781) box11107_8_gram9 box11107_8_gram10
private theorem box11107_8_gram8_checked : box11107_8_gram8.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box11107_8_gram8_run box11107_8_gram8_left_eq box11107_8_gram8_right_eq box11107_8_gram9_checked box11107_8_gram10_checked

def box11107_8_gram4 : Tree 12 := .split 1 0xb387 3 9 (162505405643904) box11107_8_gram5 box11107_8_gram8
private theorem box11107_8_gram4_checked : box11107_8_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_8_gram4_run box11107_8_gram4_left_eq box11107_8_gram4_right_eq box11107_8_gram5_checked box11107_8_gram8_checked

def box11107_8_gram0 : Tree 12 := .split 5 0xa3b7b8a791a7a7b9b387 3 9 (117528569079968) box11107_8_gram1 box11107_8_gram4
private theorem box11107_8_gram0_checked : box11107_8_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_8_start = true :=
  Tree.checkToFrom_split_eq box11107_8_gram0_run box11107_8_gram0_left_eq box11107_8_gram0_right_eq box11107_8_gram1_checked box11107_8_gram4_checked

def box11107_8 : CoherenceTree 12 := .box box11107_8_gram0

theorem box11107_8_checked : box11107_8.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11107_8_gram0)
    box11107_8_start_eq box11107_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
