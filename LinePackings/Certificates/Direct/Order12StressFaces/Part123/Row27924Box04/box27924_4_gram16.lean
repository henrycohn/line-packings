module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box04.Bounds

/-! # Gram checks for row 27924 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram0_right.bind (run row27924Orientation.signs 1 0x7398))).map Grid.toRows)
private def box27924_4_gram16_run0 : Option (Grid 12) := box27924_4_gram16_run0Rows.map Grid.ofRows
private theorem box27924_4_gram16_run0_eq : (box27924_4_gram0_right.bind (run row27924Orientation.signs 1 0x7398)) = box27924_4_gram16_run0 := by decide +kernel

private theorem box27924_4_gram16_run : box27924_4_gram0_right.bind (run row27924Orientation.signs 1 0x7398) = box27924_4_gram16_run0 :=
  box27924_4_gram16_run0_eq

private def box27924_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram16_run0 0 0 3 7 (95255237647953) false).map Grid.toRows)
private def box27924_4_gram16_left : Option (Grid 12) := box27924_4_gram16_leftRows.map Grid.ofRows
private theorem box27924_4_gram16_left_eq : splitChild? row27924Orientation.signs box27924_4_gram16_run0 0 0 3 7 (95255237647953) false = box27924_4_gram16_left := by decide +kernel

private def box27924_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram16_run0 0 0 3 7 (95255237647953) true).map Grid.toRows)
private def box27924_4_gram16_right : Option (Grid 12) := box27924_4_gram16_rightRows.map Grid.ofRows
private theorem box27924_4_gram16_right_eq : splitChild? row27924Orientation.signs box27924_4_gram16_run0 0 0 3 7 (95255237647953) true = box27924_4_gram16_right := by decide +kernel

private def box27924_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram16_left.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_4_gram17_run0 : Option (Grid 12) := box27924_4_gram17_run0Rows.map Grid.ofRows
private theorem box27924_4_gram17_run0_eq : (box27924_4_gram16_left.bind (run row27924Orientation.signs 1 0x9783)) = box27924_4_gram17_run0 := by decide +kernel

private theorem box27924_4_gram17_run : box27924_4_gram16_left.bind (run row27924Orientation.signs 1 0x9783) = box27924_4_gram17_run0 :=
  box27924_4_gram17_run0_eq

private def box27924_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram17_run0 0 0 1 7 (-64837470614227) false).map Grid.toRows)
private def box27924_4_gram17_left : Option (Grid 12) := box27924_4_gram17_leftRows.map Grid.ofRows
private theorem box27924_4_gram17_left_eq : splitChild? row27924Orientation.signs box27924_4_gram17_run0 0 0 1 7 (-64837470614227) false = box27924_4_gram17_left := by decide +kernel

private def box27924_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram17_run0 0 0 1 7 (-64837470614227) true).map Grid.toRows)
private def box27924_4_gram17_right : Option (Grid 12) := box27924_4_gram17_rightRows.map Grid.ofRows
private theorem box27924_4_gram17_right_eq : splitChild? row27924Orientation.signs box27924_4_gram17_run0 0 0 1 7 (-64837470614227) true = box27924_4_gram17_right := by decide +kernel

private def box27924_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram17_left.bind (run row27924Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27924_4_gram18_run0 : Option (Grid 12) := box27924_4_gram18_run0Rows.map Grid.ofRows
private theorem box27924_4_gram18_run0_eq : (box27924_4_gram17_left.bind (run row27924Orientation.signs 1 0x8271)) = box27924_4_gram18_run0 := by decide +kernel

private theorem box27924_4_gram18_run : box27924_4_gram17_left.bind (run row27924Orientation.signs 1 0x8271) = box27924_4_gram18_run0 :=
  box27924_4_gram18_run0_eq

private def box27924_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram18_run0 0 0 3 7 (56580088787931) false).map Grid.toRows)
private def box27924_4_gram18_left : Option (Grid 12) := box27924_4_gram18_leftRows.map Grid.ofRows
private theorem box27924_4_gram18_left_eq : splitChild? row27924Orientation.signs box27924_4_gram18_run0 0 0 3 7 (56580088787931) false = box27924_4_gram18_left := by decide +kernel

private def box27924_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram18_run0 0 0 3 7 (56580088787931) true).map Grid.toRows)
private def box27924_4_gram18_right : Option (Grid 12) := box27924_4_gram18_rightRows.map Grid.ofRows
private theorem box27924_4_gram18_right_eq : splitChild? row27924Orientation.signs box27924_4_gram18_run0 0 0 3 7 (56580088787931) true = box27924_4_gram18_right := by decide +kernel

private def box27924_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram18_left.bind (run row27924Orientation.signs 2 0x9783b753))).map Grid.toRows)
private def box27924_4_gram19_run0 : Option (Grid 12) := box27924_4_gram19_run0Rows.map Grid.ofRows
private theorem box27924_4_gram19_run0_eq : (box27924_4_gram18_left.bind (run row27924Orientation.signs 2 0x9783b753)) = box27924_4_gram19_run0 := by decide +kernel

private theorem box27924_4_gram19_run : box27924_4_gram18_left.bind (run row27924Orientation.signs 2 0x9783b753) = box27924_4_gram19_run0 :=
  box27924_4_gram19_run0_eq

private def box27924_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram19_run0 0 0 1 7 (-88303735957386) false).map Grid.toRows)
private def box27924_4_gram19_left : Option (Grid 12) := box27924_4_gram19_leftRows.map Grid.ofRows
private theorem box27924_4_gram19_left_eq : splitChild? row27924Orientation.signs box27924_4_gram19_run0 0 0 1 7 (-88303735957386) false = box27924_4_gram19_left := by decide +kernel

private def box27924_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram19_run0 0 0 1 7 (-88303735957386) true).map Grid.toRows)
private def box27924_4_gram19_right : Option (Grid 12) := box27924_4_gram19_rightRows.map Grid.ofRows
private theorem box27924_4_gram19_right_eq : splitChild? row27924Orientation.signs box27924_4_gram19_run0 0 0 1 7 (-88303735957386) true = box27924_4_gram19_right := by decide +kernel

private def box27924_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram19_left.bind (run row27924Orientation.signs 4 0x5341437554715371))).map Grid.toRows)
private def box27924_4_gram20_run0 : Option (Grid 12) := box27924_4_gram20_run0Rows.map Grid.ofRows
private theorem box27924_4_gram20_run0_eq : (box27924_4_gram19_left.bind (run row27924Orientation.signs 4 0x5341437554715371)) = box27924_4_gram20_run0 := by decide +kernel

private theorem box27924_4_gram20_run : box27924_4_gram19_left.bind (run row27924Orientation.signs 4 0x5341437554715371) = box27924_4_gram20_run0 :=
  box27924_4_gram20_run0_eq

private def box27924_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram20_run0 0 0 3 7 (37242514357920) false).map Grid.toRows)
private def box27924_4_gram20_left : Option (Grid 12) := box27924_4_gram20_leftRows.map Grid.ofRows
private theorem box27924_4_gram20_left_eq : splitChild? row27924Orientation.signs box27924_4_gram20_run0 0 0 3 7 (37242514357920) false = box27924_4_gram20_left := by decide +kernel

private def box27924_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram20_run0 0 0 3 7 (37242514357920) true).map Grid.toRows)
private def box27924_4_gram20_right : Option (Grid 12) := box27924_4_gram20_rightRows.map Grid.ofRows
private theorem box27924_4_gram20_right_eq : splitChild? row27924Orientation.signs box27924_4_gram20_run0 0 0 3 7 (37242514357920) true = box27924_4_gram20_right := by decide +kernel

private def box27924_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram20_left.bind (run row27924Orientation.signs 7 0x91739230327091b39783b1737031))).map Grid.toRows)
private def box27924_4_gram21_run0 : Option (Grid 12) := box27924_4_gram21_run0Rows.map Grid.ofRows
private theorem box27924_4_gram21_run0_eq : (box27924_4_gram20_left.bind (run row27924Orientation.signs 7 0x91739230327091b39783b1737031)) = box27924_4_gram21_run0 := by decide +kernel

private theorem box27924_4_gram21_run : box27924_4_gram20_left.bind (run row27924Orientation.signs 7 0x91739230327091b39783b1737031) = box27924_4_gram21_run0 :=
  box27924_4_gram21_run0_eq

private def box27924_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram21_run0 0 0 1 7 (-100036868628965) false).map Grid.toRows)
private def box27924_4_gram21_left : Option (Grid 12) := box27924_4_gram21_leftRows.map Grid.ofRows
private theorem box27924_4_gram21_left_eq : splitChild? row27924Orientation.signs box27924_4_gram21_run0 0 0 1 7 (-100036868628965) false = box27924_4_gram21_left := by decide +kernel

private def box27924_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram21_run0 0 0 1 7 (-100036868628965) true).map Grid.toRows)
private def box27924_4_gram21_right : Option (Grid 12) := box27924_4_gram21_rightRows.map Grid.ofRows
private theorem box27924_4_gram21_right_eq : splitChild? row27924Orientation.signs box27924_4_gram21_run0 0 0 1 7 (-100036868628965) true = box27924_4_gram21_right := by decide +kernel

private def box27924_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram21_left.bind (run row27924Orientation.signs 26 0x21a9a2b6ba84b873b273927391732173b753ba43a281b45153413270b397b175a384b1732173b753978154715371437182717031))).map Grid.toRows)
private def box27924_4_gram22_run0 : Option (Grid 12) := box27924_4_gram22_run0Rows.map Grid.ofRows
private theorem box27924_4_gram22_run0_eq : (box27924_4_gram21_left.bind (run row27924Orientation.signs 26 0x21a9a2b6ba84b873b273927391732173b753ba43a281b45153413270b397b175a384b1732173b753978154715371437182717031)) = box27924_4_gram22_run0 := by decide +kernel

private theorem box27924_4_gram22_run : box27924_4_gram21_left.bind (run row27924Orientation.signs 26 0x21a9a2b6ba84b873b273927391732173b753ba43a281b45153413270b397b175a384b1732173b753978154715371437182717031) = box27924_4_gram22_run0 :=
  box27924_4_gram22_run0_eq

def box27924_4_gram22 : Tree 12 := .close 26 0x21a9a2b6ba84b873b273927391732173b753ba43a281b45153413270b397b175a384b1732173b753978154715371437182717031
private theorem box27924_4_gram22_checked : box27924_4_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box27924_4_gram22_run (by decide +kernel)

private def box27924_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram21_right.bind (run row27924Orientation.signs 21 0x21a9a2b6ba84b873b27391732173b753a291b451219092703270b3979273b173b7539781547153717031))).map Grid.toRows)
private def box27924_4_gram23_run0 : Option (Grid 12) := box27924_4_gram23_run0Rows.map Grid.ofRows
private theorem box27924_4_gram23_run0_eq : (box27924_4_gram21_right.bind (run row27924Orientation.signs 21 0x21a9a2b6ba84b873b27391732173b753a291b451219092703270b3979273b173b7539781547153717031)) = box27924_4_gram23_run0 := by decide +kernel

private theorem box27924_4_gram23_run : box27924_4_gram21_right.bind (run row27924Orientation.signs 21 0x21a9a2b6ba84b873b27391732173b753a291b451219092703270b3979273b173b7539781547153717031) = box27924_4_gram23_run0 :=
  box27924_4_gram23_run0_eq

def box27924_4_gram23 : Tree 12 := .close 21 0x21a9a2b6ba84b873b27391732173b753a291b451219092703270b3979273b173b7539781547153717031
private theorem box27924_4_gram23_checked : box27924_4_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box27924_4_gram23_run (by decide +kernel)

def box27924_4_gram21 : Tree 12 := .split 7 0x91739230327091b39783b1737031 1 7 (-100036868628965) box27924_4_gram22 box27924_4_gram23
private theorem box27924_4_gram21_checked : box27924_4_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box27924_4_gram21_run box27924_4_gram21_left_eq box27924_4_gram21_right_eq box27924_4_gram22_checked box27924_4_gram23_checked

private def box27924_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram20_right.bind (run row27924Orientation.signs 32 0x92a1a29121a0a190921021a9a2b6a174b273b753a072a791a091a281ba71b397a2b6a174b273b173b753a791ba71b3972197a1749273b173b753a791928192b7b397b2738273917321739073b75353413270b397b175a184a084978381738073b75343717031))).map Grid.toRows)
private def box27924_4_gram24_run0 : Option (Grid 12) := box27924_4_gram24_run0Rows.map Grid.ofRows
private theorem box27924_4_gram24_run0_eq : (box27924_4_gram20_right.bind (run row27924Orientation.signs 32 0x92a1a29121a0a190921021a9a2b6a174b273b753a072a791a091a281ba71b397a2b6a174b273b173b753a791ba71b3972197a1749273b173b753a791928192b7b397b2738273917321739073b75353413270b397b175a184a084978381738073b75343717031)) = box27924_4_gram24_run0 := by decide +kernel

private def box27924_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram24_run0.bind (run row27924Orientation.signs 19 0x92a1a29121a0a190921021a9a2b6a174b273b753a072a791a091a281ba71b397a2b6a174b273))).map Grid.toRows)
private def box27924_4_gram24_run32 : Option (Grid 12) := box27924_4_gram24_run32Rows.map Grid.ofRows
private theorem box27924_4_gram24_run32_eq : (box27924_4_gram24_run0.bind (run row27924Orientation.signs 19 0x92a1a29121a0a190921021a9a2b6a174b273b753a072a791a091a281ba71b397a2b6a174b273)) = box27924_4_gram24_run32 := by decide +kernel

private theorem box27924_4_gram24_run : box27924_4_gram20_right.bind (run row27924Orientation.signs 51 0x92a1a29121a0a190921021a9a2b6a174b273b753a072a791a091a281ba71b397a2b6a174b273b173b753a791ba71b3972197a1749273b173b753a791928192b7b397b2738273917321739073b75353413270b397b175a184a084978381738073b75343717031) = box27924_4_gram24_run32 :=
  run_from_eq row27924Orientation.signs 32 19 0x92a1a29121a0a190921021a9a2b6a174b273b753a072a791a091a281ba71b397a2b6a174b273b173b753a791ba71b3972197a1749273b173b753a791928192b7b397b2738273917321739073b75353413270b397b175a184a084978381738073b75343717031 box27924_4_gram24_run0_eq (box27924_4_gram24_run32_eq)

def box27924_4_gram24 : Tree 12 := .close 51 0x92a1a29121a0a190921021a9a2b6a174b273b753a072a791a091a281ba71b397a2b6a174b273b173b753a791ba71b3972197a1749273b173b753a791928192b7b397b2738273917321739073b75353413270b397b175a184a084978381738073b75343717031
private theorem box27924_4_gram24_checked : box27924_4_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box27924_4_gram24_run (by decide +kernel)

def box27924_4_gram20 : Tree 12 := .split 4 0x5341437554715371 3 7 (37242514357920) box27924_4_gram21 box27924_4_gram24
private theorem box27924_4_gram20_checked : box27924_4_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_4_gram20_run box27924_4_gram20_left_eq box27924_4_gram20_right_eq box27924_4_gram21_checked box27924_4_gram24_checked

private def box27924_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram19_right.bind (run row27924Orientation.signs 11 0x978191739781917353414371437591b3b17354717031))).map Grid.toRows)
private def box27924_4_gram25_run0 : Option (Grid 12) := box27924_4_gram25_run0Rows.map Grid.ofRows
private theorem box27924_4_gram25_run0_eq : (box27924_4_gram19_right.bind (run row27924Orientation.signs 11 0x978191739781917353414371437591b3b17354717031)) = box27924_4_gram25_run0 := by decide +kernel

private theorem box27924_4_gram25_run : box27924_4_gram19_right.bind (run row27924Orientation.signs 11 0x978191739781917353414371437591b3b17354717031) = box27924_4_gram25_run0 :=
  box27924_4_gram25_run0_eq

private def box27924_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram25_run0 0 0 3 7 (37242514357920) false).map Grid.toRows)
private def box27924_4_gram25_left : Option (Grid 12) := box27924_4_gram25_leftRows.map Grid.ofRows
private theorem box27924_4_gram25_left_eq : splitChild? row27924Orientation.signs box27924_4_gram25_run0 0 0 3 7 (37242514357920) false = box27924_4_gram25_left := by decide +kernel

private def box27924_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram25_run0 0 0 3 7 (37242514357920) true).map Grid.toRows)
private def box27924_4_gram25_right : Option (Grid 12) := box27924_4_gram25_rightRows.map Grid.ofRows
private theorem box27924_4_gram25_right_eq : splitChild? row27924Orientation.signs box27924_4_gram25_run0 0 0 3 7 (37242514357920) true = box27924_4_gram25_right := by decide +kernel

private def box27924_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram25_left.bind (run row27924Orientation.signs 32 0xa741a72121a0a190a250a720a52021a9a2b6ba84a574a793b873b2739273b753a072a352a791a291a0919781b4512190b897b397a2b6b475ba84a574a793b873b27392735273b1739173b753a391a7819781b451504140313270b3979287b475a18497839083b1739173817380735073b75343717031))).map Grid.toRows)
private def box27924_4_gram26_run0 : Option (Grid 12) := box27924_4_gram26_run0Rows.map Grid.ofRows
private theorem box27924_4_gram26_run0_eq : (box27924_4_gram25_left.bind (run row27924Orientation.signs 32 0xa741a72121a0a190a250a720a52021a9a2b6ba84a574a793b873b2739273b753a072a352a791a291a0919781b4512190b897b397a2b6b475ba84a574a793b873b27392735273b1739173b753a391a7819781b451504140313270b3979287b475a18497839083b1739173817380735073b75343717031)) = box27924_4_gram26_run0 := by decide +kernel

private def box27924_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram26_run0.bind (run row27924Orientation.signs 27 0xa741a72121a0a190a250a720a52021a9a2b6ba84a574a793b873b2739273b753a072a352a791a291a0919781b4512190b897b397a2b6))).map Grid.toRows)
private def box27924_4_gram26_run32 : Option (Grid 12) := box27924_4_gram26_run32Rows.map Grid.ofRows
private theorem box27924_4_gram26_run32_eq : (box27924_4_gram26_run0.bind (run row27924Orientation.signs 27 0xa741a72121a0a190a250a720a52021a9a2b6ba84a574a793b873b2739273b753a072a352a791a291a0919781b4512190b897b397a2b6)) = box27924_4_gram26_run32 := by decide +kernel

private theorem box27924_4_gram26_run : box27924_4_gram25_left.bind (run row27924Orientation.signs 59 0xa741a72121a0a190a250a720a52021a9a2b6ba84a574a793b873b2739273b753a072a352a791a291a0919781b4512190b897b397a2b6b475ba84a574a793b873b27392735273b1739173b753a391a7819781b451504140313270b3979287b475a18497839083b1739173817380735073b75343717031) = box27924_4_gram26_run32 :=
  run_from_eq row27924Orientation.signs 32 27 0xa741a72121a0a190a250a720a52021a9a2b6ba84a574a793b873b2739273b753a072a352a791a291a0919781b4512190b897b397a2b6b475ba84a574a793b873b27392735273b1739173b753a391a7819781b451504140313270b3979287b475a18497839083b1739173817380735073b75343717031 box27924_4_gram26_run0_eq (box27924_4_gram26_run32_eq)

def box27924_4_gram26 : Tree 12 := .close 59 0xa741a72121a0a190a250a720a52021a9a2b6ba84a574a793b873b2739273b753a072a352a791a291a0919781b4512190b897b397a2b6b475ba84a574a793b873b27392735273b1739173b753a391a7819781b451504140313270b3979287b475a18497839083b1739173817380735073b75343717031
private theorem box27924_4_gram26_checked : box27924_4_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box27924_4_gram26_run (by decide +kernel)

private def box27924_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram25_right.bind (run row27924Orientation.signs 32 0x92a1a29121309210321021a9a2b6ba84a174b873b273ba53b753a791a281b451b397b197b475a574a1749273827391732173b753a79153413270b897b397978392838273b753437170313270))).map Grid.toRows)
private def box27924_4_gram27_run0 : Option (Grid 12) := box27924_4_gram27_run0Rows.map Grid.ofRows
private theorem box27924_4_gram27_run0_eq : (box27924_4_gram25_right.bind (run row27924Orientation.signs 32 0x92a1a29121309210321021a9a2b6ba84a174b873b273ba53b753a791a281b451b397b197b475a574a1749273827391732173b753a79153413270b897b397978392838273b753437170313270)) = box27924_4_gram27_run0 := by decide +kernel

private def box27924_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram27_run0.bind (run row27924Orientation.signs 6 0x92a1a29121309210321021a9))).map Grid.toRows)
private def box27924_4_gram27_run32 : Option (Grid 12) := box27924_4_gram27_run32Rows.map Grid.ofRows
private theorem box27924_4_gram27_run32_eq : (box27924_4_gram27_run0.bind (run row27924Orientation.signs 6 0x92a1a29121309210321021a9)) = box27924_4_gram27_run32 := by decide +kernel

private theorem box27924_4_gram27_run : box27924_4_gram25_right.bind (run row27924Orientation.signs 38 0x92a1a29121309210321021a9a2b6ba84a174b873b273ba53b753a791a281b451b397b197b475a574a1749273827391732173b753a79153413270b897b397978392838273b753437170313270) = box27924_4_gram27_run32 :=
  run_from_eq row27924Orientation.signs 32 6 0x92a1a29121309210321021a9a2b6ba84a174b873b273ba53b753a791a281b451b397b197b475a574a1749273827391732173b753a79153413270b897b397978392838273b753437170313270 box27924_4_gram27_run0_eq (box27924_4_gram27_run32_eq)

def box27924_4_gram27 : Tree 12 := .close 38 0x92a1a29121309210321021a9a2b6ba84a174b873b273ba53b753a791a281b451b397b197b475a574a1749273827391732173b753a79153413270b897b397978392838273b753437170313270
private theorem box27924_4_gram27_checked : box27924_4_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27924_4_gram27_run (by decide +kernel)

def box27924_4_gram25 : Tree 12 := .split 11 0x978191739781917353414371437591b3b17354717031 3 7 (37242514357920) box27924_4_gram26 box27924_4_gram27
private theorem box27924_4_gram25_checked : box27924_4_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_4_gram25_run box27924_4_gram25_left_eq box27924_4_gram25_right_eq box27924_4_gram26_checked box27924_4_gram27_checked

def box27924_4_gram19 : Tree 12 := .split 2 0x9783b753 1 7 (-88303735957386) box27924_4_gram20 box27924_4_gram25
private theorem box27924_4_gram19_checked : box27924_4_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_4_gram19_run box27924_4_gram19_left_eq box27924_4_gram19_right_eq box27924_4_gram20_checked box27924_4_gram25_checked

private def box27924_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram18_right.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_4_gram28_run0 : Option (Grid 12) := box27924_4_gram28_run0Rows.map Grid.ofRows
private theorem box27924_4_gram28_run0_eq : (box27924_4_gram18_right.bind (run row27924Orientation.signs 1 0x9783)) = box27924_4_gram28_run0 := by decide +kernel

private theorem box27924_4_gram28_run : box27924_4_gram18_right.bind (run row27924Orientation.signs 1 0x9783) = box27924_4_gram28_run0 :=
  box27924_4_gram28_run0_eq

private def box27924_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram28_run0 0 0 1 7 (-88303735957386) false).map Grid.toRows)
private def box27924_4_gram28_left : Option (Grid 12) := box27924_4_gram28_leftRows.map Grid.ofRows
private theorem box27924_4_gram28_left_eq : splitChild? row27924Orientation.signs box27924_4_gram28_run0 0 0 1 7 (-88303735957386) false = box27924_4_gram28_left := by decide +kernel

private def box27924_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram28_run0 0 0 1 7 (-88303735957386) true).map Grid.toRows)
private def box27924_4_gram28_right : Option (Grid 12) := box27924_4_gram28_rightRows.map Grid.ofRows
private theorem box27924_4_gram28_right_eq : splitChild? row27924Orientation.signs box27924_4_gram28_run0 0 0 1 7 (-88303735957386) true = box27924_4_gram28_right := by decide +kernel

private def box27924_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram28_left.bind (run row27924Orientation.signs 11 0x32109283827321303210854121309175547182713271))).map Grid.toRows)
private def box27924_4_gram29_run0 : Option (Grid 12) := box27924_4_gram29_run0Rows.map Grid.ofRows
private theorem box27924_4_gram29_run0_eq : (box27924_4_gram28_left.bind (run row27924Orientation.signs 11 0x32109283827321303210854121309175547182713271)) = box27924_4_gram29_run0 := by decide +kernel

private theorem box27924_4_gram29_run : box27924_4_gram28_left.bind (run row27924Orientation.signs 11 0x32109283827321303210854121309175547182713271) = box27924_4_gram29_run0 :=
  box27924_4_gram29_run0_eq

private def box27924_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram29_run0 0 0 3 7 (75917663217942) false).map Grid.toRows)
private def box27924_4_gram29_left : Option (Grid 12) := box27924_4_gram29_leftRows.map Grid.ofRows
private theorem box27924_4_gram29_left_eq : splitChild? row27924Orientation.signs box27924_4_gram29_run0 0 0 3 7 (75917663217942) false = box27924_4_gram29_left := by decide +kernel

private def box27924_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram29_run0 0 0 3 7 (75917663217942) true).map Grid.toRows)
private def box27924_4_gram29_right : Option (Grid 12) := box27924_4_gram29_rightRows.map Grid.ofRows
private theorem box27924_4_gram29_right_eq : splitChild? row27924Orientation.signs box27924_4_gram29_run0 0 0 3 7 (75917663217942) true = box27924_4_gram29_right := by decide +kernel

private def box27924_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram29_left.bind (run row27924Orientation.signs 18 0xba90a174a791a091927391734375a184a084978382738173b07390738073b75353717031))).map Grid.toRows)
private def box27924_4_gram30_run0 : Option (Grid 12) := box27924_4_gram30_run0Rows.map Grid.ofRows
private theorem box27924_4_gram30_run0_eq : (box27924_4_gram29_left.bind (run row27924Orientation.signs 18 0xba90a174a791a091927391734375a184a084978382738173b07390738073b75353717031)) = box27924_4_gram30_run0 := by decide +kernel

private theorem box27924_4_gram30_run : box27924_4_gram29_left.bind (run row27924Orientation.signs 18 0xba90a174a791a091927391734375a184a084978382738173b07390738073b75353717031) = box27924_4_gram30_run0 :=
  box27924_4_gram30_run0_eq

private def box27924_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram30_run0 0 0 1 7 (-100036868628965) false).map Grid.toRows)
private def box27924_4_gram30_left : Option (Grid 12) := box27924_4_gram30_leftRows.map Grid.ofRows
private theorem box27924_4_gram30_left_eq : splitChild? row27924Orientation.signs box27924_4_gram30_run0 0 0 1 7 (-100036868628965) false = box27924_4_gram30_left := by decide +kernel

private def box27924_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram30_run0 0 0 1 7 (-100036868628965) true).map Grid.toRows)
private def box27924_4_gram30_right : Option (Grid 12) := box27924_4_gram30_rightRows.map Grid.ofRows
private theorem box27924_4_gram30_right_eq : splitChild? row27924Orientation.signs box27924_4_gram30_run0 0 0 1 7 (-100036868628965) true = box27924_4_gram30_right := by decide +kernel

private def box27924_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram30_left.bind (run row27924Orientation.signs 29 0xb2a6b273ba53b753ba62a391a281534121303210b2a6a584a184a574a1748573b2738273917381732173b753a281857184715471537143713271))).map Grid.toRows)
private def box27924_4_gram31_run0 : Option (Grid 12) := box27924_4_gram31_run0Rows.map Grid.ofRows
private theorem box27924_4_gram31_run0_eq : (box27924_4_gram30_left.bind (run row27924Orientation.signs 29 0xb2a6b273ba53b753ba62a391a281534121303210b2a6a584a184a574a1748573b2738273917381732173b753a281857184715471537143713271)) = box27924_4_gram31_run0 := by decide +kernel

private theorem box27924_4_gram31_run : box27924_4_gram30_left.bind (run row27924Orientation.signs 29 0xb2a6b273ba53b753ba62a391a281534121303210b2a6a584a184a574a1748573b2738273917381732173b753a281857184715471537143713271) = box27924_4_gram31_run0 :=
  box27924_4_gram31_run0_eq

def box27924_4_gram31 : Tree 12 := .close 29 0xb2a6b273ba53b753ba62a391a281534121303210b2a6a584a184a574a1748573b2738273917381732173b753a281857184715471537143713271
private theorem box27924_4_gram31_checked : box27924_4_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box27924_4_gram31_run (by decide +kernel)

private def box27924_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram30_right.bind (run row27924Orientation.signs 24 0xa2b6b273ba53b753a391a2815341219092703270b397a184a574917381739073b753a791847154715371437192717031))).map Grid.toRows)
private def box27924_4_gram32_run0 : Option (Grid 12) := box27924_4_gram32_run0Rows.map Grid.ofRows
private theorem box27924_4_gram32_run0_eq : (box27924_4_gram30_right.bind (run row27924Orientation.signs 24 0xa2b6b273ba53b753a391a2815341219092703270b397a184a574917381739073b753a791847154715371437192717031)) = box27924_4_gram32_run0 := by decide +kernel

private theorem box27924_4_gram32_run : box27924_4_gram30_right.bind (run row27924Orientation.signs 24 0xa2b6b273ba53b753a391a2815341219092703270b397a184a574917381739073b753a791847154715371437192717031) = box27924_4_gram32_run0 :=
  box27924_4_gram32_run0_eq

def box27924_4_gram32 : Tree 12 := .close 24 0xa2b6b273ba53b753a391a2815341219092703270b397a184a574917381739073b753a791847154715371437192717031
private theorem box27924_4_gram32_checked : box27924_4_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box27924_4_gram32_run (by decide +kernel)

def box27924_4_gram30 : Tree 12 := .split 18 0xba90a174a791a091927391734375a184a084978382738173b07390738073b75353717031 1 7 (-100036868628965) box27924_4_gram31 box27924_4_gram32
private theorem box27924_4_gram30_checked : box27924_4_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box27924_4_gram30_run box27924_4_gram30_left_eq box27924_4_gram30_right_eq box27924_4_gram31_checked box27924_4_gram32_checked

private def box27924_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram29_right.bind (run row27924Orientation.signs 32 0xba62a281b231ba212130329792b6b2a6b175a18481938273b25391b2ba62b732b132321096ba92b6b2a6ba62a2815321ba9021303210b2a692738273b073b753b2535321ba90213032109173b073a281a08121303210b7939783827321738073b75332717031))).map Grid.toRows)
private def box27924_4_gram33_run0 : Option (Grid 12) := box27924_4_gram33_run0Rows.map Grid.ofRows
private theorem box27924_4_gram33_run0_eq : (box27924_4_gram29_right.bind (run row27924Orientation.signs 32 0xba62a281b231ba212130329792b6b2a6b175a18481938273b25391b2ba62b732b132321096ba92b6b2a6ba62a2815321ba9021303210b2a692738273b073b753b2535321ba90213032109173b073a281a08121303210b7939783827321738073b75332717031)) = box27924_4_gram33_run0 := by decide +kernel

private def box27924_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram33_run0.bind (run row27924Orientation.signs 19 0xba62a281b231ba212130329792b6b2a6b175a18481938273b25391b2ba62b732b132321096ba))).map Grid.toRows)
private def box27924_4_gram33_run32 : Option (Grid 12) := box27924_4_gram33_run32Rows.map Grid.ofRows
private theorem box27924_4_gram33_run32_eq : (box27924_4_gram33_run0.bind (run row27924Orientation.signs 19 0xba62a281b231ba212130329792b6b2a6b175a18481938273b25391b2ba62b732b132321096ba)) = box27924_4_gram33_run32 := by decide +kernel

private theorem box27924_4_gram33_run : box27924_4_gram29_right.bind (run row27924Orientation.signs 51 0xba62a281b231ba212130329792b6b2a6b175a18481938273b25391b2ba62b732b132321096ba92b6b2a6ba62a2815321ba9021303210b2a692738273b073b753b2535321ba90213032109173b073a281a08121303210b7939783827321738073b75332717031) = box27924_4_gram33_run32 :=
  run_from_eq row27924Orientation.signs 32 19 0xba62a281b231ba212130329792b6b2a6b175a18481938273b25391b2ba62b732b132321096ba92b6b2a6ba62a2815321ba9021303210b2a692738273b073b753b2535321ba90213032109173b073a281a08121303210b7939783827321738073b75332717031 box27924_4_gram33_run0_eq (box27924_4_gram33_run32_eq)

def box27924_4_gram33 : Tree 12 := .close 51 0xba62a281b231ba212130329792b6b2a6b175a18481938273b25391b2ba62b732b132321096ba92b6b2a6ba62a2815321ba9021303210b2a692738273b073b753b2535321ba90213032109173b073a281a08121303210b7939783827321738073b75332717031
private theorem box27924_4_gram33_checked : box27924_4_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box27924_4_gram33_run (by decide +kernel)

def box27924_4_gram29 : Tree 12 := .split 11 0x32109283827321303210854121309175547182713271 3 7 (75917663217942) box27924_4_gram30 box27924_4_gram33
private theorem box27924_4_gram29_checked : box27924_4_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box27924_4_gram29_run box27924_4_gram29_left_eq box27924_4_gram29_right_eq box27924_4_gram30_checked box27924_4_gram33_checked

private def box27924_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram28_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_4_gram34_run0 : Option (Grid 12) := box27924_4_gram34_run0Rows.map Grid.ofRows
private theorem box27924_4_gram34_run0_eq : (box27924_4_gram28_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_4_gram34_run0 := by decide +kernel

private theorem box27924_4_gram34_run : box27924_4_gram28_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_4_gram34_run0 :=
  box27924_4_gram34_run0_eq

private def box27924_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram34_run0 0 0 3 7 (75917663217942) false).map Grid.toRows)
private def box27924_4_gram34_left : Option (Grid 12) := box27924_4_gram34_leftRows.map Grid.ofRows
private theorem box27924_4_gram34_left_eq : splitChild? row27924Orientation.signs box27924_4_gram34_run0 0 0 3 7 (75917663217942) false = box27924_4_gram34_left := by decide +kernel

private def box27924_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram34_run0 0 0 3 7 (75917663217942) true).map Grid.toRows)
private def box27924_4_gram34_right : Option (Grid 12) := box27924_4_gram34_rightRows.map Grid.ofRows
private theorem box27924_4_gram34_right_eq : splitChild? row27924Orientation.signs box27924_4_gram34_run0 0 0 3 7 (75917663217942) true = box27924_4_gram34_right := by decide +kernel

private def box27924_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram34_left.bind (run row27924Orientation.signs 32 0xa19391a2a352a29121909210321021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174b273ba53b753a791a3915341a574a17492738273917321739073a7914371327092874375a18497838273917381737031))).map Grid.toRows)
private def box27924_4_gram35_run0 : Option (Grid 12) := box27924_4_gram35_run0Rows.map Grid.ofRows
private theorem box27924_4_gram35_run0_eq : (box27924_4_gram34_left.bind (run row27924Orientation.signs 32 0xa19391a2a352a29121909210321021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174b273ba53b753a791a3915341a574a17492738273917321739073a7914371327092874375a18497838273917381737031)) = box27924_4_gram35_run0 := by decide +kernel

private def box27924_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram35_run0.bind (run row27924Orientation.signs 12 0xa19391a2a352a29121909210321021a9a2b692b6b2a6a174))).map Grid.toRows)
private def box27924_4_gram35_run32 : Option (Grid 12) := box27924_4_gram35_run32Rows.map Grid.ofRows
private theorem box27924_4_gram35_run32_eq : (box27924_4_gram35_run0.bind (run row27924Orientation.signs 12 0xa19391a2a352a29121909210321021a9a2b692b6b2a6a174)) = box27924_4_gram35_run32 := by decide +kernel

private theorem box27924_4_gram35_run : box27924_4_gram34_left.bind (run row27924Orientation.signs 44 0xa19391a2a352a29121909210321021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174b273ba53b753a791a3915341a574a17492738273917321739073a7914371327092874375a18497838273917381737031) = box27924_4_gram35_run32 :=
  run_from_eq row27924Orientation.signs 32 12 0xa19391a2a352a29121909210321021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174b273ba53b753a791a3915341a574a17492738273917321739073a7914371327092874375a18497838273917381737031 box27924_4_gram35_run0_eq (box27924_4_gram35_run32_eq)

def box27924_4_gram35 : Tree 12 := .close 44 0xa19391a2a352a29121909210321021a9a2b692b6b2a6a174ba53a352a791a391a281a2b6a574a174b273ba53b753a791a3915341a574a17492738273917321739073a7914371327092874375a18497838273917381737031
private theorem box27924_4_gram35_checked : box27924_4_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box27924_4_gram35_run (by decide +kernel)

private def box27924_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram34_right.bind (run row27924Orientation.signs 17 0x82733210218082733210a574a791a39121809173a184978392838273817380737031))).map Grid.toRows)
private def box27924_4_gram36_run0 : Option (Grid 12) := box27924_4_gram36_run0Rows.map Grid.ofRows
private theorem box27924_4_gram36_run0_eq : (box27924_4_gram34_right.bind (run row27924Orientation.signs 17 0x82733210218082733210a574a791a39121809173a184978392838273817380737031)) = box27924_4_gram36_run0 := by decide +kernel

private theorem box27924_4_gram36_run : box27924_4_gram34_right.bind (run row27924Orientation.signs 17 0x82733210218082733210a574a791a39121809173a184978392838273817380737031) = box27924_4_gram36_run0 :=
  box27924_4_gram36_run0_eq

private def box27924_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram36_run0 0 0 1 7 (-76570603285807) false).map Grid.toRows)
private def box27924_4_gram36_left : Option (Grid 12) := box27924_4_gram36_leftRows.map Grid.ofRows
private theorem box27924_4_gram36_left_eq : splitChild? row27924Orientation.signs box27924_4_gram36_run0 0 0 1 7 (-76570603285807) false = box27924_4_gram36_left := by decide +kernel

private def box27924_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram36_run0 0 0 1 7 (-76570603285807) true).map Grid.toRows)
private def box27924_4_gram36_right : Option (Grid 12) := box27924_4_gram36_rightRows.map Grid.ofRows
private theorem box27924_4_gram36_right_eq : splitChild? row27924Orientation.signs box27924_4_gram36_run0 0 0 1 7 (-76570603285807) true = box27924_4_gram36_right := by decide +kernel

private def box27924_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram36_left.bind (run row27924Orientation.signs 17 0x321021a832b7a2b6b2a6ba53a391a281a574a174b27382739173b753547153713271))).map Grid.toRows)
private def box27924_4_gram37_run0 : Option (Grid 12) := box27924_4_gram37_run0Rows.map Grid.ofRows
private theorem box27924_4_gram37_run0_eq : (box27924_4_gram36_left.bind (run row27924Orientation.signs 17 0x321021a832b7a2b6b2a6ba53a391a281a574a174b27382739173b753547153713271)) = box27924_4_gram37_run0 := by decide +kernel

private theorem box27924_4_gram37_run : box27924_4_gram36_left.bind (run row27924Orientation.signs 17 0x321021a832b7a2b6b2a6ba53a391a281a574a174b27382739173b753547153713271) = box27924_4_gram37_run0 :=
  box27924_4_gram37_run0_eq

def box27924_4_gram37 : Tree 12 := .close 17 0x321021a832b7a2b6b2a6ba53a391a281a574a174b27382739173b753547153713271
private theorem box27924_4_gram37_checked : box27924_4_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box27924_4_gram37_run (by decide +kernel)

private def box27924_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram36_right.bind (run row27924Orientation.signs 29 0x32b7b2a6ba53ba62a352a2818271219092703270a2b692b6b2a6a395a574a1749573917381739073ba53b753b253a791a2815471537170312180))).map Grid.toRows)
private def box27924_4_gram38_run0 : Option (Grid 12) := box27924_4_gram38_run0Rows.map Grid.ofRows
private theorem box27924_4_gram38_run0_eq : (box27924_4_gram36_right.bind (run row27924Orientation.signs 29 0x32b7b2a6ba53ba62a352a2818271219092703270a2b692b6b2a6a395a574a1749573917381739073ba53b753b253a791a2815471537170312180)) = box27924_4_gram38_run0 := by decide +kernel

private theorem box27924_4_gram38_run : box27924_4_gram36_right.bind (run row27924Orientation.signs 29 0x32b7b2a6ba53ba62a352a2818271219092703270a2b692b6b2a6a395a574a1749573917381739073ba53b753b253a791a2815471537170312180) = box27924_4_gram38_run0 :=
  box27924_4_gram38_run0_eq

def box27924_4_gram38 : Tree 12 := .close 29 0x32b7b2a6ba53ba62a352a2818271219092703270a2b692b6b2a6a395a574a1749573917381739073ba53b753b253a791a2815471537170312180
private theorem box27924_4_gram38_checked : box27924_4_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box27924_4_gram38_run (by decide +kernel)

def box27924_4_gram36 : Tree 12 := .split 17 0x82733210218082733210a574a791a39121809173a184978392838273817380737031 1 7 (-76570603285807) box27924_4_gram37 box27924_4_gram38
private theorem box27924_4_gram36_checked : box27924_4_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box27924_4_gram36_run box27924_4_gram36_left_eq box27924_4_gram36_right_eq box27924_4_gram37_checked box27924_4_gram38_checked

def box27924_4_gram34 : Tree 12 := .split 1 0x5471 3 7 (75917663217942) box27924_4_gram35 box27924_4_gram36
private theorem box27924_4_gram34_checked : box27924_4_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box27924_4_gram34_run box27924_4_gram34_left_eq box27924_4_gram34_right_eq box27924_4_gram35_checked box27924_4_gram36_checked

def box27924_4_gram28 : Tree 12 := .split 1 0x9783 1 7 (-88303735957386) box27924_4_gram29 box27924_4_gram34
private theorem box27924_4_gram28_checked : box27924_4_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_4_gram28_run box27924_4_gram28_left_eq box27924_4_gram28_right_eq box27924_4_gram29_checked box27924_4_gram34_checked

def box27924_4_gram18 : Tree 12 := .split 1 0x8271 3 7 (56580088787931) box27924_4_gram19 box27924_4_gram28
private theorem box27924_4_gram18_checked : box27924_4_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_4_gram18_run box27924_4_gram18_left_eq box27924_4_gram18_right_eq box27924_4_gram19_checked box27924_4_gram28_checked

private def box27924_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram17_right.bind (run row27924Orientation.signs 16 0x4375a1747154a781547171545471715454717154547171545471854171545471))).map Grid.toRows)
private def box27924_4_gram39_run0 : Option (Grid 12) := box27924_4_gram39_run0Rows.map Grid.ofRows
private theorem box27924_4_gram39_run0_eq : (box27924_4_gram17_right.bind (run row27924Orientation.signs 16 0x4375a1747154a781547171545471715454717154547171545471854171545471)) = box27924_4_gram39_run0 := by decide +kernel

private theorem box27924_4_gram39_run : box27924_4_gram17_right.bind (run row27924Orientation.signs 16 0x4375a1747154a781547171545471715454717154547171545471854171545471) = box27924_4_gram39_run0 :=
  box27924_4_gram39_run0_eq

private def box27924_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram39_run0 0 0 3 7 (56580088787931) false).map Grid.toRows)
private def box27924_4_gram39_left : Option (Grid 12) := box27924_4_gram39_leftRows.map Grid.ofRows
private theorem box27924_4_gram39_left_eq : splitChild? row27924Orientation.signs box27924_4_gram39_run0 0 0 3 7 (56580088787931) false = box27924_4_gram39_left := by decide +kernel

private def box27924_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_4_gram39_run0 0 0 3 7 (56580088787931) true).map Grid.toRows)
private def box27924_4_gram39_right : Option (Grid 12) := box27924_4_gram39_rightRows.map Grid.ofRows
private theorem box27924_4_gram39_right_eq : splitChild? row27924Orientation.signs box27924_4_gram39_run0 0 0 3 7 (56580088787931) true = box27924_4_gram39_right := by decide +kernel

private def box27924_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram39_left.bind (run row27924Orientation.signs 22 0xa520a2b6b2735273ba53b753a253a352a0915341504140313270a084a57491738073914343715071a0417031))).map Grid.toRows)
private def box27924_4_gram40_run0 : Option (Grid 12) := box27924_4_gram40_run0Rows.map Grid.ofRows
private theorem box27924_4_gram40_run0_eq : (box27924_4_gram39_left.bind (run row27924Orientation.signs 22 0xa520a2b6b2735273ba53b753a253a352a0915341504140313270a084a57491738073914343715071a0417031)) = box27924_4_gram40_run0 := by decide +kernel

private theorem box27924_4_gram40_run : box27924_4_gram39_left.bind (run row27924Orientation.signs 22 0xa520a2b6b2735273ba53b753a253a352a0915341504140313270a084a57491738073914343715071a0417031) = box27924_4_gram40_run0 :=
  box27924_4_gram40_run0_eq

def box27924_4_gram40 : Tree 12 := .close 22 0xa520a2b6b2735273ba53b753a253a352a0915341504140313270a084a57491738073914343715071a0417031
private theorem box27924_4_gram40_checked : box27924_4_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box27924_4_gram40_run (by decide +kernel)

private def box27924_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram39_right.bind (run row27924Orientation.signs 32 0x321021a83287a2b682a5a574a17482732173ba53a753b253a352a781a28185715341321021a8a2b6a574a1747154827381732173ba53b253a352a78154714371827153413270a574a1747154a781547143717031))).map Grid.toRows)
private def box27924_4_gram41_run0 : Option (Grid 12) := box27924_4_gram41_run0Rows.map Grid.ofRows
private theorem box27924_4_gram41_run0_eq : (box27924_4_gram39_right.bind (run row27924Orientation.signs 32 0x321021a83287a2b682a5a574a17482732173ba53a753b253a352a781a28185715341321021a8a2b6a574a1747154827381732173ba53b253a352a78154714371827153413270a574a1747154a781547143717031)) = box27924_4_gram41_run0 := by decide +kernel

private def box27924_4_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram41_run0.bind (run row27924Orientation.signs 10 0x321021a83287a2b682a5a574a17482732173ba53))).map Grid.toRows)
private def box27924_4_gram41_run32 : Option (Grid 12) := box27924_4_gram41_run32Rows.map Grid.ofRows
private theorem box27924_4_gram41_run32_eq : (box27924_4_gram41_run0.bind (run row27924Orientation.signs 10 0x321021a83287a2b682a5a574a17482732173ba53)) = box27924_4_gram41_run32 := by decide +kernel

private theorem box27924_4_gram41_run : box27924_4_gram39_right.bind (run row27924Orientation.signs 42 0x321021a83287a2b682a5a574a17482732173ba53a753b253a352a781a28185715341321021a8a2b6a574a1747154827381732173ba53b253a352a78154714371827153413270a574a1747154a781547143717031) = box27924_4_gram41_run32 :=
  run_from_eq row27924Orientation.signs 32 10 0x321021a83287a2b682a5a574a17482732173ba53a753b253a352a781a28185715341321021a8a2b6a574a1747154827381732173ba53b253a352a78154714371827153413270a574a1747154a781547143717031 box27924_4_gram41_run0_eq (box27924_4_gram41_run32_eq)

def box27924_4_gram41 : Tree 12 := .close 42 0x321021a83287a2b682a5a574a17482732173ba53a753b253a352a781a28185715341321021a8a2b6a574a1747154827381732173ba53b253a352a78154714371827153413270a574a1747154a781547143717031
private theorem box27924_4_gram41_checked : box27924_4_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box27924_4_gram41_run (by decide +kernel)

def box27924_4_gram39 : Tree 12 := .split 16 0x4375a1747154a781547171545471715454717154547171545471854171545471 3 7 (56580088787931) box27924_4_gram40 box27924_4_gram41
private theorem box27924_4_gram39_checked : box27924_4_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_4_gram39_run box27924_4_gram39_left_eq box27924_4_gram39_right_eq box27924_4_gram40_checked box27924_4_gram41_checked

def box27924_4_gram17 : Tree 12 := .split 1 0x9783 1 7 (-64837470614227) box27924_4_gram18 box27924_4_gram39
private theorem box27924_4_gram17_checked : box27924_4_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_4_gram17_run box27924_4_gram17_left_eq box27924_4_gram17_right_eq box27924_4_gram18_checked box27924_4_gram39_checked

private def box27924_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram16_right.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a696b565b39573b27392738273b75365b26372ba626352a281ba902130321076b953975297329792b6b2a6b27392738273b073a281ba902130321096b795b7b3978297329792b67095a084b79397839573b2739273b07390738073b75350212180321076b9739896b795b7b3977095b7939783957390738073b75370535021218076b97398b39753977095b7939783957382738073b75370537398b3975397b79397837398978392838273b75373989783))).map Grid.toRows)
private def box27924_4_gram42_run0 : Option (Grid 12) := box27924_4_gram42_run0Rows.map Grid.ofRows
private theorem box27924_4_gram42_run0_eq : (box27924_4_gram16_right.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a696b565b39573b27392738273b75365b26372ba626352a281ba902130321076b953975297329792b6b2a6b27392738273b073a281ba902130321096b795b7b3978297329792b67095a084b79397839573b2739273b07390738073b75350212180321076b9739896b795b7b3977095b7939783957390738073b75370535021218076b97398b39753977095b7939783957382738073b75370537398b3975397b79397837398978392838273b75373989783)) = box27924_4_gram42_run0 := by decide +kernel

private def box27924_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram42_run0.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a696b565b39573b27392738273b75365b26372ba626352a281ba902130321076b953975297329792b6b2a6b27392738273b073a281ba902130321096b795b7b3978297329792b67095a084b79397839573b2739273b07390738073b75350212180321076b9739896b795b7b3977095b793))).map Grid.toRows)
private def box27924_4_gram42_run32 : Option (Grid 12) := box27924_4_gram42_run32Rows.map Grid.ofRows
private theorem box27924_4_gram42_run32_eq : (box27924_4_gram42_run0.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a696b565b39573b27392738273b75365b26372ba626352a281ba902130321076b953975297329792b6b2a6b27392738273b073a281ba902130321096b795b7b3978297329792b67095a084b79397839573b2739273b07390738073b75350212180321076b9739896b795b7b3977095b793)) = box27924_4_gram42_run32 := by decide +kernel

private def box27924_4_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_4_gram42_run32.bind (run row27924Orientation.signs 31 0x321021a882973297a2b692b6b2a696b565b39573b27392738273b75365b26372ba626352a281ba902130321076b953975297329792b6b2a6b27392738273))).map Grid.toRows)
private def box27924_4_gram42_run64 : Option (Grid 12) := box27924_4_gram42_run64Rows.map Grid.ofRows
private theorem box27924_4_gram42_run64_eq : (box27924_4_gram42_run32.bind (run row27924Orientation.signs 31 0x321021a882973297a2b692b6b2a696b565b39573b27392738273b75365b26372ba626352a281ba902130321076b953975297329792b6b2a6b27392738273)) = box27924_4_gram42_run64 := by decide +kernel

private theorem box27924_4_gram42_run : box27924_4_gram16_right.bind (run row27924Orientation.signs 95 0x321021a882973297a2b692b6b2a696b565b39573b27392738273b75365b26372ba626352a281ba902130321076b953975297329792b6b2a6b27392738273b073a281ba902130321096b795b7b3978297329792b67095a084b79397839573b2739273b07390738073b75350212180321076b9739896b795b7b3977095b7939783957390738073b75370535021218076b97398b39753977095b7939783957382738073b75370537398b3975397b79397837398978392838273b75373989783) = box27924_4_gram42_run64 :=
  run_from_eq row27924Orientation.signs 32 63 0x321021a882973297a2b692b6b2a696b565b39573b27392738273b75365b26372ba626352a281ba902130321076b953975297329792b6b2a6b27392738273b073a281ba902130321096b795b7b3978297329792b67095a084b79397839573b2739273b07390738073b75350212180321076b9739896b795b7b3977095b7939783957390738073b75370535021218076b97398b39753977095b7939783957382738073b75370537398b3975397b79397837398978392838273b75373989783 box27924_4_gram42_run0_eq (run_from_eq row27924Orientation.signs 32 31 0x321021a882973297a2b692b6b2a696b565b39573b27392738273b75365b26372ba626352a281ba902130321076b953975297329792b6b2a6b27392738273b073a281ba902130321096b795b7b3978297329792b67095a084b79397839573b2739273b07390738073b75350212180321076b9739896b795b7b3977095b793 box27924_4_gram42_run32_eq (box27924_4_gram42_run64_eq))

def box27924_4_gram42 : Tree 12 := .close 95 0x321021a882973297a2b692b6b2a696b565b39573b27392738273b75365b26372ba626352a281ba902130321076b953975297329792b6b2a6b27392738273b073a281ba902130321096b795b7b3978297329792b67095a084b79397839573b2739273b07390738073b75350212180321076b9739896b795b7b3977095b7939783957390738073b75370535021218076b97398b39753977095b7939783957382738073b75370537398b3975397b79397837398978392838273b75373989783
private theorem box27924_4_gram42_checked : box27924_4_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27924_4_gram42_run (by decide +kernel)

def box27924_4_gram16 : Tree 12 := .split 1 0x7398 3 7 (95255237647953) box27924_4_gram17 box27924_4_gram42
theorem box27924_4_gram16_checked : box27924_4_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_4_gram16_run box27924_4_gram16_left_eq box27924_4_gram16_right_eq box27924_4_gram17_checked box27924_4_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
