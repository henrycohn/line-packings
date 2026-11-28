module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box06.Bounds

/-! # Gram checks for row 27924 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram17_left.bind (run row27924Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27924_6_gram18_run0 : Option (Grid 12) := box27924_6_gram18_run0Rows.map Grid.ofRows
private theorem box27924_6_gram18_run0_eq : (box27924_6_gram17_left.bind (run row27924Orientation.signs 1 0x8271)) = box27924_6_gram18_run0 := by decide +kernel

private theorem box27924_6_gram18_run : box27924_6_gram17_left.bind (run row27924Orientation.signs 1 0x8271) = box27924_6_gram18_run0 :=
  box27924_6_gram18_run0_eq

private def box27924_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram18_run0 0 0 3 7 (58814140639893) false).map Grid.toRows)
private def box27924_6_gram18_left : Option (Grid 12) := box27924_6_gram18_leftRows.map Grid.ofRows
private theorem box27924_6_gram18_left_eq : splitChild? row27924Orientation.signs box27924_6_gram18_run0 0 0 3 7 (58814140639893) false = box27924_6_gram18_left := by decide +kernel

private def box27924_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram18_run0 0 0 3 7 (58814140639893) true).map Grid.toRows)
private def box27924_6_gram18_right : Option (Grid 12) := box27924_6_gram18_rightRows.map Grid.ofRows
private theorem box27924_6_gram18_right_eq : splitChild? row27924Orientation.signs box27924_6_gram18_run0 0 0 3 7 (58814140639893) true = box27924_6_gram18_right := by decide +kernel

private theorem box27924_6_gram19_run : box27924_6_gram18_left.bind (run row27924Orientation.signs 0 0x0) = box27924_6_gram18_left :=
  run_from_zero row27924Orientation.signs 0 box27924_6_gram18_left

private def box27924_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram18_left 0 0 1 7 (-89930292986378) false).map Grid.toRows)
private def box27924_6_gram19_left : Option (Grid 12) := box27924_6_gram19_leftRows.map Grid.ofRows
private theorem box27924_6_gram19_left_eq : splitChild? row27924Orientation.signs box27924_6_gram18_left 0 0 1 7 (-89930292986378) false = box27924_6_gram19_left := by decide +kernel

private def box27924_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram18_left 0 0 1 7 (-89930292986378) true).map Grid.toRows)
private def box27924_6_gram19_right : Option (Grid 12) := box27924_6_gram19_rightRows.map Grid.ofRows
private theorem box27924_6_gram19_right_eq : splitChild? row27924Orientation.signs box27924_6_gram18_left 0 0 1 7 (-89930292986378) true = box27924_6_gram19_right := by decide +kernel

private def box27924_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram19_left.bind (run row27924Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27924_6_gram20_run0 : Option (Grid 12) := box27924_6_gram20_run0Rows.map Grid.ofRows
private theorem box27924_6_gram20_run0_eq : (box27924_6_gram19_left.bind (run row27924Orientation.signs 2 0x43755471)) = box27924_6_gram20_run0 := by decide +kernel

private theorem box27924_6_gram20_run : box27924_6_gram19_left.bind (run row27924Orientation.signs 2 0x43755471) = box27924_6_gram20_run0 :=
  box27924_6_gram20_run0_eq

private def box27924_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram20_run0 0 0 3 7 (39439124362935) false).map Grid.toRows)
private def box27924_6_gram20_left : Option (Grid 12) := box27924_6_gram20_leftRows.map Grid.ofRows
private theorem box27924_6_gram20_left_eq : splitChild? row27924Orientation.signs box27924_6_gram20_run0 0 0 3 7 (39439124362935) false = box27924_6_gram20_left := by decide +kernel

private def box27924_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram20_run0 0 0 3 7 (39439124362935) true).map Grid.toRows)
private def box27924_6_gram20_right : Option (Grid 12) := box27924_6_gram20_rightRows.map Grid.ofRows
private theorem box27924_6_gram20_right_eq : splitChild? row27924Orientation.signs box27924_6_gram20_run0 0 0 3 7 (39439124362935) true = box27924_6_gram20_right := by decide +kernel

private def box27924_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram20_left.bind (run row27924Orientation.signs 8 0x92309173327091b39783b173b7537031))).map Grid.toRows)
private def box27924_6_gram21_run0 : Option (Grid 12) := box27924_6_gram21_run0Rows.map Grid.ofRows
private theorem box27924_6_gram21_run0_eq : (box27924_6_gram20_left.bind (run row27924Orientation.signs 8 0x92309173327091b39783b173b7537031)) = box27924_6_gram21_run0 := by decide +kernel

private theorem box27924_6_gram21_run : box27924_6_gram20_left.bind (run row27924Orientation.signs 8 0x92309173327091b39783b173b7537031) = box27924_6_gram21_run0 :=
  box27924_6_gram21_run0_eq

private def box27924_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram21_run0 0 0 1 7 (-101574657136445) false).map Grid.toRows)
private def box27924_6_gram21_left : Option (Grid 12) := box27924_6_gram21_leftRows.map Grid.ofRows
private theorem box27924_6_gram21_left_eq : splitChild? row27924Orientation.signs box27924_6_gram21_run0 0 0 1 7 (-101574657136445) false = box27924_6_gram21_left := by decide +kernel

private def box27924_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram21_run0 0 0 1 7 (-101574657136445) true).map Grid.toRows)
private def box27924_6_gram21_right : Option (Grid 12) := box27924_6_gram21_rightRows.map Grid.ofRows
private theorem box27924_6_gram21_right_eq : splitChild? row27924Orientation.signs box27924_6_gram21_run0 0 0 1 7 (-101574657136445) true = box27924_6_gram21_right := by decide +kernel

private def box27924_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram21_left.bind (run row27924Orientation.signs 28 0x92a1a291921021a8a2b6ba84b873ba43a352b451a2b6b475b175b273b753ba43927352732173b453b451a54153413270a384547143717031))).map Grid.toRows)
private def box27924_6_gram22_run0 : Option (Grid 12) := box27924_6_gram22_run0Rows.map Grid.ofRows
private theorem box27924_6_gram22_run0_eq : (box27924_6_gram21_left.bind (run row27924Orientation.signs 28 0x92a1a291921021a8a2b6ba84b873ba43a352b451a2b6b475b175b273b753ba43927352732173b453b451a54153413270a384547143717031)) = box27924_6_gram22_run0 := by decide +kernel

private theorem box27924_6_gram22_run : box27924_6_gram21_left.bind (run row27924Orientation.signs 28 0x92a1a291921021a8a2b6ba84b873ba43a352b451a2b6b475b175b273b753ba43927352732173b453b451a54153413270a384547143717031) = box27924_6_gram22_run0 :=
  box27924_6_gram22_run0_eq

def box27924_6_gram22 : Tree 12 := .close 28 0x92a1a291921021a8a2b6ba84b873ba43a352b451a2b6b475b175b273b753ba43927352732173b453b451a54153413270a384547143717031
private theorem box27924_6_gram22_checked : box27924_6_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box27924_6_gram22_run (by decide +kernel)

private def box27924_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram21_right.bind (run row27924Orientation.signs 26 0xa291921021a9a2b6ba84b873b273927391732173b753a253b45153413270b397b475a574b173b753a78197815471537143717031))).map Grid.toRows)
private def box27924_6_gram23_run0 : Option (Grid 12) := box27924_6_gram23_run0Rows.map Grid.ofRows
private theorem box27924_6_gram23_run0_eq : (box27924_6_gram21_right.bind (run row27924Orientation.signs 26 0xa291921021a9a2b6ba84b873b273927391732173b753a253b45153413270b397b475a574b173b753a78197815471537143717031)) = box27924_6_gram23_run0 := by decide +kernel

private theorem box27924_6_gram23_run : box27924_6_gram21_right.bind (run row27924Orientation.signs 26 0xa291921021a9a2b6ba84b873b273927391732173b753a253b45153413270b397b475a574b173b753a78197815471537143717031) = box27924_6_gram23_run0 :=
  box27924_6_gram23_run0_eq

def box27924_6_gram23 : Tree 12 := .close 26 0xa291921021a9a2b6ba84b873b273927391732173b753a253b45153413270b397b475a574b173b753a78197815471537143717031
private theorem box27924_6_gram23_checked : box27924_6_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram23_run (by decide +kernel)

def box27924_6_gram21 : Tree 12 := .split 8 0x92309173327091b39783b173b7537031 1 7 (-101574657136445) box27924_6_gram22 box27924_6_gram23
private theorem box27924_6_gram21_checked : box27924_6_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram21_run box27924_6_gram21_left_eq box27924_6_gram21_right_eq box27924_6_gram22_checked box27924_6_gram23_checked

private def box27924_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram20_right.bind (run row27924Orientation.signs 28 0x92b7b27321733210b397a1742173b753a7913210b397a1742173b753a7913210b3972173b7533210b39791732173b7535341917597834371))).map Grid.toRows)
private def box27924_6_gram24_run0 : Option (Grid 12) := box27924_6_gram24_run0Rows.map Grid.ofRows
private theorem box27924_6_gram24_run0_eq : (box27924_6_gram20_right.bind (run row27924Orientation.signs 28 0x92b7b27321733210b397a1742173b753a7913210b397a1742173b753a7913210b3972173b7533210b39791732173b7535341917597834371)) = box27924_6_gram24_run0 := by decide +kernel

private theorem box27924_6_gram24_run : box27924_6_gram20_right.bind (run row27924Orientation.signs 28 0x92b7b27321733210b397a1742173b753a7913210b397a1742173b753a7913210b3972173b7533210b39791732173b7535341917597834371) = box27924_6_gram24_run0 :=
  box27924_6_gram24_run0_eq

private def box27924_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram24_run0 0 0 1 7 (-101574657136445) false).map Grid.toRows)
private def box27924_6_gram24_left : Option (Grid 12) := box27924_6_gram24_leftRows.map Grid.ofRows
private theorem box27924_6_gram24_left_eq : splitChild? row27924Orientation.signs box27924_6_gram24_run0 0 0 1 7 (-101574657136445) false = box27924_6_gram24_left := by decide +kernel

private def box27924_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram24_run0 0 0 1 7 (-101574657136445) true).map Grid.toRows)
private def box27924_6_gram24_right : Option (Grid 12) := box27924_6_gram24_rightRows.map Grid.ofRows
private theorem box27924_6_gram24_right_eq : splitChild? row27924Orientation.signs box27924_6_gram24_run0 0 0 1 7 (-101574657136445) true = box27924_6_gram24_right := by decide +kernel

private def box27924_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram24_left.bind (run row27924Orientation.signs 27 0x32b7b397b2a6ba84b873b753b453ba43a2918471b4515341219092703270b175a1749273917381739073a79154714371327170313210))).map Grid.toRows)
private def box27924_6_gram25_run0 : Option (Grid 12) := box27924_6_gram25_run0Rows.map Grid.ofRows
private theorem box27924_6_gram25_run0_eq : (box27924_6_gram24_left.bind (run row27924Orientation.signs 27 0x32b7b397b2a6ba84b873b753b453ba43a2918471b4515341219092703270b175a1749273917381739073a79154714371327170313210)) = box27924_6_gram25_run0 := by decide +kernel

private theorem box27924_6_gram25_run : box27924_6_gram24_left.bind (run row27924Orientation.signs 27 0x32b7b397b2a6ba84b873b753b453ba43a2918471b4515341219092703270b175a1749273917381739073a79154714371327170313210) = box27924_6_gram25_run0 :=
  box27924_6_gram25_run0_eq

def box27924_6_gram25 : Tree 12 := .close 27 0x32b7b397b2a6ba84b873b753b453ba43a2918471b4515341219092703270b175a1749273917381739073a79154714371327170313210
private theorem box27924_6_gram25_checked : box27924_6_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box27924_6_gram25_run (by decide +kernel)

private def box27924_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram24_right.bind (run row27924Orientation.signs 16 0x21a8a2b6ba84b873b27382732173b753b453ba4353413270b475547143717031))).map Grid.toRows)
private def box27924_6_gram26_run0 : Option (Grid 12) := box27924_6_gram26_run0Rows.map Grid.ofRows
private theorem box27924_6_gram26_run0_eq : (box27924_6_gram24_right.bind (run row27924Orientation.signs 16 0x21a8a2b6ba84b873b27382732173b753b453ba4353413270b475547143717031)) = box27924_6_gram26_run0 := by decide +kernel

private theorem box27924_6_gram26_run : box27924_6_gram24_right.bind (run row27924Orientation.signs 16 0x21a8a2b6ba84b873b27382732173b753b453ba4353413270b475547143717031) = box27924_6_gram26_run0 :=
  box27924_6_gram26_run0_eq

def box27924_6_gram26 : Tree 12 := .close 16 0x21a8a2b6ba84b873b27382732173b753b453ba4353413270b475547143717031
private theorem box27924_6_gram26_checked : box27924_6_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram26_run (by decide +kernel)

def box27924_6_gram24 : Tree 12 := .split 28 0x92b7b27321733210b397a1742173b753a7913210b397a1742173b753a7913210b3972173b7533210b39791732173b7535341917597834371 1 7 (-101574657136445) box27924_6_gram25 box27924_6_gram26
private theorem box27924_6_gram24_checked : box27924_6_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box27924_6_gram24_run box27924_6_gram24_left_eq box27924_6_gram24_right_eq box27924_6_gram25_checked box27924_6_gram26_checked

def box27924_6_gram20 : Tree 12 := .split 2 0x43755471 3 7 (39439124362935) box27924_6_gram21 box27924_6_gram24
private theorem box27924_6_gram20_checked : box27924_6_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram20_run box27924_6_gram20_left_eq box27924_6_gram20_right_eq box27924_6_gram21_checked box27924_6_gram24_checked

private def box27924_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram19_right.bind (run row27924Orientation.signs 8 0x91b3b173b75353414371437554717031))).map Grid.toRows)
private def box27924_6_gram27_run0 : Option (Grid 12) := box27924_6_gram27_run0Rows.map Grid.ofRows
private theorem box27924_6_gram27_run0_eq : (box27924_6_gram19_right.bind (run row27924Orientation.signs 8 0x91b3b173b75353414371437554717031)) = box27924_6_gram27_run0 := by decide +kernel

private theorem box27924_6_gram27_run : box27924_6_gram19_right.bind (run row27924Orientation.signs 8 0x91b3b173b75353414371437554717031) = box27924_6_gram27_run0 :=
  box27924_6_gram27_run0_eq

private def box27924_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram27_run0 0 0 3 7 (39439124362935) false).map Grid.toRows)
private def box27924_6_gram27_left : Option (Grid 12) := box27924_6_gram27_leftRows.map Grid.ofRows
private theorem box27924_6_gram27_left_eq : splitChild? row27924Orientation.signs box27924_6_gram27_run0 0 0 3 7 (39439124362935) false = box27924_6_gram27_left := by decide +kernel

private def box27924_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram27_run0 0 0 3 7 (39439124362935) true).map Grid.toRows)
private def box27924_6_gram27_right : Option (Grid 12) := box27924_6_gram27_rightRows.map Grid.ofRows
private theorem box27924_6_gram27_right_eq : splitChild? row27924Orientation.signs box27924_6_gram27_run0 0 0 3 7 (39439124362935) true = box27924_6_gram27_right := by decide +kernel

private def box27924_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram27_left.bind (run row27924Orientation.signs 14 0xb397b1739173b753b3979781917332709230b4759783b75370313270))).map Grid.toRows)
private def box27924_6_gram28_run0 : Option (Grid 12) := box27924_6_gram28_run0Rows.map Grid.ofRows
private theorem box27924_6_gram28_run0_eq : (box27924_6_gram27_left.bind (run row27924Orientation.signs 14 0xb397b1739173b753b3979781917332709230b4759783b75370313270)) = box27924_6_gram28_run0 := by decide +kernel

private theorem box27924_6_gram28_run : box27924_6_gram27_left.bind (run row27924Orientation.signs 14 0xb397b1739173b753b3979781917332709230b4759783b75370313270) = box27924_6_gram28_run0 :=
  box27924_6_gram28_run0_eq

private def box27924_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram28_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27924_6_gram28_left : Option (Grid 12) := box27924_6_gram28_leftRows.map Grid.ofRows
private theorem box27924_6_gram28_left_eq : splitChild? row27924Orientation.signs box27924_6_gram28_run0 0 0 1 7 (-78285928836312) false = box27924_6_gram28_left := by decide +kernel

private def box27924_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram28_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27924_6_gram28_right : Option (Grid 12) := box27924_6_gram28_rightRows.map Grid.ofRows
private theorem box27924_6_gram28_right_eq : splitChild? row27924Orientation.signs box27924_6_gram28_run0 0 0 1 7 (-78285928836312) true = box27924_6_gram28_right := by decide +kernel

private def box27924_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram28_left.bind (run row27924Orientation.signs 32 0x21a9a2b6ba84a174a793b873b27392732173b753a253a352b45153413270b897b397a2b6b475ba84a574b873b2735273b173b753b453a7919781547153714371b4517031))).map Grid.toRows)
private def box27924_6_gram29_run0 : Option (Grid 12) := box27924_6_gram29_run0Rows.map Grid.ofRows
private theorem box27924_6_gram29_run0_eq : (box27924_6_gram28_left.bind (run row27924Orientation.signs 32 0x21a9a2b6ba84a174a793b873b27392732173b753a253a352b45153413270b897b397a2b6b475ba84a574b873b2735273b173b753b453a7919781547153714371b4517031)) = box27924_6_gram29_run0 := by decide +kernel

private def box27924_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram29_run0.bind (run row27924Orientation.signs 2 0x21a9a2b6))).map Grid.toRows)
private def box27924_6_gram29_run32 : Option (Grid 12) := box27924_6_gram29_run32Rows.map Grid.ofRows
private theorem box27924_6_gram29_run32_eq : (box27924_6_gram29_run0.bind (run row27924Orientation.signs 2 0x21a9a2b6)) = box27924_6_gram29_run32 := by decide +kernel

private theorem box27924_6_gram29_run : box27924_6_gram28_left.bind (run row27924Orientation.signs 34 0x21a9a2b6ba84a174a793b873b27392732173b753a253a352b45153413270b897b397a2b6b475ba84a574b873b2735273b173b753b453a7919781547153714371b4517031) = box27924_6_gram29_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x21a9a2b6ba84a174a793b873b27392732173b753a253a352b45153413270b897b397a2b6b475ba84a574b873b2735273b173b753b453a7919781547153714371b4517031 box27924_6_gram29_run0_eq (box27924_6_gram29_run32_eq)

def box27924_6_gram29 : Tree 12 := .close 34 0x21a9a2b6ba84a174a793b873b27392732173b753a253a352b45153413270b897b397a2b6b475ba84a574b873b2735273b173b753b453a7919781547153714371b4517031
private theorem box27924_6_gram29_checked : box27924_6_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box27924_6_gram29_run (by decide +kernel)

private def box27924_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram28_right.bind (run row27924Orientation.signs 31 0x21a9a2b6a174a793b27392732173ba53b753a253a352978153413270b397a2b6ba84a574a793b873b27352739173b753a7919781547153714371b4517031))).map Grid.toRows)
private def box27924_6_gram30_run0 : Option (Grid 12) := box27924_6_gram30_run0Rows.map Grid.ofRows
private theorem box27924_6_gram30_run0_eq : (box27924_6_gram28_right.bind (run row27924Orientation.signs 31 0x21a9a2b6a174a793b27392732173ba53b753a253a352978153413270b397a2b6ba84a574a793b873b27352739173b753a7919781547153714371b4517031)) = box27924_6_gram30_run0 := by decide +kernel

private theorem box27924_6_gram30_run : box27924_6_gram28_right.bind (run row27924Orientation.signs 31 0x21a9a2b6a174a793b27392732173ba53b753a253a352978153413270b397a2b6ba84a574a793b873b27352739173b753a7919781547153714371b4517031) = box27924_6_gram30_run0 :=
  box27924_6_gram30_run0_eq

def box27924_6_gram30 : Tree 12 := .close 31 0x21a9a2b6a174a793b27392732173ba53b753a253a352978153413270b397a2b6ba84a574a793b873b27352739173b753a7919781547153714371b4517031
private theorem box27924_6_gram30_checked : box27924_6_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram30_run (by decide +kernel)

def box27924_6_gram28 : Tree 12 := .split 14 0xb397b1739173b753b3979781917332709230b4759783b75370313270 1 7 (-78285928836312) box27924_6_gram29 box27924_6_gram30
private theorem box27924_6_gram28_checked : box27924_6_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram28_run box27924_6_gram28_left_eq box27924_6_gram28_right_eq box27924_6_gram29_checked box27924_6_gram30_checked

private def box27924_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram27_right.bind (run row27924Orientation.signs 32 0xa271a741a72121a0a190a720a21021a9a2b6a174a793ba53a072a352a091a281a2b6a574a174a793ba53a352a2b6a574a793b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a574a174b753a791b39792738273527391732173b7535341a04140313270a1849783928382738173437170313270))).map Grid.toRows)
private def box27924_6_gram31_run0 : Option (Grid 12) := box27924_6_gram31_run0Rows.map Grid.ofRows
private theorem box27924_6_gram31_run0_eq : (box27924_6_gram27_right.bind (run row27924Orientation.signs 32 0xa271a741a72121a0a190a720a21021a9a2b6a174a793ba53a072a352a091a281a2b6a574a174a793ba53a352a2b6a574a793b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a574a174b753a791b39792738273527391732173b7535341a04140313270a1849783928382738173437170313270)) = box27924_6_gram31_run0 := by decide +kernel

private def box27924_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram31_run0.bind (run row27924Orientation.signs 32 0xa271a741a72121a0a190a720a21021a9a2b6a174a793ba53a072a352a091a281a2b6a574a174a793ba53a352a2b6a574a793b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397))).map Grid.toRows)
private def box27924_6_gram31_run32 : Option (Grid 12) := box27924_6_gram31_run32Rows.map Grid.ofRows
private theorem box27924_6_gram31_run32_eq : (box27924_6_gram31_run0.bind (run row27924Orientation.signs 32 0xa271a741a72121a0a190a720a21021a9a2b6a174a793ba53a072a352a091a281a2b6a574a174a793ba53a352a2b6a574a793b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397)) = box27924_6_gram31_run32 := by decide +kernel

private def box27924_6_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram31_run32.bind (run row27924Orientation.signs 8 0xa271a741a72121a0a190a720a21021a9))).map Grid.toRows)
private def box27924_6_gram31_run64 : Option (Grid 12) := box27924_6_gram31_run64Rows.map Grid.ofRows
private theorem box27924_6_gram31_run64_eq : (box27924_6_gram31_run32.bind (run row27924Orientation.signs 8 0xa271a741a72121a0a190a720a21021a9)) = box27924_6_gram31_run64 := by decide +kernel

private theorem box27924_6_gram31_run : box27924_6_gram27_right.bind (run row27924Orientation.signs 72 0xa271a741a72121a0a190a720a21021a9a2b6a174a793ba53a072a352a091a281a2b6a574a174a793ba53a352a2b6a574a793b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a574a174b753a791b39792738273527391732173b7535341a04140313270a1849783928382738173437170313270) = box27924_6_gram31_run64 :=
  run_from_eq row27924Orientation.signs 32 40 0xa271a741a72121a0a190a720a21021a9a2b6a174a793ba53a072a352a091a281a2b6a574a174a793ba53a352a2b6a574a793b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a574a174b753a791b39792738273527391732173b7535341a04140313270a1849783928382738173437170313270 box27924_6_gram31_run0_eq (run_from_eq row27924Orientation.signs 32 8 0xa271a741a72121a0a190a720a21021a9a2b6a174a793ba53a072a352a091a281a2b6a574a174a793ba53a352a2b6a574a793b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397 box27924_6_gram31_run32_eq (box27924_6_gram31_run64_eq))

def box27924_6_gram31 : Tree 12 := .close 72 0xa271a741a72121a0a190a720a21021a9a2b6a174a793ba53a072a352a091a281a2b6a574a174a793ba53a352a2b6a574a793b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a574a174b753a791b39792738273527391732173b7535341a04140313270a1849783928382738173437170313270
private theorem box27924_6_gram31_checked : box27924_6_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram31_run (by decide +kernel)

def box27924_6_gram27 : Tree 12 := .split 8 0x91b3b173b75353414371437554717031 3 7 (39439124362935) box27924_6_gram28 box27924_6_gram31
private theorem box27924_6_gram27_checked : box27924_6_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_6_gram27_run box27924_6_gram27_left_eq box27924_6_gram27_right_eq box27924_6_gram28_checked box27924_6_gram31_checked

def box27924_6_gram19 : Tree 12 := .split 0 0x0 1 7 (-89930292986378) box27924_6_gram20 box27924_6_gram27
private theorem box27924_6_gram19_checked : box27924_6_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram19_run box27924_6_gram19_left_eq box27924_6_gram19_right_eq box27924_6_gram20_checked box27924_6_gram27_checked

private def box27924_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram18_right.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_6_gram32_run0 : Option (Grid 12) := box27924_6_gram32_run0Rows.map Grid.ofRows
private theorem box27924_6_gram32_run0_eq : (box27924_6_gram18_right.bind (run row27924Orientation.signs 1 0x9783)) = box27924_6_gram32_run0 := by decide +kernel

private theorem box27924_6_gram32_run : box27924_6_gram18_right.bind (run row27924Orientation.signs 1 0x9783) = box27924_6_gram32_run0 :=
  box27924_6_gram32_run0_eq

private def box27924_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram32_run0 0 0 1 7 (-89930292986378) false).map Grid.toRows)
private def box27924_6_gram32_left : Option (Grid 12) := box27924_6_gram32_leftRows.map Grid.ofRows
private theorem box27924_6_gram32_left_eq : splitChild? row27924Orientation.signs box27924_6_gram32_run0 0 0 1 7 (-89930292986378) false = box27924_6_gram32_left := by decide +kernel

private def box27924_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram32_run0 0 0 1 7 (-89930292986378) true).map Grid.toRows)
private def box27924_6_gram32_right : Option (Grid 12) := box27924_6_gram32_rightRows.map Grid.ofRows
private theorem box27924_6_gram32_right_eq : splitChild? row27924Orientation.signs box27924_6_gram32_run0 0 0 1 7 (-89930292986378) true = box27924_6_gram32_right := by decide +kernel

private def box27924_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram32_left.bind (run row27924Orientation.signs 14 0x32105021213032102130321021303210213032109175547182713271))).map Grid.toRows)
private def box27924_6_gram33_run0 : Option (Grid 12) := box27924_6_gram33_run0Rows.map Grid.ofRows
private theorem box27924_6_gram33_run0_eq : (box27924_6_gram32_left.bind (run row27924Orientation.signs 14 0x32105021213032102130321021303210213032109175547182713271)) = box27924_6_gram33_run0 := by decide +kernel

private theorem box27924_6_gram33_run : box27924_6_gram32_left.bind (run row27924Orientation.signs 14 0x32105021213032102130321021303210213032109175547182713271) = box27924_6_gram33_run0 :=
  box27924_6_gram33_run0_eq

private def box27924_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram33_run0 0 0 3 7 (78189156916851) false).map Grid.toRows)
private def box27924_6_gram33_left : Option (Grid 12) := box27924_6_gram33_leftRows.map Grid.ofRows
private theorem box27924_6_gram33_left_eq : splitChild? row27924Orientation.signs box27924_6_gram33_run0 0 0 3 7 (78189156916851) false = box27924_6_gram33_left := by decide +kernel

private def box27924_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram33_run0 0 0 3 7 (78189156916851) true).map Grid.toRows)
private def box27924_6_gram33_right : Option (Grid 12) := box27924_6_gram33_rightRows.map Grid.ofRows
private theorem box27924_6_gram33_right_eq : splitChild? row27924Orientation.signs box27924_6_gram33_run0 0 0 3 7 (78189156916851) true = box27924_6_gram33_right := by decide +kernel

private def box27924_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram33_left.bind (run row27924Orientation.signs 7 0x8173819391734350859797838273))).map Grid.toRows)
private def box27924_6_gram34_run0 : Option (Grid 12) := box27924_6_gram34_run0Rows.map Grid.ofRows
private theorem box27924_6_gram34_run0_eq : (box27924_6_gram33_left.bind (run row27924Orientation.signs 7 0x8173819391734350859797838273)) = box27924_6_gram34_run0 := by decide +kernel

private theorem box27924_6_gram34_run : box27924_6_gram33_left.bind (run row27924Orientation.signs 7 0x8173819391734350859797838273) = box27924_6_gram34_run0 :=
  box27924_6_gram34_run0_eq

private def box27924_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram34_run0 0 0 1 7 (-101574657136445) false).map Grid.toRows)
private def box27924_6_gram34_left : Option (Grid 12) := box27924_6_gram34_leftRows.map Grid.ofRows
private theorem box27924_6_gram34_left_eq : splitChild? row27924Orientation.signs box27924_6_gram34_run0 0 0 1 7 (-101574657136445) false = box27924_6_gram34_left := by decide +kernel

private def box27924_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram34_run0 0 0 1 7 (-101574657136445) true).map Grid.toRows)
private def box27924_6_gram34_right : Option (Grid 12) := box27924_6_gram34_rightRows.map Grid.ofRows
private theorem box27924_6_gram34_right_eq : splitChild? row27924Orientation.signs box27924_6_gram34_run0 0 0 1 7 (-101574657136445) true = box27924_6_gram34_right := by decide +kernel

private def box27924_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram34_left.bind (run row27924Orientation.signs 28 0x321021a832b7a2b6b2a6a184b273ba53b753ba43a391a28184715341b475a584a184a574857391738173b753a79185718471547153714371))).map Grid.toRows)
private def box27924_6_gram35_run0 : Option (Grid 12) := box27924_6_gram35_run0Rows.map Grid.ofRows
private theorem box27924_6_gram35_run0_eq : (box27924_6_gram34_left.bind (run row27924Orientation.signs 28 0x321021a832b7a2b6b2a6a184b273ba53b753ba43a391a28184715341b475a584a184a574857391738173b753a79185718471547153714371)) = box27924_6_gram35_run0 := by decide +kernel

private theorem box27924_6_gram35_run : box27924_6_gram34_left.bind (run row27924Orientation.signs 28 0x321021a832b7a2b6b2a6a184b273ba53b753ba43a391a28184715341b475a584a184a574857391738173b753a79185718471547153714371) = box27924_6_gram35_run0 :=
  box27924_6_gram35_run0_eq

def box27924_6_gram35 : Tree 12 := .close 28 0x321021a832b7a2b6b2a6a184b273ba53b753ba43a391a28184715341b475a584a184a574857391738173b753a79185718471547153714371
private theorem box27924_6_gram35_checked : box27924_6_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box27924_6_gram35_run (by decide +kernel)

private def box27924_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram34_right.bind (run row27924Orientation.signs 21 0x321021a832b7a2b6b2a6b273ba53b753a391a2815341a584a184a57491738173a7918571847154714371))).map Grid.toRows)
private def box27924_6_gram36_run0 : Option (Grid 12) := box27924_6_gram36_run0Rows.map Grid.ofRows
private theorem box27924_6_gram36_run0_eq : (box27924_6_gram34_right.bind (run row27924Orientation.signs 21 0x321021a832b7a2b6b2a6b273ba53b753a391a2815341a584a184a57491738173a7918571847154714371)) = box27924_6_gram36_run0 := by decide +kernel

private theorem box27924_6_gram36_run : box27924_6_gram34_right.bind (run row27924Orientation.signs 21 0x321021a832b7a2b6b2a6b273ba53b753a391a2815341a584a184a57491738173a7918571847154714371) = box27924_6_gram36_run0 :=
  box27924_6_gram36_run0_eq

def box27924_6_gram36 : Tree 12 := .close 21 0x321021a832b7a2b6b2a6b273ba53b753a391a2815341a584a184a57491738173a7918571847154714371
private theorem box27924_6_gram36_checked : box27924_6_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram36_run (by decide +kernel)

def box27924_6_gram34 : Tree 12 := .split 7 0x8173819391734350859797838273 1 7 (-101574657136445) box27924_6_gram35 box27924_6_gram36
private theorem box27924_6_gram34_checked : box27924_6_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram34_run box27924_6_gram34_left_eq box27924_6_gram34_right_eq box27924_6_gram35_checked box27924_6_gram36_checked

private def box27924_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram33_right.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a6ba84a1749273b253a1b291b2b4a2ba62b132a281527142714251ba21b82153212130321096baa7b9b4a9a2b6b2a6b475b175a1848193928392738273b753b253a182ba629152b732b132a28152715321ba9021303210b2a6a184a084819392738273b073b753b2539152a281527140315321ba90435021303210509794759573927382739173b07390737032a081502121303210b7939783928321738073b753437132717031))).map Grid.toRows)
private def box27924_6_gram37_run0 : Option (Grid 12) := box27924_6_gram37_run0Rows.map Grid.ofRows
private theorem box27924_6_gram37_run0_eq : (box27924_6_gram33_right.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a6ba84a1749273b253a1b291b2b4a2ba62b132a281527142714251ba21b82153212130321096baa7b9b4a9a2b6b2a6b475b175a1848193928392738273b753b253a182ba629152b732b132a28152715321ba9021303210b2a6a184a084819392738273b073b753b2539152a281527140315321ba90435021303210509794759573927382739173b07390737032a081502121303210b7939783928321738073b753437132717031)) = box27924_6_gram37_run0 := by decide +kernel

private def box27924_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram37_run0.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a6ba84a1749273b253a1b291b2b4a2ba62b132a281527142714251ba21b82153212130321096baa7b9b4a9a2b6b2a6b475b175a1848193928392738273b753b253a182ba629152b732b132a28152715321ba9021303210b2a6a184a084819392738273b073b753))).map Grid.toRows)
private def box27924_6_gram37_run32 : Option (Grid 12) := box27924_6_gram37_run32Rows.map Grid.ofRows
private theorem box27924_6_gram37_run32_eq : (box27924_6_gram37_run0.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a6ba84a1749273b253a1b291b2b4a2ba62b132a281527142714251ba21b82153212130321096baa7b9b4a9a2b6b2a6b475b175a1848193928392738273b753b253a182ba629152b732b132a28152715321ba9021303210b2a6a184a084819392738273b073b753)) = box27924_6_gram37_run32 := by decide +kernel

private def box27924_6_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram37_run32.bind (run row27924Orientation.signs 23 0x21a9a2b692b6b2a6ba84a1749273b253a1b291b2b4a2ba62b132a281527142714251ba21b82153212130321096ba))).map Grid.toRows)
private def box27924_6_gram37_run64 : Option (Grid 12) := box27924_6_gram37_run64Rows.map Grid.ofRows
private theorem box27924_6_gram37_run64_eq : (box27924_6_gram37_run32.bind (run row27924Orientation.signs 23 0x21a9a2b692b6b2a6ba84a1749273b253a1b291b2b4a2ba62b132a281527142714251ba21b82153212130321096ba)) = box27924_6_gram37_run64 := by decide +kernel

private theorem box27924_6_gram37_run : box27924_6_gram33_right.bind (run row27924Orientation.signs 87 0x21a9a2b692b6b2a6ba84a1749273b253a1b291b2b4a2ba62b132a281527142714251ba21b82153212130321096baa7b9b4a9a2b6b2a6b475b175a1848193928392738273b753b253a182ba629152b732b132a28152715321ba9021303210b2a6a184a084819392738273b073b753b2539152a281527140315321ba90435021303210509794759573927382739173b07390737032a081502121303210b7939783928321738073b753437132717031) = box27924_6_gram37_run64 :=
  run_from_eq row27924Orientation.signs 32 55 0x21a9a2b692b6b2a6ba84a1749273b253a1b291b2b4a2ba62b132a281527142714251ba21b82153212130321096baa7b9b4a9a2b6b2a6b475b175a1848193928392738273b753b253a182ba629152b732b132a28152715321ba9021303210b2a6a184a084819392738273b073b753b2539152a281527140315321ba90435021303210509794759573927382739173b07390737032a081502121303210b7939783928321738073b753437132717031 box27924_6_gram37_run0_eq (run_from_eq row27924Orientation.signs 32 23 0x21a9a2b692b6b2a6ba84a1749273b253a1b291b2b4a2ba62b132a281527142714251ba21b82153212130321096baa7b9b4a9a2b6b2a6b475b175a1848193928392738273b753b253a182ba629152b732b132a28152715321ba9021303210b2a6a184a084819392738273b073b753 box27924_6_gram37_run32_eq (box27924_6_gram37_run64_eq))

def box27924_6_gram37 : Tree 12 := .close 87 0x21a9a2b692b6b2a6ba84a1749273b253a1b291b2b4a2ba62b132a281527142714251ba21b82153212130321096baa7b9b4a9a2b6b2a6b475b175a1848193928392738273b753b253a182ba629152b732b132a28152715321ba9021303210b2a6a184a084819392738273b073b753b2539152a281527140315321ba90435021303210509794759573927382739173b07390737032a081502121303210b7939783928321738073b753437132717031
private theorem box27924_6_gram37_checked : box27924_6_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram37_run (by decide +kernel)

def box27924_6_gram33 : Tree 12 := .split 14 0x32105021213032102130321021303210213032109175547182713271 3 7 (78189156916851) box27924_6_gram34 box27924_6_gram37
private theorem box27924_6_gram33_checked : box27924_6_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram33_run box27924_6_gram33_left_eq box27924_6_gram33_right_eq box27924_6_gram34_checked box27924_6_gram37_checked

private def box27924_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram32_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_6_gram38_run0 : Option (Grid 12) := box27924_6_gram38_run0Rows.map Grid.ofRows
private theorem box27924_6_gram38_run0_eq : (box27924_6_gram32_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_6_gram38_run0 := by decide +kernel

private theorem box27924_6_gram38_run : box27924_6_gram32_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_6_gram38_run0 :=
  box27924_6_gram38_run0_eq

private def box27924_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram38_run0 0 0 3 7 (78189156916851) false).map Grid.toRows)
private def box27924_6_gram38_left : Option (Grid 12) := box27924_6_gram38_leftRows.map Grid.ofRows
private theorem box27924_6_gram38_left_eq : splitChild? row27924Orientation.signs box27924_6_gram38_run0 0 0 3 7 (78189156916851) false = box27924_6_gram38_left := by decide +kernel

private def box27924_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram38_run0 0 0 3 7 (78189156916851) true).map Grid.toRows)
private def box27924_6_gram38_right : Option (Grid 12) := box27924_6_gram38_rightRows.map Grid.ofRows
private theorem box27924_6_gram38_right_eq : splitChild? row27924Orientation.signs box27924_6_gram38_run0 0 0 3 7 (78189156916851) true = box27924_6_gram38_right := by decide +kernel

private def box27924_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram38_left.bind (run row27924Orientation.signs 10 0xa174a791a1749173a7914375a184978391738173))).map Grid.toRows)
private def box27924_6_gram39_run0 : Option (Grid 12) := box27924_6_gram39_run0Rows.map Grid.ofRows
private theorem box27924_6_gram39_run0_eq : (box27924_6_gram38_left.bind (run row27924Orientation.signs 10 0xa174a791a1749173a7914375a184978391738173)) = box27924_6_gram39_run0 := by decide +kernel

private theorem box27924_6_gram39_run : box27924_6_gram38_left.bind (run row27924Orientation.signs 10 0xa174a791a1749173a7914375a184978391738173) = box27924_6_gram39_run0 :=
  box27924_6_gram39_run0_eq

private def box27924_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram39_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27924_6_gram39_left : Option (Grid 12) := box27924_6_gram39_leftRows.map Grid.ofRows
private theorem box27924_6_gram39_left_eq : splitChild? row27924Orientation.signs box27924_6_gram39_run0 0 0 1 7 (-78285928836312) false = box27924_6_gram39_left := by decide +kernel

private def box27924_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram39_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27924_6_gram39_right : Option (Grid 12) := box27924_6_gram39_rightRows.map Grid.ofRows
private theorem box27924_6_gram39_right_eq : splitChild? row27924Orientation.signs box27924_6_gram39_run0 0 0 1 7 (-78285928836312) true = box27924_6_gram39_right := by decide +kernel

private def box27924_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram39_left.bind (run row27924Orientation.signs 21 0x21a8a2b6a174b27382732173ba53b753a352a891a791a39153413270a574a1749173a791547143717031))).map Grid.toRows)
private def box27924_6_gram40_run0 : Option (Grid 12) := box27924_6_gram40_run0Rows.map Grid.ofRows
private theorem box27924_6_gram40_run0_eq : (box27924_6_gram39_left.bind (run row27924Orientation.signs 21 0x21a8a2b6a174b27382732173ba53b753a352a891a791a39153413270a574a1749173a791547143717031)) = box27924_6_gram40_run0 := by decide +kernel

private theorem box27924_6_gram40_run : box27924_6_gram39_left.bind (run row27924Orientation.signs 21 0x21a8a2b6a174b27382732173ba53b753a352a891a791a39153413270a574a1749173a791547143717031) = box27924_6_gram40_run0 :=
  box27924_6_gram40_run0_eq

def box27924_6_gram40 : Tree 12 := .close 21 0x21a8a2b6a174b27382732173ba53b753a352a891a791a39153413270a574a1749173a791547143717031
private theorem box27924_6_gram40_checked : box27924_6_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box27924_6_gram40_run (by decide +kernel)

private def box27924_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram39_right.bind (run row27924Orientation.signs 23 0x21a8a2b6a174b27382732173ba53b753a352a891a791a391a78153413270a574a17491738173a791547143717031))).map Grid.toRows)
private def box27924_6_gram41_run0 : Option (Grid 12) := box27924_6_gram41_run0Rows.map Grid.ofRows
private theorem box27924_6_gram41_run0_eq : (box27924_6_gram39_right.bind (run row27924Orientation.signs 23 0x21a8a2b6a174b27382732173ba53b753a352a891a791a391a78153413270a574a17491738173a791547143717031)) = box27924_6_gram41_run0 := by decide +kernel

private theorem box27924_6_gram41_run : box27924_6_gram39_right.bind (run row27924Orientation.signs 23 0x21a8a2b6a174b27382732173ba53b753a352a891a791a391a78153413270a574a17491738173a791547143717031) = box27924_6_gram41_run0 :=
  box27924_6_gram41_run0_eq

def box27924_6_gram41 : Tree 12 := .close 23 0x21a8a2b6a174b27382732173ba53b753a352a891a791a391a78153413270a574a17491738173a791547143717031
private theorem box27924_6_gram41_checked : box27924_6_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram41_run (by decide +kernel)

def box27924_6_gram39 : Tree 12 := .split 10 0xa174a791a1749173a7914375a184978391738173 1 7 (-78285928836312) box27924_6_gram40 box27924_6_gram41
private theorem box27924_6_gram39_checked : box27924_6_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram39_run box27924_6_gram39_left_eq box27924_6_gram39_right_eq box27924_6_gram40_checked box27924_6_gram41_checked

private def box27924_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram38_right.bind (run row27924Orientation.signs 12 0x218082733210957391732130321097838173807332717031))).map Grid.toRows)
private def box27924_6_gram42_run0 : Option (Grid 12) := box27924_6_gram42_run0Rows.map Grid.ofRows
private theorem box27924_6_gram42_run0_eq : (box27924_6_gram38_right.bind (run row27924Orientation.signs 12 0x218082733210957391732130321097838173807332717031)) = box27924_6_gram42_run0 := by decide +kernel

private theorem box27924_6_gram42_run : box27924_6_gram38_right.bind (run row27924Orientation.signs 12 0x218082733210957391732130321097838173807332717031) = box27924_6_gram42_run0 :=
  box27924_6_gram42_run0_eq

private def box27924_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram42_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27924_6_gram42_left : Option (Grid 12) := box27924_6_gram42_leftRows.map Grid.ofRows
private theorem box27924_6_gram42_left_eq : splitChild? row27924Orientation.signs box27924_6_gram42_run0 0 0 1 7 (-78285928836312) false = box27924_6_gram42_left := by decide +kernel

private def box27924_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram42_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27924_6_gram42_right : Option (Grid 12) := box27924_6_gram42_rightRows.map Grid.ofRows
private theorem box27924_6_gram42_right_eq : splitChild? row27924Orientation.signs box27924_6_gram42_run0 0 0 1 7 (-78285928836312) true = box27924_6_gram42_right := by decide +kernel

private def box27924_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram42_left.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a68273ba53b753b253ba62a281534121303210b2a6a395a184a5748273ba53b253a391a781a28184714371213032104375a784a184a574917381732173a79184715471537132713210))).map Grid.toRows)
private def box27924_6_gram43_run0 : Option (Grid 12) := box27924_6_gram43_run0Rows.map Grid.ofRows
private theorem box27924_6_gram43_run0_eq : (box27924_6_gram42_left.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a68273ba53b753b253ba62a281534121303210b2a6a395a184a5748273ba53b253a391a781a28184714371213032104375a784a184a574917381732173a79184715471537132713210)) = box27924_6_gram43_run0 := by decide +kernel

private def box27924_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram43_run0.bind (run row27924Orientation.signs 9 0x321021a832b7a2b6b2a68273ba53b753b253))).map Grid.toRows)
private def box27924_6_gram43_run32 : Option (Grid 12) := box27924_6_gram43_run32Rows.map Grid.ofRows
private theorem box27924_6_gram43_run32_eq : (box27924_6_gram43_run0.bind (run row27924Orientation.signs 9 0x321021a832b7a2b6b2a68273ba53b753b253)) = box27924_6_gram43_run32 := by decide +kernel

private theorem box27924_6_gram43_run : box27924_6_gram42_left.bind (run row27924Orientation.signs 41 0x321021a832b7a2b6b2a68273ba53b753b253ba62a281534121303210b2a6a395a184a5748273ba53b253a391a781a28184714371213032104375a784a184a574917381732173a79184715471537132713210) = box27924_6_gram43_run32 :=
  run_from_eq row27924Orientation.signs 32 9 0x321021a832b7a2b6b2a68273ba53b753b253ba62a281534121303210b2a6a395a184a5748273ba53b253a391a781a28184714371213032104375a784a184a574917381732173a79184715471537132713210 box27924_6_gram43_run0_eq (box27924_6_gram43_run32_eq)

def box27924_6_gram43 : Tree 12 := .close 41 0x321021a832b7a2b6b2a68273ba53b753b253ba62a281534121303210b2a6a395a184a5748273ba53b253a391a781a28184714371213032104375a784a184a574917381732173a79184715471537132713210
private theorem box27924_6_gram43_checked : box27924_6_gram43.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box27924_6_gram43_run (by decide +kernel)

private def box27924_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram42_right.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6ba53b753ba62a352a2812180a2b6b2a6a395a574a1748273ba53b253a352a791a3913270a184a57491738173a791a281547153717031))).map Grid.toRows)
private def box27924_6_gram44_run0 : Option (Grid 12) := box27924_6_gram44_run0Rows.map Grid.ofRows
private theorem box27924_6_gram44_run0_eq : (box27924_6_gram42_right.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6ba53b753ba62a352a2812180a2b6b2a6a395a574a1748273ba53b253a352a791a3913270a184a57491738173a791a281547153717031)) = box27924_6_gram44_run0 := by decide +kernel

private theorem box27924_6_gram44_run : box27924_6_gram42_right.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6ba53b753ba62a352a2812180a2b6b2a6a395a574a1748273ba53b253a352a791a3913270a184a57491738173a791a281547153717031) = box27924_6_gram44_run0 :=
  box27924_6_gram44_run0_eq

def box27924_6_gram44 : Tree 12 := .close 32 0x321021a832b7a2b6b2a6ba53b753ba62a352a2812180a2b6b2a6a395a574a1748273ba53b253a352a791a3913270a184a57491738173a791a281547153717031
private theorem box27924_6_gram44_checked : box27924_6_gram44.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram44_run (by decide +kernel)

def box27924_6_gram42 : Tree 12 := .split 12 0x218082733210957391732130321097838173807332717031 1 7 (-78285928836312) box27924_6_gram43 box27924_6_gram44
private theorem box27924_6_gram42_checked : box27924_6_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box27924_6_gram42_run box27924_6_gram42_left_eq box27924_6_gram42_right_eq box27924_6_gram43_checked box27924_6_gram44_checked

def box27924_6_gram38 : Tree 12 := .split 1 0x5471 3 7 (78189156916851) box27924_6_gram39 box27924_6_gram42
private theorem box27924_6_gram38_checked : box27924_6_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box27924_6_gram38_run box27924_6_gram38_left_eq box27924_6_gram38_right_eq box27924_6_gram39_checked box27924_6_gram42_checked

def box27924_6_gram32 : Tree 12 := .split 1 0x9783 1 7 (-89930292986378) box27924_6_gram33 box27924_6_gram38
private theorem box27924_6_gram32_checked : box27924_6_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_6_gram32_run box27924_6_gram32_left_eq box27924_6_gram32_right_eq box27924_6_gram33_checked box27924_6_gram38_checked

def box27924_6_gram18 : Tree 12 := .split 1 0x8271 3 7 (58814140639893) box27924_6_gram19 box27924_6_gram32
theorem box27924_6_gram18_checked : box27924_6_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram18_run box27924_6_gram18_left_eq box27924_6_gram18_right_eq box27924_6_gram19_checked box27924_6_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
