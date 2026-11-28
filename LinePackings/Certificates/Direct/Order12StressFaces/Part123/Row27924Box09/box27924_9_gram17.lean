module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box09.Bounds

/-! # Gram checks for row 27924 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27924_9_gram17_run : box27924_9_gram16_left.bind (run row27924Orientation.signs 0 0x0) = box27924_9_gram16_left :=
  run_from_zero row27924Orientation.signs 0 box27924_9_gram16_left

private def box27924_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram16_left 0 0 1 7 (-90807148285016) false).map Grid.toRows)
private def box27924_9_gram17_left : Option (Grid 12) := box27924_9_gram17_leftRows.map Grid.ofRows
private theorem box27924_9_gram17_left_eq : splitChild? row27924Orientation.signs box27924_9_gram16_left 0 0 1 7 (-90807148285016) false = box27924_9_gram17_left := by decide +kernel

private def box27924_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram16_left 0 0 1 7 (-90807148285016) true).map Grid.toRows)
private def box27924_9_gram17_right : Option (Grid 12) := box27924_9_gram17_rightRows.map Grid.ofRows
private theorem box27924_9_gram17_right_eq : splitChild? row27924Orientation.signs box27924_9_gram16_left 0 0 1 7 (-90807148285016) true = box27924_9_gram17_right := by decide +kernel

private def box27924_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram17_left.bind (run row27924Orientation.signs 3 0x437554715371))).map Grid.toRows)
private def box27924_9_gram18_run0 : Option (Grid 12) := box27924_9_gram18_run0Rows.map Grid.ofRows
private theorem box27924_9_gram18_run0_eq : (box27924_9_gram17_left.bind (run row27924Orientation.signs 3 0x437554715371)) = box27924_9_gram18_run0 := by decide +kernel

private theorem box27924_9_gram18_run : box27924_9_gram17_left.bind (run row27924Orientation.signs 3 0x437554715371) = box27924_9_gram18_run0 :=
  box27924_9_gram18_run0_eq

private def box27924_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram18_run0 0 0 3 7 (42414787040598) false).map Grid.toRows)
private def box27924_9_gram18_left : Option (Grid 12) := box27924_9_gram18_leftRows.map Grid.ofRows
private theorem box27924_9_gram18_left_eq : splitChild? row27924Orientation.signs box27924_9_gram18_run0 0 0 3 7 (42414787040598) false = box27924_9_gram18_left := by decide +kernel

private def box27924_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram18_run0 0 0 3 7 (42414787040598) true).map Grid.toRows)
private def box27924_9_gram18_right : Option (Grid 12) := box27924_9_gram18_rightRows.map Grid.ofRows
private theorem box27924_9_gram18_right_eq : splitChild? row27924Orientation.signs box27924_9_gram18_run0 0 0 3 7 (42414787040598) true = box27924_9_gram18_right := by decide +kernel

private def box27924_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram18_left.bind (run row27924Orientation.signs 7 0x9230327091b39783b173b7537031))).map Grid.toRows)
private def box27924_9_gram19_run0 : Option (Grid 12) := box27924_9_gram19_run0Rows.map Grid.ofRows
private theorem box27924_9_gram19_run0_eq : (box27924_9_gram18_left.bind (run row27924Orientation.signs 7 0x9230327091b39783b173b7537031)) = box27924_9_gram19_run0 := by decide +kernel

private theorem box27924_9_gram19_run : box27924_9_gram18_left.bind (run row27924Orientation.signs 7 0x9230327091b39783b173b7537031) = box27924_9_gram19_run0 :=
  box27924_9_gram19_run0_eq

private def box27924_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram19_run0 0 0 1 7 (-102055438522200) false).map Grid.toRows)
private def box27924_9_gram19_left : Option (Grid 12) := box27924_9_gram19_leftRows.map Grid.ofRows
private theorem box27924_9_gram19_left_eq : splitChild? row27924Orientation.signs box27924_9_gram19_run0 0 0 1 7 (-102055438522200) false = box27924_9_gram19_left := by decide +kernel

private def box27924_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram19_run0 0 0 1 7 (-102055438522200) true).map Grid.toRows)
private def box27924_9_gram19_right : Option (Grid 12) := box27924_9_gram19_rightRows.map Grid.ofRows
private theorem box27924_9_gram19_right_eq : splitChild? row27924Orientation.signs box27924_9_gram19_run0 0 0 1 7 (-102055438522200) true = box27924_9_gram19_right := by decide +kernel

private def box27924_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram19_left.bind (run row27924Orientation.signs 8 0xb451b475b175b7535341547143717031))).map Grid.toRows)
private def box27924_9_gram20_run0 : Option (Grid 12) := box27924_9_gram20_run0Rows.map Grid.ofRows
private theorem box27924_9_gram20_run0_eq : (box27924_9_gram19_left.bind (run row27924Orientation.signs 8 0xb451b475b175b7535341547143717031)) = box27924_9_gram20_run0 := by decide +kernel

private theorem box27924_9_gram20_run : box27924_9_gram19_left.bind (run row27924Orientation.signs 8 0xb451b475b175b7535341547143717031) = box27924_9_gram20_run0 :=
  box27924_9_gram20_run0_eq

private def box27924_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram20_run0 0 0 3 7 (32866096951256) false).map Grid.toRows)
private def box27924_9_gram20_left : Option (Grid 12) := box27924_9_gram20_leftRows.map Grid.ofRows
private theorem box27924_9_gram20_left_eq : splitChild? row27924Orientation.signs box27924_9_gram20_run0 0 0 3 7 (32866096951256) false = box27924_9_gram20_left := by decide +kernel

private def box27924_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram20_run0 0 0 3 7 (32866096951256) true).map Grid.toRows)
private def box27924_9_gram20_right : Option (Grid 12) := box27924_9_gram20_rightRows.map Grid.ofRows
private theorem box27924_9_gram20_right_eq : splitChild? row27924Orientation.signs box27924_9_gram20_run0 0 0 3 7 (32866096951256) true = box27924_9_gram20_right := by decide +kernel

private def box27924_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram20_left.bind (run row27924Orientation.signs 20 0x92a1a291921021a8a2b6ba84a1849083b8738473b273927382739173817321738073b75343713270))).map Grid.toRows)
private def box27924_9_gram21_run0 : Option (Grid 12) := box27924_9_gram21_run0Rows.map Grid.ofRows
private theorem box27924_9_gram21_run0_eq : (box27924_9_gram20_left.bind (run row27924Orientation.signs 20 0x92a1a291921021a8a2b6ba84a1849083b8738473b273927382739173817321738073b75343713270)) = box27924_9_gram21_run0 := by decide +kernel

private theorem box27924_9_gram21_run : box27924_9_gram20_left.bind (run row27924Orientation.signs 20 0x92a1a291921021a8a2b6ba84a1849083b8738473b273927382739173817321738073b75343713270) = box27924_9_gram21_run0 :=
  box27924_9_gram21_run0_eq

def box27924_9_gram21 : Tree 12 := .close 20 0x92a1a291921021a8a2b6ba84a1849083b8738473b273927382739173817321738073b75343713270
private theorem box27924_9_gram21_checked : box27924_9_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram21_run (by decide +kernel)

private def box27924_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram20_right.bind (run row27924Orientation.signs 17 0xb2a6ba84b873b273b753b453a28184713270b397a184978381732173437170313270))).map Grid.toRows)
private def box27924_9_gram22_run0 : Option (Grid 12) := box27924_9_gram22_run0Rows.map Grid.ofRows
private theorem box27924_9_gram22_run0_eq : (box27924_9_gram20_right.bind (run row27924Orientation.signs 17 0xb2a6ba84b873b273b753b453a28184713270b397a184978381732173437170313270)) = box27924_9_gram22_run0 := by decide +kernel

private theorem box27924_9_gram22_run : box27924_9_gram20_right.bind (run row27924Orientation.signs 17 0xb2a6ba84b873b273b753b453a28184713270b397a184978381732173437170313270) = box27924_9_gram22_run0 :=
  box27924_9_gram22_run0_eq

def box27924_9_gram22 : Tree 12 := .close 17 0xb2a6ba84b873b273b753b453a28184713270b397a184978381732173437170313270
private theorem box27924_9_gram22_checked : box27924_9_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram22_run (by decide +kernel)

def box27924_9_gram20 : Tree 12 := .split 8 0xb451b475b175b7535341547143717031 3 7 (32866096951256) box27924_9_gram21 box27924_9_gram22
private theorem box27924_9_gram20_checked : box27924_9_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram20_run box27924_9_gram20_left_eq box27924_9_gram20_right_eq box27924_9_gram21_checked box27924_9_gram22_checked

private def box27924_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram19_right.bind (run row27924Orientation.signs 9 0x9781b475b175b75391735341547143717031))).map Grid.toRows)
private def box27924_9_gram23_run0 : Option (Grid 12) := box27924_9_gram23_run0Rows.map Grid.ofRows
private theorem box27924_9_gram23_run0_eq : (box27924_9_gram19_right.bind (run row27924Orientation.signs 9 0x9781b475b175b75391735341547143717031)) = box27924_9_gram23_run0 := by decide +kernel

private theorem box27924_9_gram23_run : box27924_9_gram19_right.bind (run row27924Orientation.signs 9 0x9781b475b175b75391735341547143717031) = box27924_9_gram23_run0 :=
  box27924_9_gram23_run0_eq

private def box27924_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram23_run0 0 0 3 7 (32866096951256) false).map Grid.toRows)
private def box27924_9_gram23_left : Option (Grid 12) := box27924_9_gram23_leftRows.map Grid.ofRows
private theorem box27924_9_gram23_left_eq : splitChild? row27924Orientation.signs box27924_9_gram23_run0 0 0 3 7 (32866096951256) false = box27924_9_gram23_left := by decide +kernel

private def box27924_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram23_run0 0 0 3 7 (32866096951256) true).map Grid.toRows)
private def box27924_9_gram23_right : Option (Grid 12) := box27924_9_gram23_rightRows.map Grid.ofRows
private theorem box27924_9_gram23_right_eq : splitChild? row27924Orientation.signs box27924_9_gram23_run0 0 0 3 7 (32866096951256) true = box27924_9_gram23_right := by decide +kernel

private def box27924_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram23_left.bind (run row27924Orientation.signs 18 0xa2919271921021a9a2b6ba84a1849783b8738473b273927391732173b7534371b4513270))).map Grid.toRows)
private def box27924_9_gram24_run0 : Option (Grid 12) := box27924_9_gram24_run0Rows.map Grid.ofRows
private theorem box27924_9_gram24_run0_eq : (box27924_9_gram23_left.bind (run row27924Orientation.signs 18 0xa2919271921021a9a2b6ba84a1849783b8738473b273927391732173b7534371b4513270)) = box27924_9_gram24_run0 := by decide +kernel

private theorem box27924_9_gram24_run : box27924_9_gram23_left.bind (run row27924Orientation.signs 18 0xa2919271921021a9a2b6ba84a1849783b8738473b273927391732173b7534371b4513270) = box27924_9_gram24_run0 :=
  box27924_9_gram24_run0_eq

def box27924_9_gram24 : Tree 12 := .close 18 0xa2919271921021a9a2b6ba84a1849783b8738473b273927391732173b7534371b4513270
private theorem box27924_9_gram24_checked : box27924_9_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram24_run (by decide +kernel)

private def box27924_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram23_right.bind (run row27924Orientation.signs 21 0xb2a6ba84b873b273b753b453a2918471534192703270b897b39797839083817321738073437170313270))).map Grid.toRows)
private def box27924_9_gram25_run0 : Option (Grid 12) := box27924_9_gram25_run0Rows.map Grid.ofRows
private theorem box27924_9_gram25_run0_eq : (box27924_9_gram23_right.bind (run row27924Orientation.signs 21 0xb2a6ba84b873b273b753b453a2918471534192703270b897b39797839083817321738073437170313270)) = box27924_9_gram25_run0 := by decide +kernel

private theorem box27924_9_gram25_run : box27924_9_gram23_right.bind (run row27924Orientation.signs 21 0xb2a6ba84b873b273b753b453a2918471534192703270b897b39797839083817321738073437170313270) = box27924_9_gram25_run0 :=
  box27924_9_gram25_run0_eq

def box27924_9_gram25 : Tree 12 := .close 21 0xb2a6ba84b873b273b753b453a2918471534192703270b897b39797839083817321738073437170313270
private theorem box27924_9_gram25_checked : box27924_9_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram25_run (by decide +kernel)

def box27924_9_gram23 : Tree 12 := .split 9 0x9781b475b175b75391735341547143717031 3 7 (32866096951256) box27924_9_gram24 box27924_9_gram25
private theorem box27924_9_gram23_checked : box27924_9_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_9_gram23_run box27924_9_gram23_left_eq box27924_9_gram23_right_eq box27924_9_gram24_checked box27924_9_gram25_checked

def box27924_9_gram19 : Tree 12 := .split 7 0x9230327091b39783b173b7537031 1 7 (-102055438522200) box27924_9_gram20 box27924_9_gram23
private theorem box27924_9_gram19_checked : box27924_9_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram19_run box27924_9_gram19_left_eq box27924_9_gram19_right_eq box27924_9_gram20_checked box27924_9_gram23_checked

private def box27924_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram18_right.bind (run row27924Orientation.signs 8 0x8597b3979573b7535341b89797834371))).map Grid.toRows)
private def box27924_9_gram26_run0 : Option (Grid 12) := box27924_9_gram26_run0Rows.map Grid.ofRows
private theorem box27924_9_gram26_run0_eq : (box27924_9_gram18_right.bind (run row27924Orientation.signs 8 0x8597b3979573b7535341b89797834371)) = box27924_9_gram26_run0 := by decide +kernel

private theorem box27924_9_gram26_run : box27924_9_gram18_right.bind (run row27924Orientation.signs 8 0x8597b3979573b7535341b89797834371) = box27924_9_gram26_run0 :=
  box27924_9_gram26_run0_eq

private def box27924_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram26_run0 0 0 1 7 (-102055438522200) false).map Grid.toRows)
private def box27924_9_gram26_left : Option (Grid 12) := box27924_9_gram26_leftRows.map Grid.ofRows
private theorem box27924_9_gram26_left_eq : splitChild? row27924Orientation.signs box27924_9_gram26_run0 0 0 1 7 (-102055438522200) false = box27924_9_gram26_left := by decide +kernel

private def box27924_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram26_run0 0 0 1 7 (-102055438522200) true).map Grid.toRows)
private def box27924_9_gram26_right : Option (Grid 12) := box27924_9_gram26_rightRows.map Grid.ofRows
private theorem box27924_9_gram26_right_eq : splitChild? row27924Orientation.signs box27924_9_gram26_run0 0 0 1 7 (-102055438522200) true = box27924_9_gram26_right := by decide +kernel

private def box27924_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram26_left.bind (run row27924Orientation.signs 29 0x321021a8a2b6ba84a184b873b2738273b753ba4384713210b397b4758173b75321303210b39781758573b75353412130b397b753547143713271))).map Grid.toRows)
private def box27924_9_gram27_run0 : Option (Grid 12) := box27924_9_gram27_run0Rows.map Grid.ofRows
private theorem box27924_9_gram27_run0_eq : (box27924_9_gram26_left.bind (run row27924Orientation.signs 29 0x321021a8a2b6ba84a184b873b2738273b753ba4384713210b397b4758173b75321303210b39781758573b75353412130b397b753547143713271)) = box27924_9_gram27_run0 := by decide +kernel

private theorem box27924_9_gram27_run : box27924_9_gram26_left.bind (run row27924Orientation.signs 29 0x321021a8a2b6ba84a184b873b2738273b753ba4384713210b397b4758173b75321303210b39781758573b75353412130b397b753547143713271) = box27924_9_gram27_run0 :=
  box27924_9_gram27_run0_eq

def box27924_9_gram27 : Tree 12 := .close 29 0x321021a8a2b6ba84a184b873b2738273b753ba4384713210b397b4758173b75321303210b39781758573b75353412130b397b753547143713271
private theorem box27924_9_gram27_checked : box27924_9_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram27_run (by decide +kernel)

private def box27924_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram26_right.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6ba84b873b273ba53b753a281b451b397b475b175a584a384a184a574857382732173b753a791847153413270b39791738173b753547143717031))).map Grid.toRows)
private def box27924_9_gram28_run0 : Option (Grid 12) := box27924_9_gram28_run0Rows.map Grid.ofRows
private theorem box27924_9_gram28_run0_eq : (box27924_9_gram26_right.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6ba84b873b273ba53b753a281b451b397b475b175a584a384a184a574857382732173b753a791847153413270b39791738173b753547143717031)) = box27924_9_gram28_run0 := by decide +kernel

private def box27924_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram28_run0.bind (run row27924Orientation.signs 2 0x321021a8))).map Grid.toRows)
private def box27924_9_gram28_run32 : Option (Grid 12) := box27924_9_gram28_run32Rows.map Grid.ofRows
private theorem box27924_9_gram28_run32_eq : (box27924_9_gram28_run0.bind (run row27924Orientation.signs 2 0x321021a8)) = box27924_9_gram28_run32 := by decide +kernel

private theorem box27924_9_gram28_run : box27924_9_gram26_right.bind (run row27924Orientation.signs 34 0x321021a832b7a2b6b2a6ba84b873b273ba53b753a281b451b397b475b175a584a384a184a574857382732173b753a791847153413270b39791738173b753547143717031) = box27924_9_gram28_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x321021a832b7a2b6b2a6ba84b873b273ba53b753a281b451b397b475b175a584a384a184a574857382732173b753a791847153413270b39791738173b753547143717031 box27924_9_gram28_run0_eq (box27924_9_gram28_run32_eq)

def box27924_9_gram28 : Tree 12 := .close 34 0x321021a832b7a2b6b2a6ba84b873b273ba53b753a281b451b397b475b175a584a384a184a574857382732173b753a791847153413270b39791738173b753547143717031
private theorem box27924_9_gram28_checked : box27924_9_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram28_run (by decide +kernel)

def box27924_9_gram26 : Tree 12 := .split 8 0x8597b3979573b7535341b89797834371 1 7 (-102055438522200) box27924_9_gram27 box27924_9_gram28
private theorem box27924_9_gram26_checked : box27924_9_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_9_gram26_run box27924_9_gram26_left_eq box27924_9_gram26_right_eq box27924_9_gram27_checked box27924_9_gram28_checked

def box27924_9_gram18 : Tree 12 := .split 3 0x437554715371 3 7 (42414787040598) box27924_9_gram19 box27924_9_gram26
private theorem box27924_9_gram18_checked : box27924_9_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram18_run box27924_9_gram18_left_eq box27924_9_gram18_right_eq box27924_9_gram19_checked box27924_9_gram26_checked

private def box27924_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram17_right.bind (run row27924Orientation.signs 6 0x91b3b173b753437554717031))).map Grid.toRows)
private def box27924_9_gram29_run0 : Option (Grid 12) := box27924_9_gram29_run0Rows.map Grid.ofRows
private theorem box27924_9_gram29_run0_eq : (box27924_9_gram17_right.bind (run row27924Orientation.signs 6 0x91b3b173b753437554717031)) = box27924_9_gram29_run0 := by decide +kernel

private theorem box27924_9_gram29_run : box27924_9_gram17_right.bind (run row27924Orientation.signs 6 0x91b3b173b753437554717031) = box27924_9_gram29_run0 :=
  box27924_9_gram29_run0_eq

private def box27924_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram29_run0 0 0 3 7 (42414787040598) false).map Grid.toRows)
private def box27924_9_gram29_left : Option (Grid 12) := box27924_9_gram29_leftRows.map Grid.ofRows
private theorem box27924_9_gram29_left_eq : splitChild? row27924Orientation.signs box27924_9_gram29_run0 0 0 3 7 (42414787040598) false = box27924_9_gram29_left := by decide +kernel

private def box27924_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram29_run0 0 0 3 7 (42414787040598) true).map Grid.toRows)
private def box27924_9_gram29_right : Option (Grid 12) := box27924_9_gram29_rightRows.map Grid.ofRows
private theorem box27924_9_gram29_right_eq : splitChild? row27924Orientation.signs box27924_9_gram29_run0 0 0 3 7 (42414787040598) true = box27924_9_gram29_right := by decide +kernel

private def box27924_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram29_left.bind (run row27924Orientation.signs 7 0x917332709230a793978370313270))).map Grid.toRows)
private def box27924_9_gram30_run0 : Option (Grid 12) := box27924_9_gram30_run0Rows.map Grid.ofRows
private theorem box27924_9_gram30_run0_eq : (box27924_9_gram29_left.bind (run row27924Orientation.signs 7 0x917332709230a793978370313270)) = box27924_9_gram30_run0 := by decide +kernel

private theorem box27924_9_gram30_run : box27924_9_gram29_left.bind (run row27924Orientation.signs 7 0x917332709230a793978370313270) = box27924_9_gram30_run0 :=
  box27924_9_gram30_run0_eq

private def box27924_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram30_run0 0 0 1 7 (-79558858047833) false).map Grid.toRows)
private def box27924_9_gram30_left : Option (Grid 12) := box27924_9_gram30_leftRows.map Grid.ofRows
private theorem box27924_9_gram30_left_eq : splitChild? row27924Orientation.signs box27924_9_gram30_run0 0 0 1 7 (-79558858047833) false = box27924_9_gram30_left := by decide +kernel

private def box27924_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram30_run0 0 0 1 7 (-79558858047833) true).map Grid.toRows)
private def box27924_9_gram30_right : Option (Grid 12) := box27924_9_gram30_rightRows.map Grid.ofRows
private theorem box27924_9_gram30_right_eq : splitChild? row27924Orientation.signs box27924_9_gram30_run0 0 0 1 7 (-79558858047833) true = box27924_9_gram30_right := by decide +kernel

private def box27924_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram30_left.bind (run row27924Orientation.signs 32 0xa72121a02190a270a740a72021a9a2b6a094a174a793927391739073ba53a253a072a3529471a741974194a0a190a540a2b6a793b273ba53b753a072a352a091a540b397a2b6ba84a574a174a793b873b273b753a072a352b451b397a2b6b475ba84b873b273b1739173b753a253a091b451b397b475a084a574a7935273b173b753a78197815341a041504140313270b397b175a384a1849173817380735073b75397815471537143717031))).map Grid.toRows)
private def box27924_9_gram31_run0 : Option (Grid 12) := box27924_9_gram31_run0Rows.map Grid.ofRows
private theorem box27924_9_gram31_run0_eq : (box27924_9_gram30_left.bind (run row27924Orientation.signs 32 0xa72121a02190a270a740a72021a9a2b6a094a174a793927391739073ba53a253a072a3529471a741974194a0a190a540a2b6a793b273ba53b753a072a352a091a540b397a2b6ba84a574a174a793b873b273b753a072a352b451b397a2b6b475ba84b873b273b1739173b753a253a091b451b397b475a084a574a7935273b173b753a78197815341a041504140313270b397b175a384a1849173817380735073b75397815471537143717031)) = box27924_9_gram31_run0 := by decide +kernel

private def box27924_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram31_run0.bind (run row27924Orientation.signs 32 0xa72121a02190a270a740a72021a9a2b6a094a174a793927391739073ba53a253a072a3529471a741974194a0a190a540a2b6a793b273ba53b753a072a352a091a540b397a2b6ba84a574a174a793b873b273b753a072a352b451b397a2b6b475ba84b873b273b1739173b753))).map Grid.toRows)
private def box27924_9_gram31_run32 : Option (Grid 12) := box27924_9_gram31_run32Rows.map Grid.ofRows
private theorem box27924_9_gram31_run32_eq : (box27924_9_gram31_run0.bind (run row27924Orientation.signs 32 0xa72121a02190a270a740a72021a9a2b6a094a174a793927391739073ba53a253a072a3529471a741974194a0a190a540a2b6a793b273ba53b753a072a352a091a540b397a2b6ba84a574a174a793b873b273b753a072a352b451b397a2b6b475ba84b873b273b1739173b753)) = box27924_9_gram31_run32 := by decide +kernel

private def box27924_9_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram31_run32.bind (run row27924Orientation.signs 22 0xa72121a02190a270a740a72021a9a2b6a094a174a793927391739073ba53a253a072a3529471a741974194a0))).map Grid.toRows)
private def box27924_9_gram31_run64 : Option (Grid 12) := box27924_9_gram31_run64Rows.map Grid.ofRows
private theorem box27924_9_gram31_run64_eq : (box27924_9_gram31_run32.bind (run row27924Orientation.signs 22 0xa72121a02190a270a740a72021a9a2b6a094a174a793927391739073ba53a253a072a3529471a741974194a0)) = box27924_9_gram31_run64 := by decide +kernel

private theorem box27924_9_gram31_run : box27924_9_gram30_left.bind (run row27924Orientation.signs 86 0xa72121a02190a270a740a72021a9a2b6a094a174a793927391739073ba53a253a072a3529471a741974194a0a190a540a2b6a793b273ba53b753a072a352a091a540b397a2b6ba84a574a174a793b873b273b753a072a352b451b397a2b6b475ba84b873b273b1739173b753a253a091b451b397b475a084a574a7935273b173b753a78197815341a041504140313270b397b175a384a1849173817380735073b75397815471537143717031) = box27924_9_gram31_run64 :=
  run_from_eq row27924Orientation.signs 32 54 0xa72121a02190a270a740a72021a9a2b6a094a174a793927391739073ba53a253a072a3529471a741974194a0a190a540a2b6a793b273ba53b753a072a352a091a540b397a2b6ba84a574a174a793b873b273b753a072a352b451b397a2b6b475ba84b873b273b1739173b753a253a091b451b397b475a084a574a7935273b173b753a78197815341a041504140313270b397b175a384a1849173817380735073b75397815471537143717031 box27924_9_gram31_run0_eq (run_from_eq row27924Orientation.signs 32 22 0xa72121a02190a270a740a72021a9a2b6a094a174a793927391739073ba53a253a072a3529471a741974194a0a190a540a2b6a793b273ba53b753a072a352a091a540b397a2b6ba84a574a174a793b873b273b753a072a352b451b397a2b6b475ba84b873b273b1739173b753 box27924_9_gram31_run32_eq (box27924_9_gram31_run64_eq))

def box27924_9_gram31 : Tree 12 := .close 86 0xa72121a02190a270a740a72021a9a2b6a094a174a793927391739073ba53a253a072a3529471a741974194a0a190a540a2b6a793b273ba53b753a072a352a091a540b397a2b6ba84a574a174a793b873b273b753a072a352b451b397a2b6b475ba84b873b273b1739173b753a253a091b451b397b475a084a574a7935273b173b753a78197815341a041504140313270b397b175a384a1849173817380735073b75397815471537143717031
private theorem box27924_9_gram31_checked : box27924_9_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram31_run (by decide +kernel)

private def box27924_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram30_right.bind (run row27924Orientation.signs 32 0x21a0a12021a9a2b6a174a793b2739273ba53b753a253a072a352a540b397a2b6ba84a574a793b873b273b753a253a352a052a0919781b897b397a2b6b475ba84a184a084a574a793b873b273527391732173b753a253a791978184715341a041504140313270b897b397b475a384a57452739173817380735073b753a78197815471537143717031))).map Grid.toRows)
private def box27924_9_gram32_run0 : Option (Grid 12) := box27924_9_gram32_run0Rows.map Grid.ofRows
private theorem box27924_9_gram32_run0_eq : (box27924_9_gram30_right.bind (run row27924Orientation.signs 32 0x21a0a12021a9a2b6a174a793b2739273ba53b753a253a072a352a540b397a2b6ba84a574a793b873b273b753a253a352a052a0919781b897b397a2b6b475ba84a184a084a574a793b873b273527391732173b753a253a791978184715341a041504140313270b897b397b475a384a57452739173817380735073b753a78197815471537143717031)) = box27924_9_gram32_run0 := by decide +kernel

private def box27924_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram32_run0.bind (run row27924Orientation.signs 32 0x21a0a12021a9a2b6a174a793b2739273ba53b753a253a072a352a540b397a2b6ba84a574a793b873b273b753a253a352a052a0919781b897b397a2b6b475ba84a184a084a574a793))).map Grid.toRows)
private def box27924_9_gram32_run32 : Option (Grid 12) := box27924_9_gram32_run32Rows.map Grid.ofRows
private theorem box27924_9_gram32_run32_eq : (box27924_9_gram32_run0.bind (run row27924Orientation.signs 32 0x21a0a12021a9a2b6a174a793b2739273ba53b753a253a072a352a540b397a2b6ba84a574a793b873b273b753a253a352a052a0919781b897b397a2b6b475ba84a184a084a574a793)) = box27924_9_gram32_run32 := by decide +kernel

private def box27924_9_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram32_run32.bind (run row27924Orientation.signs 4 0x21a0a12021a9a2b6))).map Grid.toRows)
private def box27924_9_gram32_run64 : Option (Grid 12) := box27924_9_gram32_run64Rows.map Grid.ofRows
private theorem box27924_9_gram32_run64_eq : (box27924_9_gram32_run32.bind (run row27924Orientation.signs 4 0x21a0a12021a9a2b6)) = box27924_9_gram32_run64 := by decide +kernel

private theorem box27924_9_gram32_run : box27924_9_gram30_right.bind (run row27924Orientation.signs 68 0x21a0a12021a9a2b6a174a793b2739273ba53b753a253a072a352a540b397a2b6ba84a574a793b873b273b753a253a352a052a0919781b897b397a2b6b475ba84a184a084a574a793b873b273527391732173b753a253a791978184715341a041504140313270b897b397b475a384a57452739173817380735073b753a78197815471537143717031) = box27924_9_gram32_run64 :=
  run_from_eq row27924Orientation.signs 32 36 0x21a0a12021a9a2b6a174a793b2739273ba53b753a253a072a352a540b397a2b6ba84a574a793b873b273b753a253a352a052a0919781b897b397a2b6b475ba84a184a084a574a793b873b273527391732173b753a253a791978184715341a041504140313270b897b397b475a384a57452739173817380735073b753a78197815471537143717031 box27924_9_gram32_run0_eq (run_from_eq row27924Orientation.signs 32 4 0x21a0a12021a9a2b6a174a793b2739273ba53b753a253a072a352a540b397a2b6ba84a574a793b873b273b753a253a352a052a0919781b897b397a2b6b475ba84a184a084a574a793 box27924_9_gram32_run32_eq (box27924_9_gram32_run64_eq))

def box27924_9_gram32 : Tree 12 := .close 68 0x21a0a12021a9a2b6a174a793b2739273ba53b753a253a072a352a540b397a2b6ba84a574a793b873b273b753a253a352a052a0919781b897b397a2b6b475ba84a184a084a574a793b873b273527391732173b753a253a791978184715341a041504140313270b897b397b475a384a57452739173817380735073b753a78197815471537143717031
private theorem box27924_9_gram32_checked : box27924_9_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram32_run (by decide +kernel)

def box27924_9_gram30 : Tree 12 := .split 7 0x917332709230a793978370313270 1 7 (-79558858047833) box27924_9_gram31 box27924_9_gram32
private theorem box27924_9_gram30_checked : box27924_9_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram30_run box27924_9_gram30_left_eq box27924_9_gram30_right_eq box27924_9_gram31_checked box27924_9_gram32_checked

private def box27924_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram29_right.bind (run row27924Orientation.signs 9 0xb397b7535341b89792879783827343713270))).map Grid.toRows)
private def box27924_9_gram33_run0 : Option (Grid 12) := box27924_9_gram33_run0Rows.map Grid.ofRows
private theorem box27924_9_gram33_run0_eq : (box27924_9_gram29_right.bind (run row27924Orientation.signs 9 0xb397b7535341b89792879783827343713270)) = box27924_9_gram33_run0 := by decide +kernel

private theorem box27924_9_gram33_run : box27924_9_gram29_right.bind (run row27924Orientation.signs 9 0xb397b7535341b89792879783827343713270) = box27924_9_gram33_run0 :=
  box27924_9_gram33_run0_eq

private def box27924_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram33_run0 0 0 1 7 (-79558858047833) false).map Grid.toRows)
private def box27924_9_gram33_left : Option (Grid 12) := box27924_9_gram33_leftRows.map Grid.ofRows
private theorem box27924_9_gram33_left_eq : splitChild? row27924Orientation.signs box27924_9_gram33_run0 0 0 1 7 (-79558858047833) false = box27924_9_gram33_left := by decide +kernel

private def box27924_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram33_run0 0 0 1 7 (-79558858047833) true).map Grid.toRows)
private def box27924_9_gram33_right : Option (Grid 12) := box27924_9_gram33_rightRows.map Grid.ofRows
private theorem box27924_9_gram33_right_eq : splitChild? row27924Orientation.signs box27924_9_gram33_run0 0 0 1 7 (-79558858047833) true = box27924_9_gram33_right := by decide +kernel

private def box27924_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram33_left.bind (run row27924Orientation.signs 32 0x7321321021a9a2b6a174a793b273ba53b753a352a281b397a2b6a574b273ba53b753a352a791b397a784a574a1749273827352732173b753a791847153413270a18491738173547143717031))).map Grid.toRows)
private def box27924_9_gram34_run0 : Option (Grid 12) := box27924_9_gram34_run0Rows.map Grid.ofRows
private theorem box27924_9_gram34_run0_eq : (box27924_9_gram33_left.bind (run row27924Orientation.signs 32 0x7321321021a9a2b6a174a793b273ba53b753a352a281b397a2b6a574b273ba53b753a352a791b397a784a574a1749273827352732173b753a791847153413270a18491738173547143717031)) = box27924_9_gram34_run0 := by decide +kernel

private def box27924_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram34_run0.bind (run row27924Orientation.signs 6 0x7321321021a9a2b6a174a793))).map Grid.toRows)
private def box27924_9_gram34_run32 : Option (Grid 12) := box27924_9_gram34_run32Rows.map Grid.ofRows
private theorem box27924_9_gram34_run32_eq : (box27924_9_gram34_run0.bind (run row27924Orientation.signs 6 0x7321321021a9a2b6a174a793)) = box27924_9_gram34_run32 := by decide +kernel

private theorem box27924_9_gram34_run : box27924_9_gram33_left.bind (run row27924Orientation.signs 38 0x7321321021a9a2b6a174a793b273ba53b753a352a281b397a2b6a574b273ba53b753a352a791b397a784a574a1749273827352732173b753a791847153413270a18491738173547143717031) = box27924_9_gram34_run32 :=
  run_from_eq row27924Orientation.signs 32 6 0x7321321021a9a2b6a174a793b273ba53b753a352a281b397a2b6a574b273ba53b753a352a791b397a784a574a1749273827352732173b753a791847153413270a18491738173547143717031 box27924_9_gram34_run0_eq (box27924_9_gram34_run32_eq)

def box27924_9_gram34 : Tree 12 := .close 38 0x7321321021a9a2b6a174a793b273ba53b753a352a281b397a2b6a574b273ba53b753a352a791b397a784a574a1749273827352732173b753a791847153413270a18491738173547143717031
private theorem box27924_9_gram34_checked : box27924_9_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram34_run (by decide +kernel)

private def box27924_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram33_right.bind (run row27924Orientation.signs 32 0x92a1a291921021a9a2b6a174a793b273ba53b753a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397b475a574a1749273827352732173b753a79153413270b397a1849083917381738073b753547143717031))).map Grid.toRows)
private def box27924_9_gram35_run0 : Option (Grid 12) := box27924_9_gram35_run0Rows.map Grid.ofRows
private theorem box27924_9_gram35_run0_eq : (box27924_9_gram33_right.bind (run row27924Orientation.signs 32 0x92a1a291921021a9a2b6a174a793b273ba53b753a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397b475a574a1749273827352732173b753a79153413270b397a1849083917381738073b753547143717031)) = box27924_9_gram35_run0 := by decide +kernel

private def box27924_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram35_run0.bind (run row27924Orientation.signs 13 0x92a1a291921021a9a2b6a174a793b273ba53b753a352b397a2b6))).map Grid.toRows)
private def box27924_9_gram35_run32 : Option (Grid 12) := box27924_9_gram35_run32Rows.map Grid.ofRows
private theorem box27924_9_gram35_run32_eq : (box27924_9_gram35_run0.bind (run row27924Orientation.signs 13 0x92a1a291921021a9a2b6a174a793b273ba53b753a352b397a2b6)) = box27924_9_gram35_run32 := by decide +kernel

private theorem box27924_9_gram35_run : box27924_9_gram33_right.bind (run row27924Orientation.signs 45 0x92a1a291921021a9a2b6a174a793b273ba53b753a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397b475a574a1749273827352732173b753a79153413270b397a1849083917381738073b753547143717031) = box27924_9_gram35_run32 :=
  run_from_eq row27924Orientation.signs 32 13 0x92a1a291921021a9a2b6a174a793b273ba53b753a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397b475a574a1749273827352732173b753a79153413270b397a1849083917381738073b753547143717031 box27924_9_gram35_run0_eq (box27924_9_gram35_run32_eq)

def box27924_9_gram35 : Tree 12 := .close 45 0x92a1a291921021a9a2b6a174a793b273ba53b753a352b397a2b6ba84a574a793b873b273ba53b753a352a791a281b397b475a574a1749273827352732173b753a79153413270b397a1849083917381738073b753547143717031
private theorem box27924_9_gram35_checked : box27924_9_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram35_run (by decide +kernel)

def box27924_9_gram33 : Tree 12 := .split 9 0xb397b7535341b89792879783827343713270 1 7 (-79558858047833) box27924_9_gram34 box27924_9_gram35
private theorem box27924_9_gram33_checked : box27924_9_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box27924_9_gram33_run box27924_9_gram33_left_eq box27924_9_gram33_right_eq box27924_9_gram34_checked box27924_9_gram35_checked

def box27924_9_gram29 : Tree 12 := .split 6 0x91b3b173b753437554717031 3 7 (42414787040598) box27924_9_gram30 box27924_9_gram33
private theorem box27924_9_gram29_checked : box27924_9_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_9_gram29_run box27924_9_gram29_left_eq box27924_9_gram29_right_eq box27924_9_gram30_checked box27924_9_gram33_checked

def box27924_9_gram17 : Tree 12 := .split 0 0x0 1 7 (-90807148285016) box27924_9_gram18 box27924_9_gram29
theorem box27924_9_gram17_checked : box27924_9_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram17_run box27924_9_gram17_left_eq box27924_9_gram17_right_eq box27924_9_gram18_checked box27924_9_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
