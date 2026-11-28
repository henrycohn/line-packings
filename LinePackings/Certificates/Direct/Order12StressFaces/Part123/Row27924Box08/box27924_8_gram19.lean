module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.Bounds

/-! # Gram checks for row 27924 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27924_8_gram19_run : box27924_8_gram18_left.bind (run row27924Orientation.signs 0 0x0) = box27924_8_gram18_left :=
  run_from_zero row27924Orientation.signs 0 box27924_8_gram18_left

private def box27924_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram18_left 0 0 1 7 (-90767060850871) false).map Grid.toRows)
private def box27924_8_gram19_left : Option (Grid 12) := box27924_8_gram19_leftRows.map Grid.ofRows
private theorem box27924_8_gram19_left_eq : splitChild? row27924Orientation.signs box27924_8_gram18_left 0 0 1 7 (-90767060850871) false = box27924_8_gram19_left := by decide +kernel

private def box27924_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram18_left 0 0 1 7 (-90767060850871) true).map Grid.toRows)
private def box27924_8_gram19_right : Option (Grid 12) := box27924_8_gram19_rightRows.map Grid.ofRows
private theorem box27924_8_gram19_right_eq : splitChild? row27924Orientation.signs box27924_8_gram18_left 0 0 1 7 (-90767060850871) true = box27924_8_gram19_right := by decide +kernel

private def box27924_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram19_left.bind (run row27924Orientation.signs 3 0x437554718271))).map Grid.toRows)
private def box27924_8_gram20_run0 : Option (Grid 12) := box27924_8_gram20_run0Rows.map Grid.ofRows
private theorem box27924_8_gram20_run0_eq : (box27924_8_gram19_left.bind (run row27924Orientation.signs 3 0x437554718271)) = box27924_8_gram20_run0 := by decide +kernel

private theorem box27924_8_gram20_run : box27924_8_gram19_left.bind (run row27924Orientation.signs 3 0x437554718271) = box27924_8_gram20_run0 :=
  box27924_8_gram20_run0_eq

private def box27924_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram20_run0 0 0 3 7 (41458831926301) false).map Grid.toRows)
private def box27924_8_gram20_left : Option (Grid 12) := box27924_8_gram20_leftRows.map Grid.ofRows
private theorem box27924_8_gram20_left_eq : splitChild? row27924Orientation.signs box27924_8_gram20_run0 0 0 3 7 (41458831926301) false = box27924_8_gram20_left := by decide +kernel

private def box27924_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram20_run0 0 0 3 7 (41458831926301) true).map Grid.toRows)
private def box27924_8_gram20_right : Option (Grid 12) := box27924_8_gram20_rightRows.map Grid.ofRows
private theorem box27924_8_gram20_right_eq : splitChild? row27924Orientation.signs box27924_8_gram20_run0 0 0 3 7 (41458831926301) true = box27924_8_gram20_right := by decide +kernel

private def box27924_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram20_left.bind (run row27924Orientation.signs 7 0x9230327091b39783b173b7537031))).map Grid.toRows)
private def box27924_8_gram21_run0 : Option (Grid 12) := box27924_8_gram21_run0Rows.map Grid.ofRows
private theorem box27924_8_gram21_run0_eq : (box27924_8_gram20_left.bind (run row27924Orientation.signs 7 0x9230327091b39783b173b7537031)) = box27924_8_gram21_run0 := by decide +kernel

private theorem box27924_8_gram21_run : box27924_8_gram20_left.bind (run row27924Orientation.signs 7 0x9230327091b39783b173b7537031) = box27924_8_gram21_run0 :=
  box27924_8_gram21_run0_eq

private def box27924_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram21_run0 0 0 1 7 (-102189731926334) false).map Grid.toRows)
private def box27924_8_gram21_left : Option (Grid 12) := box27924_8_gram21_leftRows.map Grid.ofRows
private theorem box27924_8_gram21_left_eq : splitChild? row27924Orientation.signs box27924_8_gram21_run0 0 0 1 7 (-102189731926334) false = box27924_8_gram21_left := by decide +kernel

private def box27924_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram21_run0 0 0 1 7 (-102189731926334) true).map Grid.toRows)
private def box27924_8_gram21_right : Option (Grid 12) := box27924_8_gram21_rightRows.map Grid.ofRows
private theorem box27924_8_gram21_right_eq : splitChild? row27924Orientation.signs box27924_8_gram21_run0 0 0 1 7 (-102189731926334) true = box27924_8_gram21_right := by decide +kernel

private def box27924_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram21_left.bind (run row27924Orientation.signs 9 0xb451b475b175b7535341a384547143717031))).map Grid.toRows)
private def box27924_8_gram22_run0 : Option (Grid 12) := box27924_8_gram22_run0Rows.map Grid.ofRows
private theorem box27924_8_gram22_run0_eq : (box27924_8_gram21_left.bind (run row27924Orientation.signs 9 0xb451b475b175b7535341a384547143717031)) = box27924_8_gram22_run0 := by decide +kernel

private theorem box27924_8_gram22_run : box27924_8_gram21_left.bind (run row27924Orientation.signs 9 0xb451b475b175b7535341a384547143717031) = box27924_8_gram22_run0 :=
  box27924_8_gram22_run0_eq

private def box27924_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram22_run0 0 0 3 7 (31844933162196) false).map Grid.toRows)
private def box27924_8_gram22_left : Option (Grid 12) := box27924_8_gram22_leftRows.map Grid.ofRows
private theorem box27924_8_gram22_left_eq : splitChild? row27924Orientation.signs box27924_8_gram22_run0 0 0 3 7 (31844933162196) false = box27924_8_gram22_left := by decide +kernel

private def box27924_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram22_run0 0 0 3 7 (31844933162196) true).map Grid.toRows)
private def box27924_8_gram22_right : Option (Grid 12) := box27924_8_gram22_rightRows.map Grid.ofRows
private theorem box27924_8_gram22_right_eq : splitChild? row27924Orientation.signs box27924_8_gram22_run0 0 0 3 7 (31844933162196) true = box27924_8_gram22_right := by decide +kernel

private def box27924_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram22_left.bind (run row27924Orientation.signs 15 0x7231321021a8a2b6ba84a184b8738473b273827381732173b75343713270))).map Grid.toRows)
private def box27924_8_gram23_run0 : Option (Grid 12) := box27924_8_gram23_run0Rows.map Grid.ofRows
private theorem box27924_8_gram23_run0_eq : (box27924_8_gram22_left.bind (run row27924Orientation.signs 15 0x7231321021a8a2b6ba84a184b8738473b273827381732173b75343713270)) = box27924_8_gram23_run0 := by decide +kernel

private theorem box27924_8_gram23_run : box27924_8_gram22_left.bind (run row27924Orientation.signs 15 0x7231321021a8a2b6ba84a184b8738473b273827381732173b75343713270) = box27924_8_gram23_run0 :=
  box27924_8_gram23_run0_eq

def box27924_8_gram23 : Tree 12 := .close 15 0x7231321021a8a2b6ba84a184b8738473b273827381732173b75343713270
private theorem box27924_8_gram23_checked : box27924_8_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram23_run (by decide +kernel)

private def box27924_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram22_right.bind (run row27924Orientation.signs 14 0x521021a8a2b6ba84a184b873b273827381735073ba43437170313270))).map Grid.toRows)
private def box27924_8_gram24_run0 : Option (Grid 12) := box27924_8_gram24_run0Rows.map Grid.ofRows
private theorem box27924_8_gram24_run0_eq : (box27924_8_gram22_right.bind (run row27924Orientation.signs 14 0x521021a8a2b6ba84a184b873b273827381735073ba43437170313270)) = box27924_8_gram24_run0 := by decide +kernel

private theorem box27924_8_gram24_run : box27924_8_gram22_right.bind (run row27924Orientation.signs 14 0x521021a8a2b6ba84a184b873b273827381735073ba43437170313270) = box27924_8_gram24_run0 :=
  box27924_8_gram24_run0_eq

def box27924_8_gram24 : Tree 12 := .close 14 0x521021a8a2b6ba84a184b873b273827381735073ba43437170313270
private theorem box27924_8_gram24_checked : box27924_8_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram24_run (by decide +kernel)

def box27924_8_gram22 : Tree 12 := .split 9 0xb451b475b175b7535341a384547143717031 3 7 (31844933162196) box27924_8_gram23 box27924_8_gram24
private theorem box27924_8_gram22_checked : box27924_8_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram22_run box27924_8_gram22_left_eq box27924_8_gram22_right_eq box27924_8_gram23_checked box27924_8_gram24_checked

private def box27924_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram21_right.bind (run row27924Orientation.signs 13 0xb397b475b175b75397815341a384a5749173a781547143717031))).map Grid.toRows)
private def box27924_8_gram25_run0 : Option (Grid 12) := box27924_8_gram25_run0Rows.map Grid.ofRows
private theorem box27924_8_gram25_run0_eq : (box27924_8_gram21_right.bind (run row27924Orientation.signs 13 0xb397b475b175b75397815341a384a5749173a781547143717031)) = box27924_8_gram25_run0 := by decide +kernel

private theorem box27924_8_gram25_run : box27924_8_gram21_right.bind (run row27924Orientation.signs 13 0xb397b475b175b75397815341a384a5749173a781547143717031) = box27924_8_gram25_run0 :=
  box27924_8_gram25_run0_eq

private def box27924_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram25_run0 0 0 3 7 (31844933162196) false).map Grid.toRows)
private def box27924_8_gram25_left : Option (Grid 12) := box27924_8_gram25_leftRows.map Grid.ofRows
private theorem box27924_8_gram25_left_eq : splitChild? row27924Orientation.signs box27924_8_gram25_run0 0 0 3 7 (31844933162196) false = box27924_8_gram25_left := by decide +kernel

private def box27924_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram25_run0 0 0 3 7 (31844933162196) true).map Grid.toRows)
private def box27924_8_gram25_right : Option (Grid 12) := box27924_8_gram25_rightRows.map Grid.ofRows
private theorem box27924_8_gram25_right_eq : splitChild? row27924Orientation.signs box27924_8_gram25_run0 0 0 3 7 (31844933162196) true = box27924_8_gram25_right := by decide +kernel

private def box27924_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram25_left.bind (run row27924Orientation.signs 17 0x521021a9a2b6ba84a184b8738473b273927391735073b753a2534371b45170313270))).map Grid.toRows)
private def box27924_8_gram26_run0 : Option (Grid 12) := box27924_8_gram26_run0Rows.map Grid.ofRows
private theorem box27924_8_gram26_run0_eq : (box27924_8_gram25_left.bind (run row27924Orientation.signs 17 0x521021a9a2b6ba84a184b8738473b273927391735073b753a2534371b45170313270)) = box27924_8_gram26_run0 := by decide +kernel

private theorem box27924_8_gram26_run : box27924_8_gram25_left.bind (run row27924Orientation.signs 17 0x521021a9a2b6ba84a184b8738473b273927391735073b753a2534371b45170313270) = box27924_8_gram26_run0 :=
  box27924_8_gram26_run0_eq

def box27924_8_gram26 : Tree 12 := .close 17 0x521021a9a2b6ba84a184b8738473b273927391735073b753a2534371b45170313270
private theorem box27924_8_gram26_checked : box27924_8_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram26_run (by decide +kernel)

private def box27924_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram25_right.bind (run row27924Orientation.signs 16 0x7321321021a8a2b6ba84a184b873b273827381732173b753ba434371b4513270))).map Grid.toRows)
private def box27924_8_gram27_run0 : Option (Grid 12) := box27924_8_gram27_run0Rows.map Grid.ofRows
private theorem box27924_8_gram27_run0_eq : (box27924_8_gram25_right.bind (run row27924Orientation.signs 16 0x7321321021a8a2b6ba84a184b873b273827381732173b753ba434371b4513270)) = box27924_8_gram27_run0 := by decide +kernel

private theorem box27924_8_gram27_run : box27924_8_gram25_right.bind (run row27924Orientation.signs 16 0x7321321021a8a2b6ba84a184b873b273827381732173b753ba434371b4513270) = box27924_8_gram27_run0 :=
  box27924_8_gram27_run0_eq

def box27924_8_gram27 : Tree 12 := .close 16 0x7321321021a8a2b6ba84a184b873b273827381732173b753ba434371b4513270
private theorem box27924_8_gram27_checked : box27924_8_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram27_run (by decide +kernel)

def box27924_8_gram25 : Tree 12 := .split 13 0xb397b475b175b75397815341a384a5749173a781547143717031 3 7 (31844933162196) box27924_8_gram26 box27924_8_gram27
private theorem box27924_8_gram25_checked : box27924_8_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box27924_8_gram25_run box27924_8_gram25_left_eq box27924_8_gram25_right_eq box27924_8_gram26_checked box27924_8_gram27_checked

def box27924_8_gram21 : Tree 12 := .split 7 0x9230327091b39783b173b7537031 1 7 (-102189731926334) box27924_8_gram22 box27924_8_gram25
private theorem box27924_8_gram21_checked : box27924_8_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram21_run box27924_8_gram21_left_eq box27924_8_gram21_right_eq box27924_8_gram22_checked box27924_8_gram25_checked

private def box27924_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram20_right.bind (run row27924Orientation.signs 30 0xb397b4752173b7533210b3972173b7533210b3972173b7533210b3972173b75332108597b397957391732173b753915353413210b897978321734371))).map Grid.toRows)
private def box27924_8_gram28_run0 : Option (Grid 12) := box27924_8_gram28_run0Rows.map Grid.ofRows
private theorem box27924_8_gram28_run0_eq : (box27924_8_gram20_right.bind (run row27924Orientation.signs 30 0xb397b4752173b7533210b3972173b7533210b3972173b7533210b3972173b75332108597b397957391732173b753915353413210b897978321734371)) = box27924_8_gram28_run0 := by decide +kernel

private theorem box27924_8_gram28_run : box27924_8_gram20_right.bind (run row27924Orientation.signs 30 0xb397b4752173b7533210b3972173b7533210b3972173b7533210b3972173b75332108597b397957391732173b753915353413210b897978321734371) = box27924_8_gram28_run0 :=
  box27924_8_gram28_run0_eq

private def box27924_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram28_run0 0 0 1 7 (-102189731926334) false).map Grid.toRows)
private def box27924_8_gram28_left : Option (Grid 12) := box27924_8_gram28_leftRows.map Grid.ofRows
private theorem box27924_8_gram28_left_eq : splitChild? row27924Orientation.signs box27924_8_gram28_run0 0 0 1 7 (-102189731926334) false = box27924_8_gram28_left := by decide +kernel

private def box27924_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram28_run0 0 0 1 7 (-102189731926334) true).map Grid.toRows)
private def box27924_8_gram28_right : Option (Grid 12) := box27924_8_gram28_rightRows.map Grid.ofRows
private theorem box27924_8_gram28_right_eq : splitChild? row27924Orientation.signs box27924_8_gram28_run0 0 0 1 7 (-102189731926334) true = box27924_8_gram28_right := by decide +kernel

private def box27924_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram28_left.bind (run row27924Orientation.signs 32 0xb2a6ba84b873b273b753a2818471b4512130321021a9b397a2b6b475b175a174b273927382738173ba53b753ba43a352a79121303210b3975287a2b68175a584a574a1748573b2738273b753ba43a7919281b451854153413270923021303210b397b175a17491732173b753b453a791547143718271327170313210))).map Grid.toRows)
private def box27924_8_gram29_run0 : Option (Grid 12) := box27924_8_gram29_run0Rows.map Grid.ofRows
private theorem box27924_8_gram29_run0_eq : (box27924_8_gram28_left.bind (run row27924Orientation.signs 32 0xb2a6ba84b873b273b753a2818471b4512130321021a9b397a2b6b475b175a174b273927382738173ba53b753ba43a352a79121303210b3975287a2b68175a584a574a1748573b2738273b753ba43a7919281b451854153413270923021303210b397b175a17491732173b753b453a791547143718271327170313210)) = box27924_8_gram29_run0 := by decide +kernel

private def box27924_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram29_run0.bind (run row27924Orientation.signs 30 0xb2a6ba84b873b273b753a2818471b4512130321021a9b397a2b6b475b175a174b273927382738173ba53b753ba43a352a79121303210b3975287a2b6))).map Grid.toRows)
private def box27924_8_gram29_run32 : Option (Grid 12) := box27924_8_gram29_run32Rows.map Grid.ofRows
private theorem box27924_8_gram29_run32_eq : (box27924_8_gram29_run0.bind (run row27924Orientation.signs 30 0xb2a6ba84b873b273b753a2818471b4512130321021a9b397a2b6b475b175a174b273927382738173ba53b753ba43a352a79121303210b3975287a2b6)) = box27924_8_gram29_run32 := by decide +kernel

private theorem box27924_8_gram29_run : box27924_8_gram28_left.bind (run row27924Orientation.signs 62 0xb2a6ba84b873b273b753a2818471b4512130321021a9b397a2b6b475b175a174b273927382738173ba53b753ba43a352a79121303210b3975287a2b68175a584a574a1748573b2738273b753ba43a7919281b451854153413270923021303210b397b175a17491732173b753b453a791547143718271327170313210) = box27924_8_gram29_run32 :=
  run_from_eq row27924Orientation.signs 32 30 0xb2a6ba84b873b273b753a2818471b4512130321021a9b397a2b6b475b175a174b273927382738173ba53b753ba43a352a79121303210b3975287a2b68175a584a574a1748573b2738273b753ba43a7919281b451854153413270923021303210b397b175a17491732173b753b453a791547143718271327170313210 box27924_8_gram29_run0_eq (box27924_8_gram29_run32_eq)

def box27924_8_gram29 : Tree 12 := .close 62 0xb2a6ba84b873b273b753a2818471b4512130321021a9b397a2b6b475b175a174b273927382738173ba53b753ba43a352a79121303210b3975287a2b68175a584a574a1748573b2738273b753ba43a7919281b451854153413270923021303210b397b175a17491732173b753b453a791547143718271327170313210
private theorem box27924_8_gram29_checked : box27924_8_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram29_run (by decide +kernel)

private def box27924_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram28_right.bind (run row27924Orientation.signs 27 0x21a8a2b6ba84a174b873b273b753ba43a791b451b397b475b175a17482732173b753a791847153413270a18491738173547143717031))).map Grid.toRows)
private def box27924_8_gram30_run0 : Option (Grid 12) := box27924_8_gram30_run0Rows.map Grid.ofRows
private theorem box27924_8_gram30_run0_eq : (box27924_8_gram28_right.bind (run row27924Orientation.signs 27 0x21a8a2b6ba84a174b873b273b753ba43a791b451b397b475b175a17482732173b753a791847153413270a18491738173547143717031)) = box27924_8_gram30_run0 := by decide +kernel

private theorem box27924_8_gram30_run : box27924_8_gram28_right.bind (run row27924Orientation.signs 27 0x21a8a2b6ba84a174b873b273b753ba43a791b451b397b475b175a17482732173b753a791847153413270a18491738173547143717031) = box27924_8_gram30_run0 :=
  box27924_8_gram30_run0_eq

def box27924_8_gram30 : Tree 12 := .close 27 0x21a8a2b6ba84a174b873b273b753ba43a791b451b397b475b175a17482732173b753a791847153413270a18491738173547143717031
private theorem box27924_8_gram30_checked : box27924_8_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram30_run (by decide +kernel)

def box27924_8_gram28 : Tree 12 := .split 30 0xb397b4752173b7533210b3972173b7533210b3972173b7533210b3972173b75332108597b397957391732173b753915353413210b897978321734371 1 7 (-102189731926334) box27924_8_gram29 box27924_8_gram30
private theorem box27924_8_gram28_checked : box27924_8_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27924_8_gram28_run box27924_8_gram28_left_eq box27924_8_gram28_right_eq box27924_8_gram29_checked box27924_8_gram30_checked

def box27924_8_gram20 : Tree 12 := .split 3 0x437554718271 3 7 (41458831926301) box27924_8_gram21 box27924_8_gram28
private theorem box27924_8_gram20_checked : box27924_8_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram20_run box27924_8_gram20_left_eq box27924_8_gram20_right_eq box27924_8_gram21_checked box27924_8_gram28_checked

private def box27924_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram19_right.bind (run row27924Orientation.signs 8 0x91b3b173b75353414371437554717031))).map Grid.toRows)
private def box27924_8_gram31_run0 : Option (Grid 12) := box27924_8_gram31_run0Rows.map Grid.ofRows
private theorem box27924_8_gram31_run0_eq : (box27924_8_gram19_right.bind (run row27924Orientation.signs 8 0x91b3b173b75353414371437554717031)) = box27924_8_gram31_run0 := by decide +kernel

private theorem box27924_8_gram31_run : box27924_8_gram19_right.bind (run row27924Orientation.signs 8 0x91b3b173b75353414371437554717031) = box27924_8_gram31_run0 :=
  box27924_8_gram31_run0_eq

private def box27924_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram31_run0 0 0 3 7 (41458831926301) false).map Grid.toRows)
private def box27924_8_gram31_left : Option (Grid 12) := box27924_8_gram31_leftRows.map Grid.ofRows
private theorem box27924_8_gram31_left_eq : splitChild? row27924Orientation.signs box27924_8_gram31_run0 0 0 3 7 (41458831926301) false = box27924_8_gram31_left := by decide +kernel

private def box27924_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram31_run0 0 0 3 7 (41458831926301) true).map Grid.toRows)
private def box27924_8_gram31_right : Option (Grid 12) := box27924_8_gram31_rightRows.map Grid.ofRows
private theorem box27924_8_gram31_right_eq : splitChild? row27924Orientation.signs box27924_8_gram31_run0 0 0 3 7 (41458831926301) true = box27924_8_gram31_right := by decide +kernel

private def box27924_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram31_left.bind (run row27924Orientation.signs 18 0xb397b753b397b753b397b753b3979173b753978191739781917385419230978381733270))).map Grid.toRows)
private def box27924_8_gram32_run0 : Option (Grid 12) := box27924_8_gram32_run0Rows.map Grid.ofRows
private theorem box27924_8_gram32_run0_eq : (box27924_8_gram31_left.bind (run row27924Orientation.signs 18 0xb397b753b397b753b397b753b3979173b753978191739781917385419230978381733270)) = box27924_8_gram32_run0 := by decide +kernel

private theorem box27924_8_gram32_run : box27924_8_gram31_left.bind (run row27924Orientation.signs 18 0xb397b753b397b753b397b753b3979173b753978191739781917385419230978381733270) = box27924_8_gram32_run0 :=
  box27924_8_gram32_run0_eq

private def box27924_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram32_run0 0 0 1 7 (-79344389775408) false).map Grid.toRows)
private def box27924_8_gram32_left : Option (Grid 12) := box27924_8_gram32_leftRows.map Grid.ofRows
private theorem box27924_8_gram32_left_eq : splitChild? row27924Orientation.signs box27924_8_gram32_run0 0 0 1 7 (-79344389775408) false = box27924_8_gram32_left := by decide +kernel

private def box27924_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram32_run0 0 0 1 7 (-79344389775408) true).map Grid.toRows)
private def box27924_8_gram32_right : Option (Grid 12) := box27924_8_gram32_rightRows.map Grid.ofRows
private theorem box27924_8_gram32_right_eq : splitChild? row27924Orientation.signs box27924_8_gram32_run0 0 0 1 7 (-79344389775408) true = box27924_8_gram32_right := by decide +kernel

private def box27924_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram32_left.bind (run row27924Orientation.signs 32 0xa092907292a1a291a091a190921021a9a2b6ba84a174a793b873b2739273b753a072a3529781b451b897b397a2b6b475ba84a584a574a793b8738573b2735273b17391732173b753a253a781978185718471b4515341a04140313270b397b475b175a384a184a5749083b173917381738073b753a78197815471537143717031))).map Grid.toRows)
private def box27924_8_gram33_run0 : Option (Grid 12) := box27924_8_gram33_run0Rows.map Grid.ofRows
private theorem box27924_8_gram33_run0_eq : (box27924_8_gram32_left.bind (run row27924Orientation.signs 32 0xa092907292a1a291a091a190921021a9a2b6ba84a174a793b873b2739273b753a072a3529781b451b897b397a2b6b475ba84a584a574a793b8738573b2735273b17391732173b753a253a781978185718471b4515341a04140313270b397b475b175a384a184a5749083b173917381738073b753a78197815471537143717031)) = box27924_8_gram33_run0 := by decide +kernel

private def box27924_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram33_run0.bind (run row27924Orientation.signs 32 0xa092907292a1a291a091a190921021a9a2b6ba84a174a793b873b2739273b753a072a3529781b451b897b397a2b6b475ba84a584a574a793b8738573b2735273))).map Grid.toRows)
private def box27924_8_gram33_run32 : Option (Grid 12) := box27924_8_gram33_run32Rows.map Grid.ofRows
private theorem box27924_8_gram33_run32_eq : (box27924_8_gram33_run0.bind (run row27924Orientation.signs 32 0xa092907292a1a291a091a190921021a9a2b6ba84a174a793b873b2739273b753a072a3529781b451b897b397a2b6b475ba84a584a574a793b8738573b2735273)) = box27924_8_gram33_run32 := by decide +kernel

private theorem box27924_8_gram33_run : box27924_8_gram32_left.bind (run row27924Orientation.signs 64 0xa092907292a1a291a091a190921021a9a2b6ba84a174a793b873b2739273b753a072a3529781b451b897b397a2b6b475ba84a584a574a793b8738573b2735273b17391732173b753a253a781978185718471b4515341a04140313270b397b475b175a384a184a5749083b173917381738073b753a78197815471537143717031) = box27924_8_gram33_run32 :=
  run_from_eq row27924Orientation.signs 32 32 0xa092907292a1a291a091a190921021a9a2b6ba84a174a793b873b2739273b753a072a3529781b451b897b397a2b6b475ba84a584a574a793b8738573b2735273b17391732173b753a253a781978185718471b4515341a04140313270b397b475b175a384a184a5749083b173917381738073b753a78197815471537143717031 box27924_8_gram33_run0_eq (box27924_8_gram33_run32_eq)

def box27924_8_gram33 : Tree 12 := .close 64 0xa092907292a1a291a091a190921021a9a2b6ba84a174a793b873b2739273b753a072a3529781b451b897b397a2b6b475ba84a584a574a793b8738573b2735273b17391732173b753a253a781978185718471b4515341a04140313270b397b475b175a384a184a5749083b173917381738073b753a78197815471537143717031
private theorem box27924_8_gram33_checked : box27924_8_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram33_run (by decide +kernel)

private def box27924_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram32_right.bind (run row27924Orientation.signs 32 0x21a0a250a520a120a21021a9a2b6a174a793b27392732173ba53b753a352a052a0913250b397a2b6ba84a184a574a793b873b2735273b753a253a352a791978184715341a041504140313270b397b475a5749173817390735073b753a79197815471537143717031))).map Grid.toRows)
private def box27924_8_gram34_run0 : Option (Grid 12) := box27924_8_gram34_run0Rows.map Grid.ofRows
private theorem box27924_8_gram34_run0_eq : (box27924_8_gram32_right.bind (run row27924Orientation.signs 32 0x21a0a250a520a120a21021a9a2b6a174a793b27392732173ba53b753a352a052a0913250b397a2b6ba84a184a574a793b873b2735273b753a253a352a791978184715341a041504140313270b397b475a5749173817390735073b753a79197815471537143717031)) = box27924_8_gram34_run0 := by decide +kernel

private def box27924_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram34_run0.bind (run row27924Orientation.signs 20 0x21a0a250a520a120a21021a9a2b6a174a793b27392732173ba53b753a352a052a0913250b397a2b6))).map Grid.toRows)
private def box27924_8_gram34_run32 : Option (Grid 12) := box27924_8_gram34_run32Rows.map Grid.ofRows
private theorem box27924_8_gram34_run32_eq : (box27924_8_gram34_run0.bind (run row27924Orientation.signs 20 0x21a0a250a520a120a21021a9a2b6a174a793b27392732173ba53b753a352a052a0913250b397a2b6)) = box27924_8_gram34_run32 := by decide +kernel

private theorem box27924_8_gram34_run : box27924_8_gram32_right.bind (run row27924Orientation.signs 52 0x21a0a250a520a120a21021a9a2b6a174a793b27392732173ba53b753a352a052a0913250b397a2b6ba84a184a574a793b873b2735273b753a253a352a791978184715341a041504140313270b397b475a5749173817390735073b753a79197815471537143717031) = box27924_8_gram34_run32 :=
  run_from_eq row27924Orientation.signs 32 20 0x21a0a250a520a120a21021a9a2b6a174a793b27392732173ba53b753a352a052a0913250b397a2b6ba84a184a574a793b873b2735273b753a253a352a791978184715341a041504140313270b397b475a5749173817390735073b753a79197815471537143717031 box27924_8_gram34_run0_eq (box27924_8_gram34_run32_eq)

def box27924_8_gram34 : Tree 12 := .close 52 0x21a0a250a520a120a21021a9a2b6a174a793b27392732173ba53b753a352a052a0913250b397a2b6ba84a184a574a793b873b2735273b753a253a352a791978184715341a041504140313270b397b475a5749173817390735073b753a79197815471537143717031
private theorem box27924_8_gram34_checked : box27924_8_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram34_run (by decide +kernel)

def box27924_8_gram32 : Tree 12 := .split 18 0xb397b753b397b753b397b753b3979173b753978191739781917385419230978381733270 1 7 (-79344389775408) box27924_8_gram33 box27924_8_gram34
private theorem box27924_8_gram32_checked : box27924_8_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram32_run box27924_8_gram32_left_eq box27924_8_gram32_right_eq box27924_8_gram33_checked box27924_8_gram34_checked

private def box27924_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram31_right.bind (run row27924Orientation.signs 18 0xb397b753b3979173b75353413270b897b175a1849783928382738173b753437170313270))).map Grid.toRows)
private def box27924_8_gram35_run0 : Option (Grid 12) := box27924_8_gram35_run0Rows.map Grid.ofRows
private theorem box27924_8_gram35_run0_eq : (box27924_8_gram31_right.bind (run row27924Orientation.signs 18 0xb397b753b3979173b75353413270b897b175a1849783928382738173b753437170313270)) = box27924_8_gram35_run0 := by decide +kernel

private theorem box27924_8_gram35_run : box27924_8_gram31_right.bind (run row27924Orientation.signs 18 0xb397b753b3979173b75353413270b897b175a1849783928382738173b753437170313270) = box27924_8_gram35_run0 :=
  box27924_8_gram35_run0_eq

private def box27924_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram35_run0 0 0 1 7 (-79344389775408) false).map Grid.toRows)
private def box27924_8_gram35_left : Option (Grid 12) := box27924_8_gram35_leftRows.map Grid.ofRows
private theorem box27924_8_gram35_left_eq : splitChild? row27924Orientation.signs box27924_8_gram35_run0 0 0 1 7 (-79344389775408) false = box27924_8_gram35_left := by decide +kernel

private def box27924_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram35_run0 0 0 1 7 (-79344389775408) true).map Grid.toRows)
private def box27924_8_gram35_right : Option (Grid 12) := box27924_8_gram35_rightRows.map Grid.ofRows
private theorem box27924_8_gram35_right_eq : splitChild? row27924Orientation.signs box27924_8_gram35_run0 0 0 1 7 (-79344389775408) true = box27924_8_gram35_right := by decide +kernel

private def box27924_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram35_left.bind (run row27924Orientation.signs 32 0x21a9a2b6ba84a174a793b873b273b753a352a281b451b397b197a2b6b475b175a574b2739273827352732173ba53b753a352a791847153413270a574a17491738173a791547143717031))).map Grid.toRows)
private def box27924_8_gram36_run0 : Option (Grid 12) := box27924_8_gram36_run0Rows.map Grid.ofRows
private theorem box27924_8_gram36_run0_eq : (box27924_8_gram35_left.bind (run row27924Orientation.signs 32 0x21a9a2b6ba84a174a793b873b273b753a352a281b451b397b197a2b6b475b175a574b2739273827352732173ba53b753a352a791847153413270a574a17491738173a791547143717031)) = box27924_8_gram36_run0 := by decide +kernel

private def box27924_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram36_run0.bind (run row27924Orientation.signs 5 0x21a9a2b6ba84a174a793))).map Grid.toRows)
private def box27924_8_gram36_run32 : Option (Grid 12) := box27924_8_gram36_run32Rows.map Grid.ofRows
private theorem box27924_8_gram36_run32_eq : (box27924_8_gram36_run0.bind (run row27924Orientation.signs 5 0x21a9a2b6ba84a174a793)) = box27924_8_gram36_run32 := by decide +kernel

private theorem box27924_8_gram36_run : box27924_8_gram35_left.bind (run row27924Orientation.signs 37 0x21a9a2b6ba84a174a793b873b273b753a352a281b451b397b197a2b6b475b175a574b2739273827352732173ba53b753a352a791847153413270a574a17491738173a791547143717031) = box27924_8_gram36_run32 :=
  run_from_eq row27924Orientation.signs 32 5 0x21a9a2b6ba84a174a793b873b273b753a352a281b451b397b197a2b6b475b175a574b2739273827352732173ba53b753a352a791847153413270a574a17491738173a791547143717031 box27924_8_gram36_run0_eq (box27924_8_gram36_run32_eq)

def box27924_8_gram36 : Tree 12 := .close 37 0x21a9a2b6ba84a174a793b873b273b753a352a281b451b397b197a2b6b475b175a574b2739273827352732173ba53b753a352a791847153413270a574a17491738173a791547143717031
private theorem box27924_8_gram36_checked : box27924_8_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram36_run (by decide +kernel)

private def box27924_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram35_right.bind (run row27924Orientation.signs 32 0x5321321021a9a2b6a174a793b273ba53b753a352a281b397a2b6ba84a574a174b873b2739273827352732173ba53b753a352a791b45153413270b397b197b475a574a17452739173b753a791547143717031))).map Grid.toRows)
private def box27924_8_gram37_run0 : Option (Grid 12) := box27924_8_gram37_run0Rows.map Grid.ofRows
private theorem box27924_8_gram37_run0_eq : (box27924_8_gram35_right.bind (run row27924Orientation.signs 32 0x5321321021a9a2b6a174a793b273ba53b753a352a281b397a2b6ba84a574a174b873b2739273827352732173ba53b753a352a791b45153413270b397b197b475a574a17452739173b753a791547143717031)) = box27924_8_gram37_run0 := by decide +kernel

private def box27924_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram37_run0.bind (run row27924Orientation.signs 9 0x5321321021a9a2b6a174a793b273ba53b753))).map Grid.toRows)
private def box27924_8_gram37_run32 : Option (Grid 12) := box27924_8_gram37_run32Rows.map Grid.ofRows
private theorem box27924_8_gram37_run32_eq : (box27924_8_gram37_run0.bind (run row27924Orientation.signs 9 0x5321321021a9a2b6a174a793b273ba53b753)) = box27924_8_gram37_run32 := by decide +kernel

private theorem box27924_8_gram37_run : box27924_8_gram35_right.bind (run row27924Orientation.signs 41 0x5321321021a9a2b6a174a793b273ba53b753a352a281b397a2b6ba84a574a174b873b2739273827352732173ba53b753a352a791b45153413270b397b197b475a574a17452739173b753a791547143717031) = box27924_8_gram37_run32 :=
  run_from_eq row27924Orientation.signs 32 9 0x5321321021a9a2b6a174a793b273ba53b753a352a281b397a2b6ba84a574a174b873b2739273827352732173ba53b753a352a791b45153413270b397b197b475a574a17452739173b753a791547143717031 box27924_8_gram37_run0_eq (box27924_8_gram37_run32_eq)

def box27924_8_gram37 : Tree 12 := .close 41 0x5321321021a9a2b6a174a793b273ba53b753a352a281b397a2b6ba84a574a174b873b2739273827352732173ba53b753a352a791b45153413270b397b197b475a574a17452739173b753a791547143717031
private theorem box27924_8_gram37_checked : box27924_8_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram37_run (by decide +kernel)

def box27924_8_gram35 : Tree 12 := .split 18 0xb397b753b3979173b75353413270b897b175a1849783928382738173b753437170313270 1 7 (-79344389775408) box27924_8_gram36 box27924_8_gram37
private theorem box27924_8_gram35_checked : box27924_8_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box27924_8_gram35_run box27924_8_gram35_left_eq box27924_8_gram35_right_eq box27924_8_gram36_checked box27924_8_gram37_checked

def box27924_8_gram31 : Tree 12 := .split 8 0x91b3b173b75353414371437554717031 3 7 (41458831926301) box27924_8_gram32 box27924_8_gram35
private theorem box27924_8_gram31_checked : box27924_8_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_8_gram31_run box27924_8_gram31_left_eq box27924_8_gram31_right_eq box27924_8_gram32_checked box27924_8_gram35_checked

def box27924_8_gram19 : Tree 12 := .split 0 0x0 1 7 (-90767060850871) box27924_8_gram20 box27924_8_gram31
theorem box27924_8_gram19_checked : box27924_8_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram19_run box27924_8_gram19_left_eq box27924_8_gram19_right_eq box27924_8_gram20_checked box27924_8_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
