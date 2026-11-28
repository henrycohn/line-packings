module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box03.Bounds

/-! # Gram checks for row 27924 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram0_right.bind (run row27924Orientation.signs 2 0x73985471))).map Grid.toRows)
private def box27924_3_gram16_run0 : Option (Grid 12) := box27924_3_gram16_run0Rows.map Grid.ofRows
private theorem box27924_3_gram16_run0_eq : (box27924_3_gram0_right.bind (run row27924Orientation.signs 2 0x73985471)) = box27924_3_gram16_run0 := by decide +kernel

private theorem box27924_3_gram16_run : box27924_3_gram0_right.bind (run row27924Orientation.signs 2 0x73985471) = box27924_3_gram16_run0 :=
  box27924_3_gram16_run0_eq

private def box27924_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram16_run0 0 0 3 7 (93907172384166) false).map Grid.toRows)
private def box27924_3_gram16_left : Option (Grid 12) := box27924_3_gram16_leftRows.map Grid.ofRows
private theorem box27924_3_gram16_left_eq : splitChild? row27924Orientation.signs box27924_3_gram16_run0 0 0 3 7 (93907172384166) false = box27924_3_gram16_left := by decide +kernel

private def box27924_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram16_run0 0 0 3 7 (93907172384166) true).map Grid.toRows)
private def box27924_3_gram16_right : Option (Grid 12) := box27924_3_gram16_rightRows.map Grid.ofRows
private theorem box27924_3_gram16_right_eq : splitChild? row27924Orientation.signs box27924_3_gram16_run0 0 0 3 7 (93907172384166) true = box27924_3_gram16_right := by decide +kernel

private def box27924_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram16_left.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_3_gram17_run0 : Option (Grid 12) := box27924_3_gram17_run0Rows.map Grid.ofRows
private theorem box27924_3_gram17_run0_eq : (box27924_3_gram16_left.bind (run row27924Orientation.signs 1 0x9783)) = box27924_3_gram17_run0 := by decide +kernel

private theorem box27924_3_gram17_run : box27924_3_gram16_left.bind (run row27924Orientation.signs 1 0x9783) = box27924_3_gram17_run0 :=
  box27924_3_gram17_run0_eq

private def box27924_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram17_run0 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27924_3_gram17_left : Option (Grid 12) := box27924_3_gram17_leftRows.map Grid.ofRows
private theorem box27924_3_gram17_left_eq : splitChild? row27924Orientation.signs box27924_3_gram17_run0 0 0 1 7 (-63937605559043) false = box27924_3_gram17_left := by decide +kernel

private def box27924_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram17_run0 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27924_3_gram17_right : Option (Grid 12) := box27924_3_gram17_rightRows.map Grid.ofRows
private theorem box27924_3_gram17_right_eq : splitChild? row27924Orientation.signs box27924_3_gram17_run0 0 0 1 7 (-63937605559043) true = box27924_3_gram17_right := by decide +kernel

private def box27924_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram17_left.bind (run row27924Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27924_3_gram18_run0 : Option (Grid 12) := box27924_3_gram18_run0Rows.map Grid.ofRows
private theorem box27924_3_gram18_run0_eq : (box27924_3_gram17_left.bind (run row27924Orientation.signs 1 0x8271)) = box27924_3_gram18_run0 := by decide +kernel

private theorem box27924_3_gram18_run : box27924_3_gram17_left.bind (run row27924Orientation.signs 1 0x8271) = box27924_3_gram18_run0 :=
  box27924_3_gram18_run0_eq

private def box27924_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram18_run0 0 0 3 7 (55367718770404) false).map Grid.toRows)
private def box27924_3_gram18_left : Option (Grid 12) := box27924_3_gram18_leftRows.map Grid.ofRows
private theorem box27924_3_gram18_left_eq : splitChild? row27924Orientation.signs box27924_3_gram18_run0 0 0 3 7 (55367718770404) false = box27924_3_gram18_left := by decide +kernel

private def box27924_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram18_run0 0 0 3 7 (55367718770404) true).map Grid.toRows)
private def box27924_3_gram18_right : Option (Grid 12) := box27924_3_gram18_rightRows.map Grid.ofRows
private theorem box27924_3_gram18_right_eq : splitChild? row27924Orientation.signs box27924_3_gram18_run0 0 0 3 7 (55367718770404) true = box27924_3_gram18_right := by decide +kernel

private def box27924_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram18_left.bind (run row27924Orientation.signs 2 0x9783b753))).map Grid.toRows)
private def box27924_3_gram19_run0 : Option (Grid 12) := box27924_3_gram19_run0Rows.map Grid.ofRows
private theorem box27924_3_gram19_run0_eq : (box27924_3_gram18_left.bind (run row27924Orientation.signs 2 0x9783b753)) = box27924_3_gram19_run0 := by decide +kernel

private theorem box27924_3_gram19_run : box27924_3_gram18_left.bind (run row27924Orientation.signs 2 0x9783b753) = box27924_3_gram19_run0 :=
  box27924_3_gram19_run0_eq

private def box27924_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram19_run0 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27924_3_gram19_left : Option (Grid 12) := box27924_3_gram19_leftRows.map Grid.ofRows
private theorem box27924_3_gram19_left_eq : splitChild? row27924Orientation.signs box27924_3_gram19_run0 0 0 1 7 (-87492275760244) false = box27924_3_gram19_left := by decide +kernel

private def box27924_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram19_run0 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27924_3_gram19_right : Option (Grid 12) := box27924_3_gram19_rightRows.map Grid.ofRows
private theorem box27924_3_gram19_right_eq : splitChild? row27924Orientation.signs box27924_3_gram19_run0 0 0 1 7 (-87492275760244) true = box27924_3_gram19_right := by decide +kernel

private def box27924_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram19_left.bind (run row27924Orientation.signs 4 0x5341437143755471))).map Grid.toRows)
private def box27924_3_gram20_run0 : Option (Grid 12) := box27924_3_gram20_run0Rows.map Grid.ofRows
private theorem box27924_3_gram20_run0_eq : (box27924_3_gram19_left.bind (run row27924Orientation.signs 4 0x5341437143755471)) = box27924_3_gram20_run0 := by decide +kernel

private theorem box27924_3_gram20_run : box27924_3_gram19_left.bind (run row27924Orientation.signs 4 0x5341437143755471) = box27924_3_gram20_run0 :=
  box27924_3_gram20_run0_eq

private def box27924_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram20_run0 0 0 3 7 (36097991963523) false).map Grid.toRows)
private def box27924_3_gram20_left : Option (Grid 12) := box27924_3_gram20_leftRows.map Grid.ofRows
private theorem box27924_3_gram20_left_eq : splitChild? row27924Orientation.signs box27924_3_gram20_run0 0 0 3 7 (36097991963523) false = box27924_3_gram20_left := by decide +kernel

private def box27924_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram20_run0 0 0 3 7 (36097991963523) true).map Grid.toRows)
private def box27924_3_gram20_right : Option (Grid 12) := box27924_3_gram20_rightRows.map Grid.ofRows
private theorem box27924_3_gram20_right_eq : splitChild? row27924Orientation.signs box27924_3_gram20_run0 0 0 3 7 (36097991963523) true = box27924_3_gram20_right := by decide +kernel

private def box27924_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram20_left.bind (run row27924Orientation.signs 10 0xb397978192309173327091b79783b173b7537031))).map Grid.toRows)
private def box27924_3_gram21_run0 : Option (Grid 12) := box27924_3_gram21_run0Rows.map Grid.ofRows
private theorem box27924_3_gram21_run0_eq : (box27924_3_gram20_left.bind (run row27924Orientation.signs 10 0xb397978192309173327091b79783b173b7537031)) = box27924_3_gram21_run0 := by decide +kernel

private theorem box27924_3_gram21_run : box27924_3_gram20_left.bind (run row27924Orientation.signs 10 0xb397978192309173327091b79783b173b7537031) = box27924_3_gram21_run0 :=
  box27924_3_gram21_run0_eq

private def box27924_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram21_run0 0 0 1 7 (-99269610860844) false).map Grid.toRows)
private def box27924_3_gram21_left : Option (Grid 12) := box27924_3_gram21_leftRows.map Grid.ofRows
private theorem box27924_3_gram21_left_eq : splitChild? row27924Orientation.signs box27924_3_gram21_run0 0 0 1 7 (-99269610860844) false = box27924_3_gram21_left := by decide +kernel

private def box27924_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram21_run0 0 0 1 7 (-99269610860844) true).map Grid.toRows)
private def box27924_3_gram21_right : Option (Grid 12) := box27924_3_gram21_rightRows.map Grid.ofRows
private theorem box27924_3_gram21_right_eq : splitChild? row27924Orientation.signs box27924_3_gram21_run0 0 0 1 7 (-99269610860844) true = box27924_3_gram21_right := by decide +kernel

private def box27924_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram21_left.bind (run row27924Orientation.signs 25 0x32b7b397b2a6ba84b873b753a2919781b451534192703270b397b17590839273b173917321738073b7535471537143717031))).map Grid.toRows)
private def box27924_3_gram22_run0 : Option (Grid 12) := box27924_3_gram22_run0Rows.map Grid.ofRows
private theorem box27924_3_gram22_run0_eq : (box27924_3_gram21_left.bind (run row27924Orientation.signs 25 0x32b7b397b2a6ba84b873b753a2919781b451534192703270b397b17590839273b173917321738073b7535471537143717031)) = box27924_3_gram22_run0 := by decide +kernel

private theorem box27924_3_gram22_run : box27924_3_gram21_left.bind (run row27924Orientation.signs 25 0x32b7b397b2a6ba84b873b753a2919781b451534192703270b397b17590839273b173917321738073b7535471537143717031) = box27924_3_gram22_run0 :=
  box27924_3_gram22_run0_eq

def box27924_3_gram22 : Tree 12 := .close 25 0x32b7b397b2a6ba84b873b753a2919781b451534192703270b397b17590839273b173917321738073b7535471537143717031
private theorem box27924_3_gram22_checked : box27924_3_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box27924_3_gram22_run (by decide +kernel)

private def box27924_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram21_right.bind (run row27924Orientation.signs 22 0xb2a6ba84b873b273b753a291b4515341219092703270b397b475908392738073b75397815471537143717031))).map Grid.toRows)
private def box27924_3_gram23_run0 : Option (Grid 12) := box27924_3_gram23_run0Rows.map Grid.ofRows
private theorem box27924_3_gram23_run0_eq : (box27924_3_gram21_right.bind (run row27924Orientation.signs 22 0xb2a6ba84b873b273b753a291b4515341219092703270b397b475908392738073b75397815471537143717031)) = box27924_3_gram23_run0 := by decide +kernel

private theorem box27924_3_gram23_run : box27924_3_gram21_right.bind (run row27924Orientation.signs 22 0xb2a6ba84b873b273b753a291b4515341219092703270b397b475908392738073b75397815471537143717031) = box27924_3_gram23_run0 :=
  box27924_3_gram23_run0_eq

def box27924_3_gram23 : Tree 12 := .close 22 0xb2a6ba84b873b273b753a291b4515341219092703270b397b475908392738073b75397815471537143717031
private theorem box27924_3_gram23_checked : box27924_3_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram23_run (by decide +kernel)

def box27924_3_gram21 : Tree 12 := .split 10 0xb397978192309173327091b79783b173b7537031 1 7 (-99269610860844) box27924_3_gram22 box27924_3_gram23
private theorem box27924_3_gram21_checked : box27924_3_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box27924_3_gram21_run box27924_3_gram21_left_eq box27924_3_gram21_right_eq box27924_3_gram22_checked box27924_3_gram23_checked

private def box27924_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram20_right.bind (run row27924Orientation.signs 29 0x321021a832b7a2b6b2a6ba84a281ba71b451a174b873b173b753a791b397b475827391732173b753b25353413270b397b1759783b75343717031))).map Grid.toRows)
private def box27924_3_gram24_run0 : Option (Grid 12) := box27924_3_gram24_run0Rows.map Grid.ofRows
private theorem box27924_3_gram24_run0_eq : (box27924_3_gram20_right.bind (run row27924Orientation.signs 29 0x321021a832b7a2b6b2a6ba84a281ba71b451a174b873b173b753a791b397b475827391732173b753b25353413270b397b1759783b75343717031)) = box27924_3_gram24_run0 := by decide +kernel

private theorem box27924_3_gram24_run : box27924_3_gram20_right.bind (run row27924Orientation.signs 29 0x321021a832b7a2b6b2a6ba84a281ba71b451a174b873b173b753a791b397b475827391732173b753b25353413270b397b1759783b75343717031) = box27924_3_gram24_run0 :=
  box27924_3_gram24_run0_eq

def box27924_3_gram24 : Tree 12 := .close 29 0x321021a832b7a2b6b2a6ba84a281ba71b451a174b873b173b753a791b397b475827391732173b753b25353413270b397b1759783b75343717031
private theorem box27924_3_gram24_checked : box27924_3_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram24_run (by decide +kernel)

def box27924_3_gram20 : Tree 12 := .split 4 0x5341437143755471 3 7 (36097991963523) box27924_3_gram21 box27924_3_gram24
private theorem box27924_3_gram20_checked : box27924_3_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_3_gram20_run box27924_3_gram20_left_eq box27924_3_gram20_right_eq box27924_3_gram21_checked box27924_3_gram24_checked

private def box27924_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram19_right.bind (run row27924Orientation.signs 11 0x978153419230917343713270437591b3b17354717031))).map Grid.toRows)
private def box27924_3_gram25_run0 : Option (Grid 12) := box27924_3_gram25_run0Rows.map Grid.ofRows
private theorem box27924_3_gram25_run0_eq : (box27924_3_gram19_right.bind (run row27924Orientation.signs 11 0x978153419230917343713270437591b3b17354717031)) = box27924_3_gram25_run0 := by decide +kernel

private theorem box27924_3_gram25_run : box27924_3_gram19_right.bind (run row27924Orientation.signs 11 0x978153419230917343713270437591b3b17354717031) = box27924_3_gram25_run0 :=
  box27924_3_gram25_run0_eq

private def box27924_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram25_run0 0 0 3 7 (36097991963523) false).map Grid.toRows)
private def box27924_3_gram25_left : Option (Grid 12) := box27924_3_gram25_leftRows.map Grid.ofRows
private theorem box27924_3_gram25_left_eq : splitChild? row27924Orientation.signs box27924_3_gram25_run0 0 0 3 7 (36097991963523) false = box27924_3_gram25_left := by decide +kernel

private def box27924_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram25_run0 0 0 3 7 (36097991963523) true).map Grid.toRows)
private def box27924_3_gram25_right : Option (Grid 12) := box27924_3_gram25_rightRows.map Grid.ofRows
private theorem box27924_3_gram25_right_eq : splitChild? row27924Orientation.signs box27924_3_gram25_run0 0 0 3 7 (36097991963523) true = box27924_3_gram25_right := by decide +kernel

private def box27924_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram25_left.bind (run row27924Orientation.signs 30 0x92a1a29121309210321021a9a2b6ba84b873b27392739173b753a2919781b45132702130b397b475978390839273b173917381738073b75370313270))).map Grid.toRows)
private def box27924_3_gram26_run0 : Option (Grid 12) := box27924_3_gram26_run0Rows.map Grid.ofRows
private theorem box27924_3_gram26_run0_eq : (box27924_3_gram25_left.bind (run row27924Orientation.signs 30 0x92a1a29121309210321021a9a2b6ba84b873b27392739173b753a2919781b45132702130b397b475978390839273b173917381738073b75370313270)) = box27924_3_gram26_run0 := by decide +kernel

private theorem box27924_3_gram26_run : box27924_3_gram25_left.bind (run row27924Orientation.signs 30 0x92a1a29121309210321021a9a2b6ba84b873b27392739173b753a2919781b45132702130b397b475978390839273b173917381738073b75370313270) = box27924_3_gram26_run0 :=
  box27924_3_gram26_run0_eq

def box27924_3_gram26 : Tree 12 := .close 30 0x92a1a29121309210321021a9a2b6ba84b873b27392739173b753a2919781b45132702130b397b475978390839273b173917381738073b75370313270
private theorem box27924_3_gram26_checked : box27924_3_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box27924_3_gram26_run (by decide +kernel)

private def box27924_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram25_right.bind (run row27924Orientation.signs 29 0x312021a9a2b6a174b273ba53b753a352a791a2812130b397a2b6a574a174b2739273827352739173b753a79153413270b3979783917343717031))).map Grid.toRows)
private def box27924_3_gram27_run0 : Option (Grid 12) := box27924_3_gram27_run0Rows.map Grid.ofRows
private theorem box27924_3_gram27_run0_eq : (box27924_3_gram25_right.bind (run row27924Orientation.signs 29 0x312021a9a2b6a174b273ba53b753a352a791a2812130b397a2b6a574a174b2739273827352739173b753a79153413270b3979783917343717031)) = box27924_3_gram27_run0 := by decide +kernel

private theorem box27924_3_gram27_run : box27924_3_gram25_right.bind (run row27924Orientation.signs 29 0x312021a9a2b6a174b273ba53b753a352a791a2812130b397a2b6a574a174b2739273827352739173b753a79153413270b3979783917343717031) = box27924_3_gram27_run0 :=
  box27924_3_gram27_run0_eq

def box27924_3_gram27 : Tree 12 := .close 29 0x312021a9a2b6a174b273ba53b753a352a791a2812130b397a2b6a574a174b2739273827352739173b753a79153413270b3979783917343717031
private theorem box27924_3_gram27_checked : box27924_3_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram27_run (by decide +kernel)

def box27924_3_gram25 : Tree 12 := .split 11 0x978153419230917343713270437591b3b17354717031 3 7 (36097991963523) box27924_3_gram26 box27924_3_gram27
private theorem box27924_3_gram25_checked : box27924_3_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_3_gram25_run box27924_3_gram25_left_eq box27924_3_gram25_right_eq box27924_3_gram26_checked box27924_3_gram27_checked

def box27924_3_gram19 : Tree 12 := .split 2 0x9783b753 1 7 (-87492275760244) box27924_3_gram20 box27924_3_gram25
private theorem box27924_3_gram19_checked : box27924_3_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_3_gram19_run box27924_3_gram19_left_eq box27924_3_gram19_right_eq box27924_3_gram20_checked box27924_3_gram25_checked

private def box27924_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram18_right.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_3_gram28_run0 : Option (Grid 12) := box27924_3_gram28_run0Rows.map Grid.ofRows
private theorem box27924_3_gram28_run0_eq : (box27924_3_gram18_right.bind (run row27924Orientation.signs 1 0x9783)) = box27924_3_gram28_run0 := by decide +kernel

private theorem box27924_3_gram28_run : box27924_3_gram18_right.bind (run row27924Orientation.signs 1 0x9783) = box27924_3_gram28_run0 :=
  box27924_3_gram28_run0_eq

private def box27924_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram28_run0 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27924_3_gram28_left : Option (Grid 12) := box27924_3_gram28_leftRows.map Grid.ofRows
private theorem box27924_3_gram28_left_eq : splitChild? row27924Orientation.signs box27924_3_gram28_run0 0 0 1 7 (-87492275760244) false = box27924_3_gram28_left := by decide +kernel

private def box27924_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram28_run0 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27924_3_gram28_right : Option (Grid 12) := box27924_3_gram28_rightRows.map Grid.ofRows
private theorem box27924_3_gram28_right_eq : splitChild? row27924Orientation.signs box27924_3_gram28_run0 0 0 1 7 (-87492275760244) true = box27924_3_gram28_right := by decide +kernel

private def box27924_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram28_left.bind (run row27924Orientation.signs 10 0x3210928721303210827321309175547182713271))).map Grid.toRows)
private def box27924_3_gram29_run0 : Option (Grid 12) := box27924_3_gram29_run0Rows.map Grid.ofRows
private theorem box27924_3_gram29_run0_eq : (box27924_3_gram28_left.bind (run row27924Orientation.signs 10 0x3210928721303210827321309175547182713271)) = box27924_3_gram29_run0 := by decide +kernel

private theorem box27924_3_gram29_run : box27924_3_gram28_left.bind (run row27924Orientation.signs 10 0x3210928721303210827321309175547182713271) = box27924_3_gram29_run0 :=
  box27924_3_gram29_run0_eq

private def box27924_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram29_run0 0 0 3 7 (74637445577285) false).map Grid.toRows)
private def box27924_3_gram29_left : Option (Grid 12) := box27924_3_gram29_leftRows.map Grid.ofRows
private theorem box27924_3_gram29_left_eq : splitChild? row27924Orientation.signs box27924_3_gram29_run0 0 0 3 7 (74637445577285) false = box27924_3_gram29_left := by decide +kernel

private def box27924_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram29_run0 0 0 3 7 (74637445577285) true).map Grid.toRows)
private def box27924_3_gram29_right : Option (Grid 12) := box27924_3_gram29_rightRows.map Grid.ofRows
private theorem box27924_3_gram29_right_eq : splitChild? row27924Orientation.signs box27924_3_gram29_run0 0 0 3 7 (74637445577285) true = box27924_3_gram29_right := by decide +kernel

private def box27924_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram29_left.bind (run row27924Orientation.signs 32 0x321021a932b7b397a2b692b6b2a6a281ba212190a2b692b6b2a6b175b273b753a281ba90b3972197b097a17492738273b753a791a091a081534132102197a174927391739073a79143714375a18497839283827391738173807353717031))).map Grid.toRows)
private def box27924_3_gram30_run0 : Option (Grid 12) := box27924_3_gram30_run0Rows.map Grid.ofRows
private theorem box27924_3_gram30_run0_eq : (box27924_3_gram29_left.bind (run row27924Orientation.signs 32 0x321021a932b7b397a2b692b6b2a6a281ba212190a2b692b6b2a6b175b273b753a281ba90b3972197b097a17492738273b753a791a091a081534132102197a174927391739073a79143714375a18497839283827391738173807353717031)) = box27924_3_gram30_run0 := by decide +kernel

private def box27924_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram30_run0.bind (run row27924Orientation.signs 15 0x321021a932b7b397a2b692b6b2a6a281ba212190a2b692b6b2a6b175b273))).map Grid.toRows)
private def box27924_3_gram30_run32 : Option (Grid 12) := box27924_3_gram30_run32Rows.map Grid.ofRows
private theorem box27924_3_gram30_run32_eq : (box27924_3_gram30_run0.bind (run row27924Orientation.signs 15 0x321021a932b7b397a2b692b6b2a6a281ba212190a2b692b6b2a6b175b273)) = box27924_3_gram30_run32 := by decide +kernel

private theorem box27924_3_gram30_run : box27924_3_gram29_left.bind (run row27924Orientation.signs 47 0x321021a932b7b397a2b692b6b2a6a281ba212190a2b692b6b2a6b175b273b753a281ba90b3972197b097a17492738273b753a791a091a081534132102197a174927391739073a79143714375a18497839283827391738173807353717031) = box27924_3_gram30_run32 :=
  run_from_eq row27924Orientation.signs 32 15 0x321021a932b7b397a2b692b6b2a6a281ba212190a2b692b6b2a6b175b273b753a281ba90b3972197b097a17492738273b753a791a091a081534132102197a174927391739073a79143714375a18497839283827391738173807353717031 box27924_3_gram30_run0_eq (box27924_3_gram30_run32_eq)

def box27924_3_gram30 : Tree 12 := .close 47 0x321021a932b7b397a2b692b6b2a6a281ba212190a2b692b6b2a6b175b273b753a281ba90b3972197b097a17492738273b753a791a091a081534132102197a174927391739073a79143714375a18497839283827391738173807353717031
private theorem box27924_3_gram30_checked : box27924_3_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box27924_3_gram30_run (by decide +kernel)

private def box27924_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram29_right.bind (run row27924Orientation.signs 32 0xa154a5b3a3b2a1b2a372ba62a7b132b1a281b751b231ba21b321532121303210a5b9329792b6b2a6b175a184a574819382739173b25391b2ba62b732b132a2815321ba902130321096baa7b9b2a692738273b073b753b253ba62b732a2815321ba9021303210b2a68273b073b753b253a2815321ba9021303210a081213032109783957382732173b0738073b75332717031))).map Grid.toRows)
private def box27924_3_gram31_run0 : Option (Grid 12) := box27924_3_gram31_run0Rows.map Grid.ofRows
private theorem box27924_3_gram31_run0_eq : (box27924_3_gram29_right.bind (run row27924Orientation.signs 32 0xa154a5b3a3b2a1b2a372ba62a7b132b1a281b751b231ba21b321532121303210a5b9329792b6b2a6b175a184a574819382739173b25391b2ba62b732b132a2815321ba902130321096baa7b9b2a692738273b073b753b253ba62b732a2815321ba9021303210b2a68273b073b753b253a2815321ba9021303210a081213032109783957382732173b0738073b75332717031)) = box27924_3_gram31_run0 := by decide +kernel

private def box27924_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram31_run0.bind (run row27924Orientation.signs 32 0xa154a5b3a3b2a1b2a372ba62a7b132b1a281b751b231ba21b321532121303210a5b9329792b6b2a6b175a184a574819382739173b25391b2ba62b732b132a2815321ba902130321096baa7b9b2a692738273))).map Grid.toRows)
private def box27924_3_gram31_run32 : Option (Grid 12) := box27924_3_gram31_run32Rows.map Grid.ofRows
private theorem box27924_3_gram31_run32_eq : (box27924_3_gram31_run0.bind (run row27924Orientation.signs 32 0xa154a5b3a3b2a1b2a372ba62a7b132b1a281b751b231ba21b321532121303210a5b9329792b6b2a6b175a184a574819382739173b25391b2ba62b732b132a2815321ba902130321096baa7b9b2a692738273)) = box27924_3_gram31_run32 := by decide +kernel

private def box27924_3_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram31_run32.bind (run row27924Orientation.signs 9 0xa154a5b3a3b2a1b2a372ba62a7b132b1a281))).map Grid.toRows)
private def box27924_3_gram31_run64 : Option (Grid 12) := box27924_3_gram31_run64Rows.map Grid.ofRows
private theorem box27924_3_gram31_run64_eq : (box27924_3_gram31_run32.bind (run row27924Orientation.signs 9 0xa154a5b3a3b2a1b2a372ba62a7b132b1a281)) = box27924_3_gram31_run64 := by decide +kernel

private theorem box27924_3_gram31_run : box27924_3_gram29_right.bind (run row27924Orientation.signs 73 0xa154a5b3a3b2a1b2a372ba62a7b132b1a281b751b231ba21b321532121303210a5b9329792b6b2a6b175a184a574819382739173b25391b2ba62b732b132a2815321ba902130321096baa7b9b2a692738273b073b753b253ba62b732a2815321ba9021303210b2a68273b073b753b253a2815321ba9021303210a081213032109783957382732173b0738073b75332717031) = box27924_3_gram31_run64 :=
  run_from_eq row27924Orientation.signs 32 41 0xa154a5b3a3b2a1b2a372ba62a7b132b1a281b751b231ba21b321532121303210a5b9329792b6b2a6b175a184a574819382739173b25391b2ba62b732b132a2815321ba902130321096baa7b9b2a692738273b073b753b253ba62b732a2815321ba9021303210b2a68273b073b753b253a2815321ba9021303210a081213032109783957382732173b0738073b75332717031 box27924_3_gram31_run0_eq (run_from_eq row27924Orientation.signs 32 9 0xa154a5b3a3b2a1b2a372ba62a7b132b1a281b751b231ba21b321532121303210a5b9329792b6b2a6b175a184a574819382739173b25391b2ba62b732b132a2815321ba902130321096baa7b9b2a692738273 box27924_3_gram31_run32_eq (box27924_3_gram31_run64_eq))

def box27924_3_gram31 : Tree 12 := .close 73 0xa154a5b3a3b2a1b2a372ba62a7b132b1a281b751b231ba21b321532121303210a5b9329792b6b2a6b175a184a574819382739173b25391b2ba62b732b132a2815321ba902130321096baa7b9b2a692738273b073b753b253ba62b732a2815321ba9021303210b2a68273b073b753b253a2815321ba9021303210a081213032109783957382732173b0738073b75332717031
private theorem box27924_3_gram31_checked : box27924_3_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram31_run (by decide +kernel)

def box27924_3_gram29 : Tree 12 := .split 10 0x3210928721303210827321309175547182713271 3 7 (74637445577285) box27924_3_gram30 box27924_3_gram31
private theorem box27924_3_gram29_checked : box27924_3_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box27924_3_gram29_run box27924_3_gram29_left_eq box27924_3_gram29_right_eq box27924_3_gram30_checked box27924_3_gram31_checked

private def box27924_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram28_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_3_gram32_run0 : Option (Grid 12) := box27924_3_gram32_run0Rows.map Grid.ofRows
private theorem box27924_3_gram32_run0_eq : (box27924_3_gram28_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_3_gram32_run0 := by decide +kernel

private theorem box27924_3_gram32_run : box27924_3_gram28_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_3_gram32_run0 :=
  box27924_3_gram32_run0_eq

private def box27924_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram32_run0 0 0 3 7 (74637445577285) false).map Grid.toRows)
private def box27924_3_gram32_left : Option (Grid 12) := box27924_3_gram32_leftRows.map Grid.ofRows
private theorem box27924_3_gram32_left_eq : splitChild? row27924Orientation.signs box27924_3_gram32_run0 0 0 3 7 (74637445577285) false = box27924_3_gram32_left := by decide +kernel

private def box27924_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram32_run0 0 0 3 7 (74637445577285) true).map Grid.toRows)
private def box27924_3_gram32_right : Option (Grid 12) := box27924_3_gram32_rightRows.map Grid.ofRows
private theorem box27924_3_gram32_right_eq : splitChild? row27924Orientation.signs box27924_3_gram32_run0 0 0 3 7 (74637445577285) true = box27924_3_gram32_right := by decide +kernel

private def box27924_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram32_left.bind (run row27924Orientation.signs 32 0x73212190321021a9a2b692b6b2a6a174b273ba53b753a352a791a391a2815341a574a17492738273917321739073a7914371327092874375a18497838273917381737031))).map Grid.toRows)
private def box27924_3_gram33_run0 : Option (Grid 12) := box27924_3_gram33_run0Rows.map Grid.ofRows
private theorem box27924_3_gram33_run0_eq : (box27924_3_gram32_left.bind (run row27924Orientation.signs 32 0x73212190321021a9a2b692b6b2a6a174b273ba53b753a352a791a391a2815341a574a17492738273917321739073a7914371327092874375a18497838273917381737031)) = box27924_3_gram33_run0 := by decide +kernel

private def box27924_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram33_run0.bind (run row27924Orientation.signs 2 0x73212190))).map Grid.toRows)
private def box27924_3_gram33_run32 : Option (Grid 12) := box27924_3_gram33_run32Rows.map Grid.ofRows
private theorem box27924_3_gram33_run32_eq : (box27924_3_gram33_run0.bind (run row27924Orientation.signs 2 0x73212190)) = box27924_3_gram33_run32 := by decide +kernel

private theorem box27924_3_gram33_run : box27924_3_gram32_left.bind (run row27924Orientation.signs 34 0x73212190321021a9a2b692b6b2a6a174b273ba53b753a352a791a391a2815341a574a17492738273917321739073a7914371327092874375a18497838273917381737031) = box27924_3_gram33_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x73212190321021a9a2b692b6b2a6a174b273ba53b753a352a791a391a2815341a574a17492738273917321739073a7914371327092874375a18497838273917381737031 box27924_3_gram33_run0_eq (box27924_3_gram33_run32_eq)

def box27924_3_gram33 : Tree 12 := .close 34 0x73212190321021a9a2b692b6b2a6a174b273ba53b753a352a791a391a2815341a574a17492738273917321739073a7914371327092874375a18497838273917381737031
private theorem box27924_3_gram33_checked : box27924_3_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box27924_3_gram33_run (by decide +kernel)

private def box27924_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram32_right.bind (run row27924Orientation.signs 32 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b992b6b2a68273ba53b253ba62a2812190321096baa3b992b6b2a632b592738273ba53b253ba62a28121903210a3b992b6b2a632b592738273b253ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba53a391a2812190321092b6b2a6a574a17492738273ba53a791a391a28121803210a574827391739073a7912180327092874375a18497838273917381738073b75353717031))).map Grid.toRows)
private def box27924_3_gram34_run0 : Option (Grid 12) := box27924_3_gram34_run0Rows.map Grid.ofRows
private theorem box27924_3_gram34_run0_eq : (box27924_3_gram32_right.bind (run row27924Orientation.signs 32 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b992b6b2a68273ba53b253ba62a2812190321096baa3b992b6b2a632b592738273ba53b253ba62a28121903210a3b992b6b2a632b592738273b253ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba53a391a2812190321092b6b2a6a574a17492738273ba53a791a391a28121803210a574827391739073a7912180327092874375a18497838273917381738073b75353717031)) = box27924_3_gram34_run0 := by decide +kernel

private def box27924_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram34_run0.bind (run row27924Orientation.signs 32 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b992b6b2a68273ba53b253ba62a2812190321096baa3b992b6b2a632b592738273ba53b253ba62a28121903210a3b992b6b2a632b592738273b253ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba53a391a281))).map Grid.toRows)
private def box27924_3_gram34_run32 : Option (Grid 12) := box27924_3_gram34_run32Rows.map Grid.ofRows
private theorem box27924_3_gram34_run32_eq : (box27924_3_gram34_run0.bind (run row27924Orientation.signs 32 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b992b6b2a68273ba53b253ba62a2812190321096baa3b992b6b2a632b592738273ba53b253ba62a28121903210a3b992b6b2a632b592738273b253ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba53a391a281)) = box27924_3_gram34_run32 := by decide +kernel

private def box27924_3_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram34_run32.bind (run row27924Orientation.signs 32 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b992b6b2a68273ba53b253ba62a2812190321096baa3b992b6b2a632b592738273ba53b253ba62a28121903210a3b992b6b2a632b592738273b253ba62a2812190))).map Grid.toRows)
private def box27924_3_gram34_run64 : Option (Grid 12) := box27924_3_gram34_run64Rows.map Grid.ofRows
private theorem box27924_3_gram34_run64_eq : (box27924_3_gram34_run32.bind (run row27924Orientation.signs 32 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b992b6b2a68273ba53b253ba62a2812190321096baa3b992b6b2a632b592738273ba53b253ba62a28121903210a3b992b6b2a632b592738273b253ba62a2812190)) = box27924_3_gram34_run64 := by decide +kernel

private def box27924_3_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram34_run64.bind (run row27924Orientation.signs 26 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b9))).map Grid.toRows)
private def box27924_3_gram34_run96 : Option (Grid 12) := box27924_3_gram34_run96Rows.map Grid.ofRows
private theorem box27924_3_gram34_run96_eq : (box27924_3_gram34_run64.bind (run row27924Orientation.signs 26 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b9)) = box27924_3_gram34_run96 := by decide +kernel

private theorem box27924_3_gram34_run : box27924_3_gram32_right.bind (run row27924Orientation.signs 122 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b992b6b2a68273ba53b253ba62a2812190321096baa3b992b6b2a632b592738273ba53b253ba62a28121903210a3b992b6b2a632b592738273b253ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba53a391a2812190321092b6b2a6a574a17492738273ba53a791a391a28121803210a574827391739073a7912180327092874375a18497838273917381738073b75353717031) = box27924_3_gram34_run96 :=
  run_from_eq row27924Orientation.signs 32 90 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b992b6b2a68273ba53b253ba62a2812190321096baa3b992b6b2a632b592738273ba53b253ba62a28121903210a3b992b6b2a632b592738273b253ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba53a391a2812190321092b6b2a6a574a17492738273ba53a791a391a28121803210a574827391739073a7912180327092874375a18497838273917381738073b75353717031 box27924_3_gram34_run0_eq (run_from_eq row27924Orientation.signs 32 58 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b992b6b2a68273ba53b253ba62a2812190321096baa3b992b6b2a632b592738273ba53b253ba62a28121903210a3b992b6b2a632b592738273b253ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba53a391a281 box27924_3_gram34_run32_eq (run_from_eq row27924Orientation.signs 32 26 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b992b6b2a68273ba53b253ba62a2812190321096baa3b992b6b2a632b592738273ba53b253ba62a28121903210a3b992b6b2a632b592738273b253ba62a2812190 box27924_3_gram34_run64_eq (box27924_3_gram34_run96_eq)))

private def box27924_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram34_run96 0 0 1 7 (-75714940659644) false).map Grid.toRows)
private def box27924_3_gram34_left : Option (Grid 12) := box27924_3_gram34_leftRows.map Grid.ofRows
private theorem box27924_3_gram34_left_eq : splitChild? row27924Orientation.signs box27924_3_gram34_run96 0 0 1 7 (-75714940659644) false = box27924_3_gram34_left := by decide +kernel

private def box27924_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram34_run96 0 0 1 7 (-75714940659644) true).map Grid.toRows)
private def box27924_3_gram34_right : Option (Grid 12) := box27924_3_gram34_rightRows.map Grid.ofRows
private theorem box27924_3_gram34_right_eq : splitChild? row27924Orientation.signs box27924_3_gram34_run96 0 0 1 7 (-75714940659644) true = box27924_3_gram34_right := by decide +kernel

private def box27924_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram34_left.bind (run row27924Orientation.signs 26 0xb175b1a4ba84a174b873b173b753b453a1b2b4a2ba62b352b152b732a791a2818471547153714371827152714271425121303210))).map Grid.toRows)
private def box27924_3_gram35_run0 : Option (Grid 12) := box27924_3_gram35_run0Rows.map Grid.ofRows
private theorem box27924_3_gram35_run0_eq : (box27924_3_gram34_left.bind (run row27924Orientation.signs 26 0xb175b1a4ba84a174b873b173b753b453a1b2b4a2ba62b352b152b732a791a2818471547153714371827152714271425121303210)) = box27924_3_gram35_run0 := by decide +kernel

private theorem box27924_3_gram35_run : box27924_3_gram34_left.bind (run row27924Orientation.signs 26 0xb175b1a4ba84a174b873b173b753b453a1b2b4a2ba62b352b152b732a791a2818471547153714371827152714271425121303210) = box27924_3_gram35_run0 :=
  box27924_3_gram35_run0_eq

def box27924_3_gram35 : Tree 12 := .close 26 0xb175b1a4ba84a174b873b173b753b453a1b2b4a2ba62b352b152b732a791a2818471547153714371827152714271425121303210
private theorem box27924_3_gram35_checked : box27924_3_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box27924_3_gram35_run (by decide +kernel)

private def box27924_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram34_right.bind (run row27924Orientation.signs 16 0xa174a754a5b3a1b2ba62b352a352b152a781a281547153718271327121303210))).map Grid.toRows)
private def box27924_3_gram36_run0 : Option (Grid 12) := box27924_3_gram36_run0Rows.map Grid.ofRows
private theorem box27924_3_gram36_run0_eq : (box27924_3_gram34_right.bind (run row27924Orientation.signs 16 0xa174a754a5b3a1b2ba62b352a352b152a781a281547153718271327121303210)) = box27924_3_gram36_run0 := by decide +kernel

private theorem box27924_3_gram36_run : box27924_3_gram34_right.bind (run row27924Orientation.signs 16 0xa174a754a5b3a1b2ba62b352a352b152a781a281547153718271327121303210) = box27924_3_gram36_run0 :=
  box27924_3_gram36_run0_eq

def box27924_3_gram36 : Tree 12 := .close 16 0xa174a754a5b3a1b2ba62b352a352b152a781a281547153718271327121303210
private theorem box27924_3_gram36_checked : box27924_3_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram36_run (by decide +kernel)

def box27924_3_gram34 : Tree 12 := .split 122 0x3297a2b692b6b2a6b475b273ba53ba62b732a28182712130321096baa3b9329792b6b2a6ba53b253ba62a2812190321096baa3b992b6b2a68273ba53b253ba62a2812190321096baa3b992b6b2a632b592738273ba53b253ba62a28121903210a3b992b6b2a632b592738273b253ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba62a2812190321092b6b2a692738273b253a2812190321092b6b2a692738273ba53a391a2812190321092b6b2a6a574a17492738273ba53a791a391a28121803210a574827391739073a7912180327092874375a18497838273917381738073b75353717031 1 7 (-75714940659644) box27924_3_gram35 box27924_3_gram36
private theorem box27924_3_gram34_checked : box27924_3_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box27924_3_gram34_run box27924_3_gram34_left_eq box27924_3_gram34_right_eq box27924_3_gram35_checked box27924_3_gram36_checked

def box27924_3_gram32 : Tree 12 := .split 1 0x5471 3 7 (74637445577285) box27924_3_gram33 box27924_3_gram34
private theorem box27924_3_gram32_checked : box27924_3_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box27924_3_gram32_run box27924_3_gram32_left_eq box27924_3_gram32_right_eq box27924_3_gram33_checked box27924_3_gram34_checked

def box27924_3_gram28 : Tree 12 := .split 1 0x9783 1 7 (-87492275760244) box27924_3_gram29 box27924_3_gram32
private theorem box27924_3_gram28_checked : box27924_3_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_3_gram28_run box27924_3_gram28_left_eq box27924_3_gram28_right_eq box27924_3_gram29_checked box27924_3_gram32_checked

def box27924_3_gram18 : Tree 12 := .split 1 0x8271 3 7 (55367718770404) box27924_3_gram19 box27924_3_gram28
private theorem box27924_3_gram18_checked : box27924_3_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_3_gram18_run box27924_3_gram18_left_eq box27924_3_gram18_right_eq box27924_3_gram19_checked box27924_3_gram28_checked

private def box27924_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram17_right.bind (run row27924Orientation.signs 22 0x4375a574a17471547054a78154717031a1747154a7815471a174715454717154a78154717154547171545471))).map Grid.toRows)
private def box27924_3_gram37_run0 : Option (Grid 12) := box27924_3_gram37_run0Rows.map Grid.ofRows
private theorem box27924_3_gram37_run0_eq : (box27924_3_gram17_right.bind (run row27924Orientation.signs 22 0x4375a574a17471547054a78154717031a1747154a7815471a174715454717154a78154717154547171545471)) = box27924_3_gram37_run0 := by decide +kernel

private theorem box27924_3_gram37_run : box27924_3_gram17_right.bind (run row27924Orientation.signs 22 0x4375a574a17471547054a78154717031a1747154a7815471a174715454717154a78154717154547171545471) = box27924_3_gram37_run0 :=
  box27924_3_gram37_run0_eq

private def box27924_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram37_run0 0 0 3 7 (55367718770404) false).map Grid.toRows)
private def box27924_3_gram37_left : Option (Grid 12) := box27924_3_gram37_leftRows.map Grid.ofRows
private theorem box27924_3_gram37_left_eq : splitChild? row27924Orientation.signs box27924_3_gram37_run0 0 0 3 7 (55367718770404) false = box27924_3_gram37_left := by decide +kernel

private def box27924_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram37_run0 0 0 3 7 (55367718770404) true).map Grid.toRows)
private def box27924_3_gram37_right : Option (Grid 12) := box27924_3_gram37_rightRows.map Grid.ofRows
private theorem box27924_3_gram37_right_eq : splitChild? row27924Orientation.signs box27924_3_gram37_run0 0 0 3 7 (55367718770404) true = box27924_3_gram37_right := by decide +kernel

private def box27924_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram37_left.bind (run row27924Orientation.signs 29 0x321021a932b7a2b692b6b2a6b2739273ba53b753a253a35297819281534182703270215092303210827391732173807391434371507170313270))).map Grid.toRows)
private def box27924_3_gram38_run0 : Option (Grid 12) := box27924_3_gram38_run0Rows.map Grid.ofRows
private theorem box27924_3_gram38_run0_eq : (box27924_3_gram37_left.bind (run row27924Orientation.signs 29 0x321021a932b7a2b692b6b2a6b2739273ba53b753a253a35297819281534182703270215092303210827391732173807391434371507170313270)) = box27924_3_gram38_run0 := by decide +kernel

private theorem box27924_3_gram38_run : box27924_3_gram37_left.bind (run row27924Orientation.signs 29 0x321021a932b7a2b692b6b2a6b2739273ba53b753a253a35297819281534182703270215092303210827391732173807391434371507170313270) = box27924_3_gram38_run0 :=
  box27924_3_gram38_run0_eq

def box27924_3_gram38 : Tree 12 := .close 29 0x321021a932b7a2b692b6b2a6b2739273ba53b753a253a35297819281534182703270215092303210827391732173807391434371507170313270
private theorem box27924_3_gram38_checked : box27924_3_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box27924_3_gram38_run (by decide +kernel)

private def box27924_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram37_right.bind (run row27924Orientation.signs 32 0x103232712130321021a8a2b6a174715482732173ba53b253a352a781a28154718271534132702150a2b6a574a174715482738173ba53b253a352a781547153714371507170313270))).map Grid.toRows)
private def box27924_3_gram39_run0 : Option (Grid 12) := box27924_3_gram39_run0Rows.map Grid.ofRows
private theorem box27924_3_gram39_run0_eq : (box27924_3_gram37_right.bind (run row27924Orientation.signs 32 0x103232712130321021a8a2b6a174715482732173ba53b253a352a781a28154718271534132702150a2b6a574a174715482738173ba53b253a352a781547153714371507170313270)) = box27924_3_gram39_run0 := by decide +kernel

private def box27924_3_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram39_run0.bind (run row27924Orientation.signs 4 0x1032327121303210))).map Grid.toRows)
private def box27924_3_gram39_run32 : Option (Grid 12) := box27924_3_gram39_run32Rows.map Grid.ofRows
private theorem box27924_3_gram39_run32_eq : (box27924_3_gram39_run0.bind (run row27924Orientation.signs 4 0x1032327121303210)) = box27924_3_gram39_run32 := by decide +kernel

private theorem box27924_3_gram39_run : box27924_3_gram37_right.bind (run row27924Orientation.signs 36 0x103232712130321021a8a2b6a174715482732173ba53b253a352a781a28154718271534132702150a2b6a574a174715482738173ba53b253a352a781547153714371507170313270) = box27924_3_gram39_run32 :=
  run_from_eq row27924Orientation.signs 32 4 0x103232712130321021a8a2b6a174715482732173ba53b253a352a781a28154718271534132702150a2b6a574a174715482738173ba53b253a352a781547153714371507170313270 box27924_3_gram39_run0_eq (box27924_3_gram39_run32_eq)

def box27924_3_gram39 : Tree 12 := .close 36 0x103232712130321021a8a2b6a174715482732173ba53b253a352a781a28154718271534132702150a2b6a574a174715482738173ba53b253a352a781547153714371507170313270
private theorem box27924_3_gram39_checked : box27924_3_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram39_run (by decide +kernel)

def box27924_3_gram37 : Tree 12 := .split 22 0x4375a574a17471547054a78154717031a1747154a7815471a174715454717154a78154717154547171545471 3 7 (55367718770404) box27924_3_gram38 box27924_3_gram39
private theorem box27924_3_gram37_checked : box27924_3_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_3_gram37_run box27924_3_gram37_left_eq box27924_3_gram37_right_eq box27924_3_gram38_checked box27924_3_gram39_checked

def box27924_3_gram17 : Tree 12 := .split 1 0x9783 1 7 (-63937605559043) box27924_3_gram18 box27924_3_gram37
private theorem box27924_3_gram17_checked : box27924_3_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_3_gram17_run box27924_3_gram17_left_eq box27924_3_gram17_right_eq box27924_3_gram18_checked box27924_3_gram37_checked

private def box27924_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram16_right.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a5739573b27392738273b0738073b753ba902180321076b9a798739896b7b3973297a2b692b6b2a67095a084b79397839573b27392738273b07390738073b753a281ba902180321076b9739896b7b3977095a084b793978395738273b07390738073b75350212180321076b9739896b7b3977095b79397839573827390738073b7537053502121807398b39753977095b7939783957382738073b753705350217398b39753977095b793978395737398978376b97398978392838273b75373989783))).map Grid.toRows)
private def box27924_3_gram40_run0 : Option (Grid 12) := box27924_3_gram40_run0Rows.map Grid.ofRows
private theorem box27924_3_gram40_run0_eq : (box27924_3_gram16_right.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a5739573b27392738273b0738073b753ba902180321076b9a798739896b7b3973297a2b692b6b2a67095a084b79397839573b27392738273b07390738073b753a281ba902180321076b9739896b7b3977095a084b793978395738273b07390738073b75350212180321076b9739896b7b3977095b79397839573827390738073b7537053502121807398b39753977095b7939783957382738073b753705350217398b39753977095b793978395737398978376b97398978392838273b75373989783)) = box27924_3_gram40_run0 := by decide +kernel

private def box27924_3_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram40_run0.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a5739573b27392738273b0738073b753ba902180321076b9a798739896b7b3973297a2b692b6b2a67095a084b79397839573b27392738273b07390738073b753a281ba902180321076b9739896b7b3977095a084b793978395738273b07390738073b75350212180321076b9739896b7b3977095b79397839573827390738073b753))).map Grid.toRows)
private def box27924_3_gram40_run32 : Option (Grid 12) := box27924_3_gram40_run32Rows.map Grid.ofRows
private theorem box27924_3_gram40_run32_eq : (box27924_3_gram40_run0.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a5739573b27392738273b0738073b753ba902180321076b9a798739896b7b3973297a2b692b6b2a67095a084b79397839573b27392738273b07390738073b753a281ba902180321076b9739896b7b3977095a084b793978395738273b07390738073b75350212180321076b9739896b7b3977095b79397839573827390738073b753)) = box27924_3_gram40_run32 := by decide +kernel

private def box27924_3_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram40_run32.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a5739573b27392738273b0738073b753ba902180321076b9a798739896b7b3973297a2b692b6b2a67095a084b79397839573b27392738273b07390738073b753a281))).map Grid.toRows)
private def box27924_3_gram40_run64 : Option (Grid 12) := box27924_3_gram40_run64Rows.map Grid.ofRows
private theorem box27924_3_gram40_run64_eq : (box27924_3_gram40_run32.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a5739573b27392738273b0738073b753ba902180321076b9a798739896b7b3973297a2b692b6b2a67095a084b79397839573b27392738273b07390738073b753a281)) = box27924_3_gram40_run64 := by decide +kernel

private def box27924_3_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram40_run64.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a573))).map Grid.toRows)
private def box27924_3_gram40_run96 : Option (Grid 12) := box27924_3_gram40_run96Rows.map Grid.ofRows
private theorem box27924_3_gram40_run96_eq : (box27924_3_gram40_run64.bind (run row27924Orientation.signs 32 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a573)) = box27924_3_gram40_run96 := by decide +kernel

private def box27924_3_gram40_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram40_run96.bind (run row27924Orientation.signs 2 0x321021a8))).map Grid.toRows)
private def box27924_3_gram40_run128 : Option (Grid 12) := box27924_3_gram40_run128Rows.map Grid.ofRows
private theorem box27924_3_gram40_run128_eq : (box27924_3_gram40_run96.bind (run row27924Orientation.signs 2 0x321021a8)) = box27924_3_gram40_run128 := by decide +kernel

private theorem box27924_3_gram40_run : box27924_3_gram16_right.bind (run row27924Orientation.signs 130 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a5739573b27392738273b0738073b753ba902180321076b9a798739896b7b3973297a2b692b6b2a67095a084b79397839573b27392738273b07390738073b753a281ba902180321076b9739896b7b3977095a084b793978395738273b07390738073b75350212180321076b9739896b7b3977095b79397839573827390738073b7537053502121807398b39753977095b7939783957382738073b753705350217398b39753977095b793978395737398978376b97398978392838273b75373989783) = box27924_3_gram40_run128 :=
  run_from_eq row27924Orientation.signs 32 98 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a5739573b27392738273b0738073b753ba902180321076b9a798739896b7b3973297a2b692b6b2a67095a084b79397839573b27392738273b07390738073b753a281ba902180321076b9739896b7b3977095a084b793978395738273b07390738073b75350212180321076b9739896b7b3977095b79397839573827390738073b7537053502121807398b39753977095b7939783957382738073b753705350217398b39753977095b793978395737398978376b97398978392838273b75373989783 box27924_3_gram40_run0_eq (run_from_eq row27924Orientation.signs 32 66 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a5739573b27392738273b0738073b753ba902180321076b9a798739896b7b3973297a2b692b6b2a67095a084b79397839573b27392738273b07390738073b753a281ba902180321076b9739896b7b3977095a084b793978395738273b07390738073b75350212180321076b9739896b7b3977095b79397839573827390738073b753 box27924_3_gram40_run32_eq (run_from_eq row27924Orientation.signs 32 34 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a5739573b27392738273b0738073b753ba902180321076b9a798739896b7b3973297a2b692b6b2a67095a084b79397839573b27392738273b07390738073b753a281 box27924_3_gram40_run64_eq (run_from_eq row27924Orientation.signs 32 2 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a573 box27924_3_gram40_run96_eq (box27924_3_gram40_run128_eq))))

def box27924_3_gram40 : Tree 12 := .close 130 0x321021a882973297a2b692b6b2a6b27392738273a2812130321096ba329792b6b2a6ba62a281ba902130321096b7b3973297a2b692b6b2a6a295a084a574b7939783a5739573b27392738273b0738073b753ba902180321076b9a798739896b7b3973297a2b692b6b2a67095a084b79397839573b27392738273b07390738073b753a281ba902180321076b9739896b7b3977095a084b793978395738273b07390738073b75350212180321076b9739896b7b3977095b79397839573827390738073b7537053502121807398b39753977095b7939783957382738073b753705350217398b39753977095b793978395737398978376b97398978392838273b75373989783
private theorem box27924_3_gram40_checked : box27924_3_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram40_run (by decide +kernel)

def box27924_3_gram16 : Tree 12 := .split 2 0x73985471 3 7 (93907172384166) box27924_3_gram17 box27924_3_gram40
theorem box27924_3_gram16_checked : box27924_3_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_3_gram16_run box27924_3_gram16_left_eq box27924_3_gram16_right_eq box27924_3_gram17_checked box27924_3_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
