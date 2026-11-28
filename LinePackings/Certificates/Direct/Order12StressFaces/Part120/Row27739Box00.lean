module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27739_0_start : Option (Grid 12) := box27739_0_startRows.map Grid.ofRows
private theorem box27739_0_start_eq : (some (angleStart row27739Pattern row27739Cuts (203787883138514, 204157319045446))) = box27739_0_start := by decide +kernel

private def box27739_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_0_start.bind (run row27739Orientation.signs 32 0x84a7b1a7a187a8b480a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b781a75184a7a187a8b4b184a75184a7b1a7a187a8b4b7a4a75184a7a187a8b4a75184a7a187a8b4a871a75184a7a187a751a1877054a871a75150213210a1877395a785a875a8b4a052857184718541))).map Grid.toRows)
private def box27739_0_gram0_run0 : Option (Grid 12) := box27739_0_gram0_run0Rows.map Grid.ofRows
private theorem box27739_0_gram0_run0_eq : (box27739_0_start.bind (run row27739Orientation.signs 32 0x84a7b1a7a187a8b480a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b781a75184a7a187a8b4b184a75184a7b1a7a187a8b4b7a4a75184a7a187a8b4a75184a7a187a8b4a871a75184a7a187a751a1877054a871a75150213210a1877395a785a875a8b4a052857184718541)) = box27739_0_gram0_run0 := by decide +kernel

private def box27739_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_0_gram0_run0.bind (run row27739Orientation.signs 25 0x84a7b1a7a187a8b480a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b781a75184a7a187a8b4b184a75184a7))).map Grid.toRows)
private def box27739_0_gram0_run32 : Option (Grid 12) := box27739_0_gram0_run32Rows.map Grid.ofRows
private theorem box27739_0_gram0_run32_eq : (box27739_0_gram0_run0.bind (run row27739Orientation.signs 25 0x84a7b1a7a187a8b480a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b781a75184a7a187a8b4b184a75184a7)) = box27739_0_gram0_run32 := by decide +kernel

private theorem box27739_0_gram0_run : box27739_0_start.bind (run row27739Orientation.signs 57 0x84a7b1a7a187a8b480a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b781a75184a7a187a8b4b184a75184a7b1a7a187a8b4b7a4a75184a7a187a8b4a75184a7a187a8b4a871a75184a7a187a751a1877054a871a75150213210a1877395a785a875a8b4a052857184718541) = box27739_0_gram0_run32 :=
  run_from_eq row27739Orientation.signs 32 25 0x84a7b1a7a187a8b480a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b781a75184a7a187a8b4b184a75184a7b1a7a187a8b4b7a4a75184a7a187a8b4a75184a7a187a8b4a871a75184a7a187a751a1877054a871a75150213210a1877395a785a875a8b4a052857184718541 box27739_0_gram0_run0_eq (box27739_0_gram0_run32_eq)

private def box27739_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_0_gram0_run32 0 0 0 7 (104144147652289) false).map Grid.toRows)
private def box27739_0_gram0_left : Option (Grid 12) := box27739_0_gram0_leftRows.map Grid.ofRows
private theorem box27739_0_gram0_left_eq : splitChild? row27739Orientation.signs box27739_0_gram0_run32 0 0 0 7 (104144147652289) false = box27739_0_gram0_left := by decide +kernel

private def box27739_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_0_gram0_run32 0 0 0 7 (104144147652289) true).map Grid.toRows)
private def box27739_0_gram0_right : Option (Grid 12) := box27739_0_gram0_rightRows.map Grid.ofRows
private theorem box27739_0_gram0_right_eq : splitChild? row27739Orientation.signs box27739_0_gram0_run32 0 0 0 7 (104144147652289) true = box27739_0_gram0_right := by decide +kernel

private def box27739_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_0_gram0_left.bind (run row27739Orientation.signs 9 0x80718031817080a4a08470838073a8717310))).map Grid.toRows)
private def box27739_0_gram1_run0 : Option (Grid 12) := box27739_0_gram1_run0Rows.map Grid.ofRows
private theorem box27739_0_gram1_run0_eq : (box27739_0_gram0_left.bind (run row27739Orientation.signs 9 0x80718031817080a4a08470838073a8717310)) = box27739_0_gram1_run0 := by decide +kernel

private theorem box27739_0_gram1_run : box27739_0_gram0_left.bind (run row27739Orientation.signs 9 0x80718031817080a4a08470838073a8717310) = box27739_0_gram1_run0 :=
  box27739_0_gram1_run0_eq

def box27739_0_gram1 : Tree 12 := .close 9 0x80718031817080a4a08470838073a8717310
private theorem box27739_0_gram1_checked : box27739_0_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box27739_0_gram1_run (by decide +kernel)

private def box27739_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_0_gram0_right.bind (run row27739Orientation.signs 32 0x76ba65ba84a7b1a7b695a8b4b7a4b18460536072b781b571a75165ba84a7b1a7a187a8b4b7a4b184b781b571a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7814271a751213084a7b1a7a187a8b4b7a4b781a751325084a7b1a7a187a8b49053b7815071a751))).map Grid.toRows)
private def box27739_0_gram2_run0 : Option (Grid 12) := box27739_0_gram2_run0Rows.map Grid.ofRows
private theorem box27739_0_gram2_run0_eq : (box27739_0_gram0_right.bind (run row27739Orientation.signs 32 0x76ba65ba84a7b1a7b695a8b4b7a4b18460536072b781b571a75165ba84a7b1a7a187a8b4b7a4b184b781b571a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7814271a751213084a7b1a7a187a8b4b7a4b781a751325084a7b1a7a187a8b49053b7815071a751)) = box27739_0_gram2_run0 := by decide +kernel

private def box27739_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_0_gram2_run0.bind (run row27739Orientation.signs 32 0x76ba65ba84a7b1a7b695a8b4b7a4b18460536072b781b571a75165ba84a7b1a7a187a8b4b7a4b184b781b571a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b781))).map Grid.toRows)
private def box27739_0_gram2_run32 : Option (Grid 12) := box27739_0_gram2_run32Rows.map Grid.ofRows
private theorem box27739_0_gram2_run32_eq : (box27739_0_gram2_run0.bind (run row27739Orientation.signs 32 0x76ba65ba84a7b1a7b695a8b4b7a4b18460536072b781b571a75165ba84a7b1a7a187a8b4b7a4b184b781b571a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b781)) = box27739_0_gram2_run32 := by decide +kernel

private def box27739_0_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_0_gram2_run32.bind (run row27739Orientation.signs 31 0x76ba65ba84a7b1a7b695a8b4b7a4b18460536072b781b571a75165ba84a7b1a7a187a8b4b7a4b184b781b571a75184a7b1a7a187a8b4b7a4b781a75184a7))).map Grid.toRows)
private def box27739_0_gram2_run64 : Option (Grid 12) := box27739_0_gram2_run64Rows.map Grid.ofRows
private theorem box27739_0_gram2_run64_eq : (box27739_0_gram2_run32.bind (run row27739Orientation.signs 31 0x76ba65ba84a7b1a7b695a8b4b7a4b18460536072b781b571a75165ba84a7b1a7a187a8b4b7a4b184b781b571a75184a7b1a7a187a8b4b7a4b781a75184a7)) = box27739_0_gram2_run64 := by decide +kernel

private theorem box27739_0_gram2_run : box27739_0_gram0_right.bind (run row27739Orientation.signs 95 0x76ba65ba84a7b1a7b695a8b4b7a4b18460536072b781b571a75165ba84a7b1a7a187a8b4b7a4b184b781b571a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7814271a751213084a7b1a7a187a8b4b7a4b781a751325084a7b1a7a187a8b49053b7815071a751) = box27739_0_gram2_run64 :=
  run_from_eq row27739Orientation.signs 32 63 0x76ba65ba84a7b1a7b695a8b4b7a4b18460536072b781b571a75165ba84a7b1a7a187a8b4b7a4b184b781b571a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7814271a751213084a7b1a7a187a8b4b7a4b781a751325084a7b1a7a187a8b49053b7815071a751 box27739_0_gram2_run0_eq (run_from_eq row27739Orientation.signs 32 31 0x76ba65ba84a7b1a7b695a8b4b7a4b18460536072b781b571a75165ba84a7b1a7a187a8b4b7a4b184b781b571a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b781 box27739_0_gram2_run32_eq (box27739_0_gram2_run64_eq))

private def box27739_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_0_gram2_run64 0 0 0 7 (141186451478807) false).map Grid.toRows)
private def box27739_0_gram2_left : Option (Grid 12) := box27739_0_gram2_leftRows.map Grid.ofRows
private theorem box27739_0_gram2_left_eq : splitChild? row27739Orientation.signs box27739_0_gram2_run64 0 0 0 7 (141186451478807) false = box27739_0_gram2_left := by decide +kernel

private def box27739_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_0_gram2_run64 0 0 0 7 (141186451478807) true).map Grid.toRows)
private def box27739_0_gram2_right : Option (Grid 12) := box27739_0_gram2_rightRows.map Grid.ofRows
private theorem box27739_0_gram2_right_eq : splitChild? row27739Orientation.signs box27739_0_gram2_run64 0 0 0 7 (141186451478807) true = box27739_0_gram2_right := by decide +kernel

private def box27739_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_0_gram2_left.bind (run row27739Orientation.signs 7 0xb0846053a940b0a480a4b084a084))).map Grid.toRows)
private def box27739_0_gram3_run0 : Option (Grid 12) := box27739_0_gram3_run0Rows.map Grid.ofRows
private theorem box27739_0_gram3_run0_eq : (box27739_0_gram2_left.bind (run row27739Orientation.signs 7 0xb0846053a940b0a480a4b084a084)) = box27739_0_gram3_run0 := by decide +kernel

private theorem box27739_0_gram3_run : box27739_0_gram2_left.bind (run row27739Orientation.signs 7 0xb0846053a940b0a480a4b084a084) = box27739_0_gram3_run0 :=
  box27739_0_gram3_run0_eq

private def box27739_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_0_gram3_run0 0 0 0 7 (122665299565548) false).map Grid.toRows)
private def box27739_0_gram3_left : Option (Grid 12) := box27739_0_gram3_leftRows.map Grid.ofRows
private theorem box27739_0_gram3_left_eq : splitChild? row27739Orientation.signs box27739_0_gram3_run0 0 0 0 7 (122665299565548) false = box27739_0_gram3_left := by decide +kernel

private def box27739_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_0_gram3_run0 0 0 0 7 (122665299565548) true).map Grid.toRows)
private def box27739_0_gram3_right : Option (Grid 12) := box27739_0_gram3_rightRows.map Grid.ofRows
private theorem box27739_0_gram3_right_eq : splitChild? row27739Orientation.signs box27739_0_gram3_run0 0 0 0 7 (122665299565548) true = box27739_0_gram3_right := by decide +kernel

private def box27739_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_0_gram3_left.bind (run row27739Orientation.signs 22 0x32b7b387b287b7a6b2a6a296738686a5a274b6739253425386727632653243718271b3708270327076207310))).map Grid.toRows)
private def box27739_0_gram4_run0 : Option (Grid 12) := box27739_0_gram4_run0Rows.map Grid.ofRows
private theorem box27739_0_gram4_run0_eq : (box27739_0_gram3_left.bind (run row27739Orientation.signs 22 0x32b7b387b287b7a6b2a6a296738686a5a274b6739253425386727632653243718271b3708270327076207310)) = box27739_0_gram4_run0 := by decide +kernel

private theorem box27739_0_gram4_run : box27739_0_gram3_left.bind (run row27739Orientation.signs 22 0x32b7b387b287b7a6b2a6a296738686a5a274b6739253425386727632653243718271b3708270327076207310) = box27739_0_gram4_run0 :=
  box27739_0_gram4_run0_eq

def box27739_0_gram4 : Tree 12 := .close 22 0x32b7b387b287b7a6b2a6a296738686a5a274b6739253425386727632653243718271b3708270327076207310
private theorem box27739_0_gram4_checked : box27739_0_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box27739_0_gram4_run (by decide +kernel)

private def box27739_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_0_gram3_right.bind (run row27739Orientation.signs 8 0x71a661a5617476326532327076207310))).map Grid.toRows)
private def box27739_0_gram5_run0 : Option (Grid 12) := box27739_0_gram5_run0Rows.map Grid.ofRows
private theorem box27739_0_gram5_run0_eq : (box27739_0_gram3_right.bind (run row27739Orientation.signs 8 0x71a661a5617476326532327076207310)) = box27739_0_gram5_run0 := by decide +kernel

private theorem box27739_0_gram5_run : box27739_0_gram3_right.bind (run row27739Orientation.signs 8 0x71a661a5617476326532327076207310) = box27739_0_gram5_run0 :=
  box27739_0_gram5_run0_eq

def box27739_0_gram5 : Tree 12 := .close 8 0x71a661a5617476326532327076207310
private theorem box27739_0_gram5_checked : box27739_0_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27739_0_gram5_run (by decide +kernel)

def box27739_0_gram3 : Tree 12 := .split 7 0xb0846053a940b0a480a4b084a084 0 7 (122665299565548) box27739_0_gram4 box27739_0_gram5
private theorem box27739_0_gram3_checked : box27739_0_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27739_0_gram3_run box27739_0_gram3_left_eq box27739_0_gram3_right_eq box27739_0_gram4_checked box27739_0_gram5_checked

private def box27739_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_0_gram2_right.bind (run row27739Orientation.signs 20 0x9650954065ba50a6a084b67390536053607276326532b781a871b571b37150714071327076207310))).map Grid.toRows)
private def box27739_0_gram6_run0 : Option (Grid 12) := box27739_0_gram6_run0Rows.map Grid.ofRows
private theorem box27739_0_gram6_run0_eq : (box27739_0_gram2_right.bind (run row27739Orientation.signs 20 0x9650954065ba50a6a084b67390536053607276326532b781a871b571b37150714071327076207310)) = box27739_0_gram6_run0 := by decide +kernel

private theorem box27739_0_gram6_run : box27739_0_gram2_right.bind (run row27739Orientation.signs 20 0x9650954065ba50a6a084b67390536053607276326532b781a871b571b37150714071327076207310) = box27739_0_gram6_run0 :=
  box27739_0_gram6_run0_eq

def box27739_0_gram6 : Tree 12 := .close 20 0x9650954065ba50a6a084b67390536053607276326532b781a871b571b37150714071327076207310
private theorem box27739_0_gram6_checked : box27739_0_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box27739_0_gram6_run (by decide +kernel)

def box27739_0_gram2 : Tree 12 := .split 95 0x76ba65ba84a7b1a7b695a8b4b7a4b18460536072b781b571a75165ba84a7b1a7a187a8b4b7a4b184b781b571a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b7a4b781a75184a7b1a7a187a8b4b7814271a751213084a7b1a7a187a8b4b7a4b781a751325084a7b1a7a187a8b49053b7815071a751 0 7 (141186451478807) box27739_0_gram3 box27739_0_gram6
private theorem box27739_0_gram2_checked : box27739_0_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_0_gram2_run box27739_0_gram2_left_eq box27739_0_gram2_right_eq box27739_0_gram3_checked box27739_0_gram6_checked

def box27739_0_gram0 : Tree 12 := .split 57 0x84a7b1a7a187a8b480a4b781a75184a7b1a7a187a8b4b781a75184a7b1a7a187a8b4b781a75184a7a187a8b4b184a75184a7b1a7a187a8b4b7a4a75184a7a187a8b4a75184a7a187a8b4a871a75184a7a187a751a1877054a871a75150213210a1877395a785a875a8b4a052857184718541 0 7 (104144147652289) box27739_0_gram1 box27739_0_gram2
private theorem box27739_0_gram0_checked : box27739_0_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_0_start = true :=
  Tree.checkToFrom_split_eq box27739_0_gram0_run box27739_0_gram0_left_eq box27739_0_gram0_right_eq box27739_0_gram1_checked box27739_0_gram2_checked

def box27739_0 : CoherenceTree 12 := .box box27739_0_gram0

theorem box27739_0_checked : box27739_0.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27739_0_gram0)
    box27739_0_start_eq box27739_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
