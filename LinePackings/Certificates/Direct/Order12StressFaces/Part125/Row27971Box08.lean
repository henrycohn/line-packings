module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27971 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27971_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27971Pattern row27971Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27971_8_start : Option (Grid 12) := box27971_8_startRows.map Grid.ofRows
private theorem box27971_8_start_eq : (some (angleStart row27971Pattern row27971Cuts (207851678114774, 208221114021707))) = box27971_8_start := by decide +kernel

private def box27971_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_8_start.bind (run row27971Orientation.signs 9 0x82b3321063b861b8b1988593b09321303210))).map Grid.toRows)
private def box27971_8_gram0_run0 : Option (Grid 12) := box27971_8_gram0_run0Rows.map Grid.ofRows
private theorem box27971_8_gram0_run0_eq : (box27971_8_start.bind (run row27971Orientation.signs 9 0x82b3321063b861b8b1988593b09321303210)) = box27971_8_gram0_run0 := by decide +kernel

private theorem box27971_8_gram0_run : box27971_8_start.bind (run row27971Orientation.signs 9 0x82b3321063b861b8b1988593b09321303210) = box27971_8_gram0_run0 :=
  box27971_8_gram0_run0_eq

private def box27971_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_8_gram0_run0 0 0 1 11 (94509924086677) false).map Grid.toRows)
private def box27971_8_gram0_left : Option (Grid 12) := box27971_8_gram0_leftRows.map Grid.ofRows
private theorem box27971_8_gram0_left_eq : splitChild? row27971Orientation.signs box27971_8_gram0_run0 0 0 1 11 (94509924086677) false = box27971_8_gram0_left := by decide +kernel

private def box27971_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_8_gram0_run0 0 0 1 11 (94509924086677) true).map Grid.toRows)
private def box27971_8_gram0_right : Option (Grid 12) := box27971_8_gram0_rightRows.map Grid.ofRows
private theorem box27971_8_gram0_right_eq : splitChild? row27971Orientation.signs box27971_8_gram0_run0 0 0 1 11 (94509924086677) true = box27971_8_gram0_right := by decide +kernel

private def box27971_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_8_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27971_8_gram1_run0 : Option (Grid 12) := box27971_8_gram1_run0Rows.map Grid.ofRows
private theorem box27971_8_gram1_run0_eq : (box27971_8_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3)) = box27971_8_gram1_run0 := by decide +kernel

private theorem box27971_8_gram1_run : box27971_8_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3) = box27971_8_gram1_run0 :=
  box27971_8_gram1_run0_eq

private def box27971_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_8_gram1_run0 0 0 1 11 (60002947245887) false).map Grid.toRows)
private def box27971_8_gram1_left : Option (Grid 12) := box27971_8_gram1_leftRows.map Grid.ofRows
private theorem box27971_8_gram1_left_eq : splitChild? row27971Orientation.signs box27971_8_gram1_run0 0 0 1 11 (60002947245887) false = box27971_8_gram1_left := by decide +kernel

private def box27971_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_8_gram1_run0 0 0 1 11 (60002947245887) true).map Grid.toRows)
private def box27971_8_gram1_right : Option (Grid 12) := box27971_8_gram1_rightRows.map Grid.ofRows
private theorem box27971_8_gram1_right_eq : splitChild? row27971Orientation.signs box27971_8_gram1_run0 0 0 1 11 (60002947245887) true = box27971_8_gram1_right := by decide +kernel

private def box27971_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_8_gram1_left.bind (run row27971Orientation.signs 32 0x8062603232b160818271b261826121306320321032b661b3637232b17681b26161802180321073b871b482b3b781608180312180b210321061a882b38193b45343b1439161b021b0b21091b380b3b451b031))).map Grid.toRows)
private def box27971_8_gram2_run0 : Option (Grid 12) := box27971_8_gram2_run0Rows.map Grid.ofRows
private theorem box27971_8_gram2_run0_eq : (box27971_8_gram1_left.bind (run row27971Orientation.signs 32 0x8062603232b160818271b261826121306320321032b661b3637232b17681b26161802180321073b871b482b3b781608180312180b210321061a882b38193b45343b1439161b021b0b21091b380b3b451b031)) = box27971_8_gram2_run0 := by decide +kernel

private def box27971_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_8_gram2_run0.bind (run row27971Orientation.signs 9 0x8062603232b160818271b261826121306320))).map Grid.toRows)
private def box27971_8_gram2_run32 : Option (Grid 12) := box27971_8_gram2_run32Rows.map Grid.ofRows
private theorem box27971_8_gram2_run32_eq : (box27971_8_gram2_run0.bind (run row27971Orientation.signs 9 0x8062603232b160818271b261826121306320)) = box27971_8_gram2_run32 := by decide +kernel

private theorem box27971_8_gram2_run : box27971_8_gram1_left.bind (run row27971Orientation.signs 41 0x8062603232b160818271b261826121306320321032b661b3637232b17681b26161802180321073b871b482b3b781608180312180b210321061a882b38193b45343b1439161b021b0b21091b380b3b451b031) = box27971_8_gram2_run32 :=
  run_from_eq row27971Orientation.signs 32 9 0x8062603232b160818271b261826121306320321032b661b3637232b17681b26161802180321073b871b482b3b781608180312180b210321061a882b38193b45343b1439161b021b0b21091b380b3b451b031 box27971_8_gram2_run0_eq (box27971_8_gram2_run32_eq)

def box27971_8_gram2 : Tree 12 := .close 41 0x8062603232b160818271b261826121306320321032b661b3637232b17681b26161802180321073b871b482b3b781608180312180b210321061a882b38193b45343b1439161b021b0b21091b380b3b451b031
private theorem box27971_8_gram2_checked : box27971_8_gram2.checkToFrom row27971Orientation.signs (fun _ => false) box27971_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27971_8_gram2_run (by decide +kernel)

private def box27971_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_8_gram1_right.bind (run row27971Orientation.signs 19 0x529775b1b781927121b05210a39575b4b27495b391b381b361b3504353b143b1b781b451b031))).map Grid.toRows)
private def box27971_8_gram3_run0 : Option (Grid 12) := box27971_8_gram3_run0Rows.map Grid.ofRows
private theorem box27971_8_gram3_run0_eq : (box27971_8_gram1_right.bind (run row27971Orientation.signs 19 0x529775b1b781927121b05210a39575b4b27495b391b381b361b3504353b143b1b781b451b031)) = box27971_8_gram3_run0 := by decide +kernel

private theorem box27971_8_gram3_run : box27971_8_gram1_right.bind (run row27971Orientation.signs 19 0x529775b1b781927121b05210a39575b4b27495b391b381b361b3504353b143b1b781b451b031) = box27971_8_gram3_run0 :=
  box27971_8_gram3_run0_eq

private def box27971_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_8_gram3_run0 0 0 1 11 (77256435666282) false).map Grid.toRows)
private def box27971_8_gram3_left : Option (Grid 12) := box27971_8_gram3_leftRows.map Grid.ofRows
private theorem box27971_8_gram3_left_eq : splitChild? row27971Orientation.signs box27971_8_gram3_run0 0 0 1 11 (77256435666282) false = box27971_8_gram3_left := by decide +kernel

private def box27971_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_8_gram3_run0 0 0 1 11 (77256435666282) true).map Grid.toRows)
private def box27971_8_gram3_right : Option (Grid 12) := box27971_8_gram3_rightRows.map Grid.ofRows
private theorem box27971_8_gram3_right_eq : splitChild? row27971Orientation.signs box27971_8_gram3_run0 0 0 1 11 (77256435666282) true = box27971_8_gram3_right := by decide +kernel

private def box27971_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_8_gram3_left.bind (run row27971Orientation.signs 14 0xb26161b021b0b21061a8b2a6a19494b3a253ba4343b1b451b0313210))).map Grid.toRows)
private def box27971_8_gram4_run0 : Option (Grid 12) := box27971_8_gram4_run0Rows.map Grid.ofRows
private theorem box27971_8_gram4_run0_eq : (box27971_8_gram3_left.bind (run row27971Orientation.signs 14 0xb26161b021b0b21061a8b2a6a19494b3a253ba4343b1b451b0313210)) = box27971_8_gram4_run0 := by decide +kernel

private theorem box27971_8_gram4_run : box27971_8_gram3_left.bind (run row27971Orientation.signs 14 0xb26161b021b0b21061a8b2a6a19494b3a253ba4343b1b451b0313210) = box27971_8_gram4_run0 :=
  box27971_8_gram4_run0_eq

def box27971_8_gram4 : Tree 12 := .close 14 0xb26161b021b0b21061a8b2a6a19494b3a253ba4343b1b451b0313210
private theorem box27971_8_gram4_checked : box27971_8_gram4.checkToFrom row27971Orientation.signs (fun _ => false) box27971_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27971_8_gram4_run (by decide +kernel)

private def box27971_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_8_gram3_right.bind (run row27971Orientation.signs 21 0xb162b2818271826161b021b0b21061a8b2a6a19494b391b381b3a253ba4353b143b160b1b451b0313210))).map Grid.toRows)
private def box27971_8_gram5_run0 : Option (Grid 12) := box27971_8_gram5_run0Rows.map Grid.ofRows
private theorem box27971_8_gram5_run0_eq : (box27971_8_gram3_right.bind (run row27971Orientation.signs 21 0xb162b2818271826161b021b0b21061a8b2a6a19494b391b381b3a253ba4353b143b160b1b451b0313210)) = box27971_8_gram5_run0 := by decide +kernel

private theorem box27971_8_gram5_run : box27971_8_gram3_right.bind (run row27971Orientation.signs 21 0xb162b2818271826161b021b0b21061a8b2a6a19494b391b381b3a253ba4353b143b160b1b451b0313210) = box27971_8_gram5_run0 :=
  box27971_8_gram5_run0_eq

def box27971_8_gram5 : Tree 12 := .close 21 0xb162b2818271826161b021b0b21061a8b2a6a19494b391b381b3a253ba4353b143b160b1b451b0313210
private theorem box27971_8_gram5_checked : box27971_8_gram5.checkToFrom row27971Orientation.signs (fun _ => false) box27971_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27971_8_gram5_run (by decide +kernel)

def box27971_8_gram3 : Tree 12 := .split 19 0x529775b1b781927121b05210a39575b4b27495b391b381b361b3504353b143b1b781b451b031 1 11 (77256435666282) box27971_8_gram4 box27971_8_gram5
private theorem box27971_8_gram3_checked : box27971_8_gram3.checkToFrom row27971Orientation.signs (fun _ => false) box27971_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27971_8_gram3_run box27971_8_gram3_left_eq box27971_8_gram3_right_eq box27971_8_gram4_checked box27971_8_gram5_checked

def box27971_8_gram1 : Tree 12 := .split 2 0x91b881b3 1 11 (60002947245887) box27971_8_gram2 box27971_8_gram3
private theorem box27971_8_gram1_checked : box27971_8_gram1.checkToFrom row27971Orientation.signs (fun _ => false) box27971_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27971_8_gram1_run box27971_8_gram1_left_eq box27971_8_gram1_right_eq box27971_8_gram2_checked box27971_8_gram3_checked

private def box27971_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_8_gram0_right.bind (run row27971Orientation.signs 32 0x21b6b25361828271534161b021b0321052872187b2a682a686b4ba84b064b15485b381b384b153b143b140b1a2818271b4517541b03121b064a8b2a686b471b460b4ba84a184b15481b3a25384b1b4515341b03143b864a852975287a395b15495b385b384b143b1b78192718271b4517541534143b871b4b15475b143b1b781b451b74171b4b154b45175b4b15464b3b781b451))).map Grid.toRows)
private def box27971_8_gram6_run0 : Option (Grid 12) := box27971_8_gram6_run0Rows.map Grid.ofRows
private theorem box27971_8_gram6_run0_eq : (box27971_8_gram0_right.bind (run row27971Orientation.signs 32 0x21b6b25361828271534161b021b0321052872187b2a682a686b4ba84b064b15485b381b384b153b143b140b1a2818271b4517541b03121b064a8b2a686b471b460b4ba84a184b15481b3a25384b1b4515341b03143b864a852975287a395b15495b385b384b143b1b78192718271b4517541534143b871b4b15475b143b1b781b451b74171b4b154b45175b4b15464b3b781b451)) = box27971_8_gram6_run0 := by decide +kernel

private def box27971_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_8_gram6_run0.bind (run row27971Orientation.signs 32 0x21b6b25361828271534161b021b0321052872187b2a682a686b4ba84b064b15485b381b384b153b143b140b1a2818271b4517541b03121b064a8b2a686b471b460b4ba84a184b15481b3a25384b1b4515341b031))).map Grid.toRows)
private def box27971_8_gram6_run32 : Option (Grid 12) := box27971_8_gram6_run32Rows.map Grid.ofRows
private theorem box27971_8_gram6_run32_eq : (box27971_8_gram6_run0.bind (run row27971Orientation.signs 32 0x21b6b25361828271534161b021b0321052872187b2a682a686b4ba84b064b15485b381b384b153b143b140b1a2818271b4517541b03121b064a8b2a686b471b460b4ba84a184b15481b3a25384b1b4515341b031)) = box27971_8_gram6_run32 := by decide +kernel

private def box27971_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_8_gram6_run32.bind (run row27971Orientation.signs 10 0x21b6b25361828271534161b021b0321052872187))).map Grid.toRows)
private def box27971_8_gram6_run64 : Option (Grid 12) := box27971_8_gram6_run64Rows.map Grid.ofRows
private theorem box27971_8_gram6_run64_eq : (box27971_8_gram6_run32.bind (run row27971Orientation.signs 10 0x21b6b25361828271534161b021b0321052872187)) = box27971_8_gram6_run64 := by decide +kernel

private theorem box27971_8_gram6_run : box27971_8_gram0_right.bind (run row27971Orientation.signs 74 0x21b6b25361828271534161b021b0321052872187b2a682a686b4ba84b064b15485b381b384b153b143b140b1a2818271b4517541b03121b064a8b2a686b471b460b4ba84a184b15481b3a25384b1b4515341b03143b864a852975287a395b15495b385b384b143b1b78192718271b4517541534143b871b4b15475b143b1b781b451b74171b4b154b45175b4b15464b3b781b451) = box27971_8_gram6_run64 :=
  run_from_eq row27971Orientation.signs 32 42 0x21b6b25361828271534161b021b0321052872187b2a682a686b4ba84b064b15485b381b384b153b143b140b1a2818271b4517541b03121b064a8b2a686b471b460b4ba84a184b15481b3a25384b1b4515341b03143b864a852975287a395b15495b385b384b143b1b78192718271b4517541534143b871b4b15475b143b1b781b451b74171b4b154b45175b4b15464b3b781b451 box27971_8_gram6_run0_eq (run_from_eq row27971Orientation.signs 32 10 0x21b6b25361828271534161b021b0321052872187b2a682a686b4ba84b064b15485b381b384b153b143b140b1a2818271b4517541b03121b064a8b2a686b471b460b4ba84a184b15481b3a25384b1b4515341b031 box27971_8_gram6_run32_eq (box27971_8_gram6_run64_eq))

def box27971_8_gram6 : Tree 12 := .close 74 0x21b6b25361828271534161b021b0321052872187b2a682a686b4ba84b064b15485b381b384b153b143b140b1a2818271b4517541b03121b064a8b2a686b471b460b4ba84a184b15481b3a25384b1b4515341b03143b864a852975287a395b15495b385b384b143b1b78192718271b4517541534143b871b4b15475b143b1b781b451b74171b4b154b45175b4b15464b3b781b451
private theorem box27971_8_gram6_checked : box27971_8_gram6.checkToFrom row27971Orientation.signs (fun _ => false) box27971_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box27971_8_gram6_run (by decide +kernel)

def box27971_8_gram0 : Tree 12 := .split 9 0x82b3321063b861b8b1988593b09321303210 1 11 (94509924086677) box27971_8_gram1 box27971_8_gram6
private theorem box27971_8_gram0_checked : box27971_8_gram0.checkToFrom row27971Orientation.signs (fun _ => false) box27971_8_start = true :=
  Tree.checkToFrom_split_eq box27971_8_gram0_run box27971_8_gram0_left_eq box27971_8_gram0_right_eq box27971_8_gram1_checked box27971_8_gram6_checked

def box27971_8 : CoherenceTree 12 := .box box27971_8_gram0

theorem box27971_8_checked : box27971_8.withAngles row27971Pattern row27971Orientation.signs row27971Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27971Pattern) (s := row27971Orientation.signs) (cuts := row27971Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27971_8_gram0)
    box27971_8_start_eq box27971_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
