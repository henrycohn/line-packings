module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box03.Bounds

/-! # Gram checks for row 27773 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_3_gram22_run : box27773_3_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_3_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_3_gram0_right

private def box27773_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram0_right 0 0 1 2 (83458715433106) false).map Grid.toRows)
private def box27773_3_gram22_left : Option (Grid 12) := box27773_3_gram22_leftRows.map Grid.ofRows
private theorem box27773_3_gram22_left_eq : splitChild? row27773Orientation.signs box27773_3_gram0_right 0 0 1 2 (83458715433106) false = box27773_3_gram22_left := by decide +kernel

private def box27773_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram0_right 0 0 1 2 (83458715433106) true).map Grid.toRows)
private def box27773_3_gram22_right : Option (Grid 12) := box27773_3_gram22_rightRows.map Grid.ofRows
private theorem box27773_3_gram22_right_eq : splitChild? row27773Orientation.signs box27773_3_gram0_right 0 0 1 2 (83458715433106) true = box27773_3_gram22_right := by decide +kernel

private def box27773_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram22_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_3_gram23_run0 : Option (Grid 12) := box27773_3_gram23_run0Rows.map Grid.ofRows
private theorem box27773_3_gram23_run0_eq : (box27773_3_gram22_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_3_gram23_run0 := by decide +kernel

private theorem box27773_3_gram23_run : box27773_3_gram22_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_3_gram23_run0 :=
  box27773_3_gram23_run0_eq

private def box27773_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram23_run0 0 0 0 5 (159321850168625) false).map Grid.toRows)
private def box27773_3_gram23_left : Option (Grid 12) := box27773_3_gram23_leftRows.map Grid.ofRows
private theorem box27773_3_gram23_left_eq : splitChild? row27773Orientation.signs box27773_3_gram23_run0 0 0 0 5 (159321850168625) false = box27773_3_gram23_left := by decide +kernel

private def box27773_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram23_run0 0 0 0 5 (159321850168625) true).map Grid.toRows)
private def box27773_3_gram23_right : Option (Grid 12) := box27773_3_gram23_rightRows.map Grid.ofRows
private theorem box27773_3_gram23_right_eq : splitChild? row27773Orientation.signs box27773_3_gram23_run0 0 0 0 5 (159321850168625) true = box27773_3_gram23_right := by decide +kernel

private def box27773_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram23_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_3_gram24_run0 : Option (Grid 12) := box27773_3_gram24_run0Rows.map Grid.ofRows
private theorem box27773_3_gram24_run0_eq : (box27773_3_gram23_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_3_gram24_run0 := by decide +kernel

private theorem box27773_3_gram24_run : box27773_3_gram23_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_3_gram24_run0 :=
  box27773_3_gram24_run0_eq

private def box27773_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram24_run0 0 0 1 2 (50143490294874) false).map Grid.toRows)
private def box27773_3_gram24_left : Option (Grid 12) := box27773_3_gram24_leftRows.map Grid.ofRows
private theorem box27773_3_gram24_left_eq : splitChild? row27773Orientation.signs box27773_3_gram24_run0 0 0 1 2 (50143490294874) false = box27773_3_gram24_left := by decide +kernel

private def box27773_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram24_run0 0 0 1 2 (50143490294874) true).map Grid.toRows)
private def box27773_3_gram24_right : Option (Grid 12) := box27773_3_gram24_rightRows.map Grid.ofRows
private theorem box27773_3_gram24_right_eq : splitChild? row27773Orientation.signs box27773_3_gram24_run0 0 0 1 2 (50143490294874) true = box27773_3_gram24_right := by decide +kernel

private def box27773_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram24_left.bind (run row27773Orientation.signs 3 0x7642a2714251))).map Grid.toRows)
private def box27773_3_gram25_run0 : Option (Grid 12) := box27773_3_gram25_run0Rows.map Grid.ofRows
private theorem box27773_3_gram25_run0_eq : (box27773_3_gram24_left.bind (run row27773Orientation.signs 3 0x7642a2714251)) = box27773_3_gram25_run0 := by decide +kernel

private theorem box27773_3_gram25_run : box27773_3_gram24_left.bind (run row27773Orientation.signs 3 0x7642a2714251) = box27773_3_gram25_run0 :=
  box27773_3_gram25_run0_eq

private def box27773_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram25_run0 0 0 0 5 (136349961869815) false).map Grid.toRows)
private def box27773_3_gram25_left : Option (Grid 12) := box27773_3_gram25_leftRows.map Grid.ofRows
private theorem box27773_3_gram25_left_eq : splitChild? row27773Orientation.signs box27773_3_gram25_run0 0 0 0 5 (136349961869815) false = box27773_3_gram25_left := by decide +kernel

private def box27773_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram25_run0 0 0 0 5 (136349961869815) true).map Grid.toRows)
private def box27773_3_gram25_right : Option (Grid 12) := box27773_3_gram25_rightRows.map Grid.ofRows
private theorem box27773_3_gram25_right_eq : splitChild? row27773Orientation.signs box27773_3_gram25_run0 0 0 0 5 (136349961869815) true = box27773_3_gram25_right := by decide +kernel

private def box27773_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram25_left.bind (run row27773Orientation.signs 6 0x615060217642425132505210))).map Grid.toRows)
private def box27773_3_gram26_run0 : Option (Grid 12) := box27773_3_gram26_run0Rows.map Grid.ofRows
private theorem box27773_3_gram26_run0_eq : (box27773_3_gram25_left.bind (run row27773Orientation.signs 6 0x615060217642425132505210)) = box27773_3_gram26_run0 := by decide +kernel

private theorem box27773_3_gram26_run : box27773_3_gram25_left.bind (run row27773Orientation.signs 6 0x615060217642425132505210) = box27773_3_gram26_run0 :=
  box27773_3_gram26_run0_eq

private def box27773_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram26_run0 0 0 1 2 (33485877725758) false).map Grid.toRows)
private def box27773_3_gram26_left : Option (Grid 12) := box27773_3_gram26_leftRows.map Grid.ofRows
private theorem box27773_3_gram26_left_eq : splitChild? row27773Orientation.signs box27773_3_gram26_run0 0 0 1 2 (33485877725758) false = box27773_3_gram26_left := by decide +kernel

private def box27773_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram26_run0 0 0 1 2 (33485877725758) true).map Grid.toRows)
private def box27773_3_gram26_right : Option (Grid 12) := box27773_3_gram26_rightRows.map Grid.ofRows
private theorem box27773_3_gram26_right_eq : splitChild? row27773Orientation.signs box27773_3_gram26_run0 0 0 1 2 (33485877725758) true = box27773_3_gram26_right := by decide +kernel

private def box27773_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram26_left.bind (run row27773Orientation.signs 16 0x218381a2a15282a1a2818271a2b6b2648132a671827142517621612052103210))).map Grid.toRows)
private def box27773_3_gram27_run0 : Option (Grid 12) := box27773_3_gram27_run0Rows.map Grid.ofRows
private theorem box27773_3_gram27_run0_eq : (box27773_3_gram26_left.bind (run row27773Orientation.signs 16 0x218381a2a15282a1a2818271a2b6b2648132a671827142517621612052103210)) = box27773_3_gram27_run0 := by decide +kernel

private theorem box27773_3_gram27_run : box27773_3_gram26_left.bind (run row27773Orientation.signs 16 0x218381a2a15282a1a2818271a2b6b2648132a671827142517621612052103210) = box27773_3_gram27_run0 :=
  box27773_3_gram27_run0_eq

def box27773_3_gram27 : Tree 12 := .close 16 0x218381a2a15282a1a2818271a2b6b2648132a671827142517621612052103210
private theorem box27773_3_gram27_checked : box27773_3_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box27773_3_gram27_run (by decide +kernel)

private def box27773_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram26_right.bind (run row27773Orientation.signs 17 0x21a8a265a16561a2813282a1a2818271a621a26561528132a6718271762152103210))).map Grid.toRows)
private def box27773_3_gram28_run0 : Option (Grid 12) := box27773_3_gram28_run0Rows.map Grid.ofRows
private theorem box27773_3_gram28_run0_eq : (box27773_3_gram26_right.bind (run row27773Orientation.signs 17 0x21a8a265a16561a2813282a1a2818271a621a26561528132a6718271762152103210)) = box27773_3_gram28_run0 := by decide +kernel

private theorem box27773_3_gram28_run : box27773_3_gram26_right.bind (run row27773Orientation.signs 17 0x21a8a265a16561a2813282a1a2818271a621a26561528132a6718271762152103210) = box27773_3_gram28_run0 :=
  box27773_3_gram28_run0_eq

def box27773_3_gram28 : Tree 12 := .close 17 0x21a8a265a16561a2813282a1a2818271a621a26561528132a6718271762152103210
private theorem box27773_3_gram28_checked : box27773_3_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box27773_3_gram28_run (by decide +kernel)

def box27773_3_gram26 : Tree 12 := .split 6 0x615060217642425132505210 1 2 (33485877725758) box27773_3_gram27 box27773_3_gram28
private theorem box27773_3_gram26_checked : box27773_3_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box27773_3_gram26_run box27773_3_gram26_left_eq box27773_3_gram26_right_eq box27773_3_gram27_checked box27773_3_gram28_checked

private def box27773_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram25_right.bind (run row27773Orientation.signs 32 0xa2b6b2649053504353414031a6214390615095404310905350435341403143909540431090535043534140314390954043104210a2b690535043534140314390954043109053504353414031439095404310b26490535043534140314390954043109053534140314390905353414031439095409043a6717621439061504310421040516021435061505310))).map Grid.toRows)
private def box27773_3_gram29_run0 : Option (Grid 12) := box27773_3_gram29_run0Rows.map Grid.ofRows
private theorem box27773_3_gram29_run0_eq : (box27773_3_gram25_right.bind (run row27773Orientation.signs 32 0xa2b6b2649053504353414031a6214390615095404310905350435341403143909540431090535043534140314390954043104210a2b690535043534140314390954043109053504353414031439095404310b26490535043534140314390954043109053534140314390905353414031439095409043a6717621439061504310421040516021435061505310)) = box27773_3_gram29_run0 := by decide +kernel

private def box27773_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram29_run0.bind (run row27773Orientation.signs 32 0xa2b6b2649053504353414031a6214390615095404310905350435341403143909540431090535043534140314390954043104210a2b690535043534140314390954043109053504353414031))).map Grid.toRows)
private def box27773_3_gram29_run32 : Option (Grid 12) := box27773_3_gram29_run32Rows.map Grid.ofRows
private theorem box27773_3_gram29_run32_eq : (box27773_3_gram29_run0.bind (run row27773Orientation.signs 32 0xa2b6b2649053504353414031a6214390615095404310905350435341403143909540431090535043534140314390954043104210a2b690535043534140314390954043109053504353414031)) = box27773_3_gram29_run32 := by decide +kernel

private def box27773_3_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram29_run32.bind (run row27773Orientation.signs 6 0xa2b6b2649053504353414031))).map Grid.toRows)
private def box27773_3_gram29_run64 : Option (Grid 12) := box27773_3_gram29_run64Rows.map Grid.ofRows
private theorem box27773_3_gram29_run64_eq : (box27773_3_gram29_run32.bind (run row27773Orientation.signs 6 0xa2b6b2649053504353414031)) = box27773_3_gram29_run64 := by decide +kernel

private theorem box27773_3_gram29_run : box27773_3_gram25_right.bind (run row27773Orientation.signs 70 0xa2b6b2649053504353414031a6214390615095404310905350435341403143909540431090535043534140314390954043104210a2b690535043534140314390954043109053504353414031439095404310b26490535043534140314390954043109053534140314390905353414031439095409043a6717621439061504310421040516021435061505310) = box27773_3_gram29_run64 :=
  run_from_eq row27773Orientation.signs 32 38 0xa2b6b2649053504353414031a6214390615095404310905350435341403143909540431090535043534140314390954043104210a2b690535043534140314390954043109053504353414031439095404310b26490535043534140314390954043109053534140314390905353414031439095409043a6717621439061504310421040516021435061505310 box27773_3_gram29_run0_eq (run_from_eq row27773Orientation.signs 32 6 0xa2b6b2649053504353414031a6214390615095404310905350435341403143909540431090535043534140314390954043104210a2b690535043534140314390954043109053504353414031 box27773_3_gram29_run32_eq (box27773_3_gram29_run64_eq))

private def box27773_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram29_run64 0 0 1 2 (33485877725758) false).map Grid.toRows)
private def box27773_3_gram29_left : Option (Grid 12) := box27773_3_gram29_leftRows.map Grid.ofRows
private theorem box27773_3_gram29_left_eq : splitChild? row27773Orientation.signs box27773_3_gram29_run64 0 0 1 2 (33485877725758) false = box27773_3_gram29_left := by decide +kernel

private def box27773_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram29_run64 0 0 1 2 (33485877725758) true).map Grid.toRows)
private def box27773_3_gram29_right : Option (Grid 12) := box27773_3_gram29_rightRows.map Grid.ofRows
private theorem box27773_3_gram29_right_eq : splitChild? row27773Orientation.signs box27773_3_gram29_run64 0 0 1 2 (33485877725758) true = box27773_3_gram29_right := by decide +kernel

private def box27773_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram29_left.bind (run row27773Orientation.signs 32 0x21a8a2b6a165b26461a2813282a1a28182714231a62143906150324043104210a2b6427660a55094b264905361a264728132a281827153414031a6217621a02160214390954061205310431042103210))).map Grid.toRows)
private def box27773_3_gram30_run0 : Option (Grid 12) := box27773_3_gram30_run0Rows.map Grid.ofRows
private theorem box27773_3_gram30_run0_eq : (box27773_3_gram29_left.bind (run row27773Orientation.signs 32 0x21a8a2b6a165b26461a2813282a1a28182714231a62143906150324043104210a2b6427660a55094b264905361a264728132a281827153414031a6217621a02160214390954061205310431042103210)) = box27773_3_gram30_run0 := by decide +kernel

private def box27773_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram30_run0.bind (run row27773Orientation.signs 8 0x21a8a2b6a165b26461a2813282a1a281))).map Grid.toRows)
private def box27773_3_gram30_run32 : Option (Grid 12) := box27773_3_gram30_run32Rows.map Grid.ofRows
private theorem box27773_3_gram30_run32_eq : (box27773_3_gram30_run0.bind (run row27773Orientation.signs 8 0x21a8a2b6a165b26461a2813282a1a281)) = box27773_3_gram30_run32 := by decide +kernel

private theorem box27773_3_gram30_run : box27773_3_gram29_left.bind (run row27773Orientation.signs 40 0x21a8a2b6a165b26461a2813282a1a28182714231a62143906150324043104210a2b6427660a55094b264905361a264728132a281827153414031a6217621a02160214390954061205310431042103210) = box27773_3_gram30_run32 :=
  run_from_eq row27773Orientation.signs 32 8 0x21a8a2b6a165b26461a2813282a1a28182714231a62143906150324043104210a2b6427660a55094b264905361a264728132a281827153414031a6217621a02160214390954061205310431042103210 box27773_3_gram30_run0_eq (box27773_3_gram30_run32_eq)

def box27773_3_gram30 : Tree 12 := .close 40 0x21a8a2b6a165b26461a2813282a1a28182714231a62143906150324043104210a2b6427660a55094b264905361a264728132a281827153414031a6217621a02160214390954061205310431042103210
private theorem box27773_3_gram30_checked : box27773_3_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box27773_3_gram30_run (by decide +kernel)

private def box27773_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram29_right.bind (run row27773Orientation.signs 4 0x21a8a26582715210))).map Grid.toRows)
private def box27773_3_gram31_run0 : Option (Grid 12) := box27773_3_gram31_run0Rows.map Grid.ofRows
private theorem box27773_3_gram31_run0_eq : (box27773_3_gram29_right.bind (run row27773Orientation.signs 4 0x21a8a26582715210)) = box27773_3_gram31_run0 := by decide +kernel

private theorem box27773_3_gram31_run : box27773_3_gram29_right.bind (run row27773Orientation.signs 4 0x21a8a26582715210) = box27773_3_gram31_run0 :=
  box27773_3_gram31_run0_eq

def box27773_3_gram31 : Tree 12 := .close 4 0x21a8a26582715210
private theorem box27773_3_gram31_checked : box27773_3_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box27773_3_gram31_run (by decide +kernel)

def box27773_3_gram29 : Tree 12 := .split 70 0xa2b6b2649053504353414031a6214390615095404310905350435341403143909540431090535043534140314390954043104210a2b690535043534140314390954043109053504353414031439095404310b26490535043534140314390954043109053534140314390905353414031439095409043a6717621439061504310421040516021435061505310 1 2 (33485877725758) box27773_3_gram30 box27773_3_gram31
private theorem box27773_3_gram29_checked : box27773_3_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box27773_3_gram29_run box27773_3_gram29_left_eq box27773_3_gram29_right_eq box27773_3_gram30_checked box27773_3_gram31_checked

def box27773_3_gram25 : Tree 12 := .split 3 0x7642a2714251 0 5 (136349961869815) box27773_3_gram26 box27773_3_gram29
private theorem box27773_3_gram25_checked : box27773_3_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27773_3_gram25_run box27773_3_gram25_left_eq box27773_3_gram25_right_eq box27773_3_gram26_checked box27773_3_gram29_checked

private def box27773_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram24_right.bind (run row27773Orientation.signs 5 0x63727642a271a3213210))).map Grid.toRows)
private def box27773_3_gram32_run0 : Option (Grid 12) := box27773_3_gram32_run0Rows.map Grid.ofRows
private theorem box27773_3_gram32_run0_eq : (box27773_3_gram24_right.bind (run row27773Orientation.signs 5 0x63727642a271a3213210)) = box27773_3_gram32_run0 := by decide +kernel

private theorem box27773_3_gram32_run : box27773_3_gram24_right.bind (run row27773Orientation.signs 5 0x63727642a271a3213210) = box27773_3_gram32_run0 :=
  box27773_3_gram32_run0_eq

private def box27773_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram32_run0 0 0 0 5 (136349961869815) false).map Grid.toRows)
private def box27773_3_gram32_left : Option (Grid 12) := box27773_3_gram32_leftRows.map Grid.ofRows
private theorem box27773_3_gram32_left_eq : splitChild? row27773Orientation.signs box27773_3_gram32_run0 0 0 0 5 (136349961869815) false = box27773_3_gram32_left := by decide +kernel

private def box27773_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram32_run0 0 0 0 5 (136349961869815) true).map Grid.toRows)
private def box27773_3_gram32_right : Option (Grid 12) := box27773_3_gram32_rightRows.map Grid.ofRows
private theorem box27773_3_gram32_right_eq : splitChild? row27773Orientation.signs box27773_3_gram32_run0 0 0 0 5 (136349961869815) true = box27773_3_gram32_right := by decide +kernel

private def box27773_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram32_left.bind (run row27773Orientation.signs 12 0xa265a6959650954090536150954090536052405153105210))).map Grid.toRows)
private def box27773_3_gram33_run0 : Option (Grid 12) := box27773_3_gram33_run0Rows.map Grid.ofRows
private theorem box27773_3_gram33_run0_eq : (box27773_3_gram32_left.bind (run row27773Orientation.signs 12 0xa265a6959650954090536150954090536052405153105210)) = box27773_3_gram33_run0 := by decide +kernel

private theorem box27773_3_gram33_run : box27773_3_gram32_left.bind (run row27773Orientation.signs 12 0xa265a6959650954090536150954090536052405153105210) = box27773_3_gram33_run0 :=
  box27773_3_gram33_run0_eq

private def box27773_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram33_run0 0 0 1 2 (66801102863990) false).map Grid.toRows)
private def box27773_3_gram33_left : Option (Grid 12) := box27773_3_gram33_leftRows.map Grid.ofRows
private theorem box27773_3_gram33_left_eq : splitChild? row27773Orientation.signs box27773_3_gram33_run0 0 0 1 2 (66801102863990) false = box27773_3_gram33_left := by decide +kernel

private def box27773_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram33_run0 0 0 1 2 (66801102863990) true).map Grid.toRows)
private def box27773_3_gram33_right : Option (Grid 12) := box27773_3_gram33_rightRows.map Grid.ofRows
private theorem box27773_3_gram33_right_eq : splitChild? row27773Orientation.signs box27773_3_gram33_run0 0 0 1 2 (66801102863990) true = box27773_3_gram33_right := by decide +kernel

private def box27773_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram33_left.bind (run row27773Orientation.signs 20 0x81626152813286a182a18271a6215210321021a886a5a265a1626152a671a2718271762185215210))).map Grid.toRows)
private def box27773_3_gram34_run0 : Option (Grid 12) := box27773_3_gram34_run0Rows.map Grid.ofRows
private theorem box27773_3_gram34_run0_eq : (box27773_3_gram33_left.bind (run row27773Orientation.signs 20 0x81626152813286a182a18271a6215210321021a886a5a265a1626152a671a2718271762185215210)) = box27773_3_gram34_run0 := by decide +kernel

private theorem box27773_3_gram34_run : box27773_3_gram33_left.bind (run row27773Orientation.signs 20 0x81626152813286a182a18271a6215210321021a886a5a265a1626152a671a2718271762185215210) = box27773_3_gram34_run0 :=
  box27773_3_gram34_run0_eq

def box27773_3_gram34 : Tree 12 := .close 20 0x81626152813286a182a18271a6215210321021a886a5a265a1626152a671a2718271762185215210
private theorem box27773_3_gram34_checked : box27773_3_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box27773_3_gram34_run (by decide +kernel)

private def box27773_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram33_right.bind (run row27773Orientation.signs 17 0x21747183427373a2a38282a182714251732143215210321021a8a2654251a6215210))).map Grid.toRows)
private def box27773_3_gram35_run0 : Option (Grid 12) := box27773_3_gram35_run0Rows.map Grid.ofRows
private theorem box27773_3_gram35_run0_eq : (box27773_3_gram33_right.bind (run row27773Orientation.signs 17 0x21747183427373a2a38282a182714251732143215210321021a8a2654251a6215210)) = box27773_3_gram35_run0 := by decide +kernel

private theorem box27773_3_gram35_run : box27773_3_gram33_right.bind (run row27773Orientation.signs 17 0x21747183427373a2a38282a182714251732143215210321021a8a2654251a6215210) = box27773_3_gram35_run0 :=
  box27773_3_gram35_run0_eq

def box27773_3_gram35 : Tree 12 := .close 17 0x21747183427373a2a38282a182714251732143215210321021a8a2654251a6215210
private theorem box27773_3_gram35_checked : box27773_3_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box27773_3_gram35_run (by decide +kernel)

def box27773_3_gram33 : Tree 12 := .split 12 0xa265a6959650954090536150954090536052405153105210 1 2 (66801102863990) box27773_3_gram34 box27773_3_gram35
private theorem box27773_3_gram33_checked : box27773_3_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box27773_3_gram33_run box27773_3_gram33_left_eq box27773_3_gram33_right_eq box27773_3_gram34_checked box27773_3_gram35_checked

private def box27773_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram32_right.bind (run row27773Orientation.signs 32 0x21a821a6a176a675a265524361a26172a781a2718271534142317621439076a56175719497539053754373a8a7217621a321a2659543524353414231a6214390915061504310a265a653905363526052605140514350954053105210))).map Grid.toRows)
private def box27773_3_gram36_run0 : Option (Grid 12) := box27773_3_gram36_run0Rows.map Grid.ofRows
private theorem box27773_3_gram36_run0_eq : (box27773_3_gram32_right.bind (run row27773Orientation.signs 32 0x21a821a6a176a675a265524361a26172a781a2718271534142317621439076a56175719497539053754373a8a7217621a321a2659543524353414231a6214390915061504310a265a653905363526052605140514350954053105210)) = box27773_3_gram36_run0 := by decide +kernel

private def box27773_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram36_run0.bind (run row27773Orientation.signs 14 0x21a821a6a176a675a265524361a26172a781a2718271534142317621))).map Grid.toRows)
private def box27773_3_gram36_run32 : Option (Grid 12) := box27773_3_gram36_run32Rows.map Grid.ofRows
private theorem box27773_3_gram36_run32_eq : (box27773_3_gram36_run0.bind (run row27773Orientation.signs 14 0x21a821a6a176a675a265524361a26172a781a2718271534142317621)) = box27773_3_gram36_run32 := by decide +kernel

private theorem box27773_3_gram36_run : box27773_3_gram32_right.bind (run row27773Orientation.signs 46 0x21a821a6a176a675a265524361a26172a781a2718271534142317621439076a56175719497539053754373a8a7217621a321a2659543524353414231a6214390915061504310a265a653905363526052605140514350954053105210) = box27773_3_gram36_run32 :=
  run_from_eq row27773Orientation.signs 32 14 0x21a821a6a176a675a265524361a26172a781a2718271534142317621439076a56175719497539053754373a8a7217621a321a2659543524353414231a6214390915061504310a265a653905363526052605140514350954053105210 box27773_3_gram36_run0_eq (box27773_3_gram36_run32_eq)

def box27773_3_gram36 : Tree 12 := .close 46 0x21a821a6a176a675a265524361a26172a781a2718271534142317621439076a56175719497539053754373a8a7217621a321a2659543524353414231a6214390915061504310a265a653905363526052605140514350954053105210
private theorem box27773_3_gram36_checked : box27773_3_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box27773_3_gram36_run (by decide +kernel)

def box27773_3_gram32 : Tree 12 := .split 5 0x63727642a271a3213210 0 5 (136349961869815) box27773_3_gram33 box27773_3_gram36
private theorem box27773_3_gram32_checked : box27773_3_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box27773_3_gram32_run box27773_3_gram32_left_eq box27773_3_gram32_right_eq box27773_3_gram33_checked box27773_3_gram36_checked

def box27773_3_gram24 : Tree 12 := .split 1 0x4051 1 2 (50143490294874) box27773_3_gram25 box27773_3_gram32
private theorem box27773_3_gram24_checked : box27773_3_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box27773_3_gram24_run box27773_3_gram24_left_eq box27773_3_gram24_right_eq box27773_3_gram25_checked box27773_3_gram32_checked

private def box27773_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram23_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_3_gram37_run0 : Option (Grid 12) := box27773_3_gram37_run0Rows.map Grid.ofRows
private theorem box27773_3_gram37_run0_eq : (box27773_3_gram23_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_3_gram37_run0 := by decide +kernel

private theorem box27773_3_gram37_run : box27773_3_gram23_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_3_gram37_run0 :=
  box27773_3_gram37_run0_eq

private def box27773_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram37_run0 0 0 1 2 (50143490294874) false).map Grid.toRows)
private def box27773_3_gram37_left : Option (Grid 12) := box27773_3_gram37_leftRows.map Grid.ofRows
private theorem box27773_3_gram37_left_eq : splitChild? row27773Orientation.signs box27773_3_gram37_run0 0 0 1 2 (50143490294874) false = box27773_3_gram37_left := by decide +kernel

private def box27773_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram37_run0 0 0 1 2 (50143490294874) true).map Grid.toRows)
private def box27773_3_gram37_right : Option (Grid 12) := box27773_3_gram37_rightRows.map Grid.ofRows
private theorem box27773_3_gram37_right_eq : splitChild? row27773Orientation.signs box27773_3_gram37_run0 0 0 1 2 (50143490294874) true = box27773_3_gram37_right := by decide +kernel

private theorem box27773_3_gram38_run : box27773_3_gram37_left.bind (run row27773Orientation.signs 0 0x0) = box27773_3_gram37_left :=
  run_from_zero row27773Orientation.signs 0 box27773_3_gram37_left

private def box27773_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram37_left 0 0 0 5 (182293738467435) false).map Grid.toRows)
private def box27773_3_gram38_left : Option (Grid 12) := box27773_3_gram38_leftRows.map Grid.ofRows
private theorem box27773_3_gram38_left_eq : splitChild? row27773Orientation.signs box27773_3_gram37_left 0 0 0 5 (182293738467435) false = box27773_3_gram38_left := by decide +kernel

private def box27773_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram37_left 0 0 0 5 (182293738467435) true).map Grid.toRows)
private def box27773_3_gram38_right : Option (Grid 12) := box27773_3_gram38_rightRows.map Grid.ofRows
private theorem box27773_3_gram38_right_eq : splitChild? row27773Orientation.signs box27773_3_gram37_left 0 0 0 5 (182293738467435) true = box27773_3_gram38_right := by decide +kernel

private def box27773_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram38_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_3_gram39_run0 : Option (Grid 12) := box27773_3_gram39_run0Rows.map Grid.ofRows
private theorem box27773_3_gram39_run0_eq : (box27773_3_gram38_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_3_gram39_run0 := by decide +kernel

private theorem box27773_3_gram39_run : box27773_3_gram38_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_3_gram39_run0 :=
  box27773_3_gram39_run0_eq

def box27773_3_gram39 : Tree 12 := .close 3 0x304143505310
private theorem box27773_3_gram39_checked : box27773_3_gram39.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box27773_3_gram39_run (by decide +kernel)

private def box27773_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram38_right.bind (run row27773Orientation.signs 3 0x543143505340))).map Grid.toRows)
private def box27773_3_gram40_run0 : Option (Grid 12) := box27773_3_gram40_run0Rows.map Grid.ofRows
private theorem box27773_3_gram40_run0_eq : (box27773_3_gram38_right.bind (run row27773Orientation.signs 3 0x543143505340)) = box27773_3_gram40_run0 := by decide +kernel

private theorem box27773_3_gram40_run : box27773_3_gram38_right.bind (run row27773Orientation.signs 3 0x543143505340) = box27773_3_gram40_run0 :=
  box27773_3_gram40_run0_eq

def box27773_3_gram40 : Tree 12 := .close 3 0x543143505340
private theorem box27773_3_gram40_checked : box27773_3_gram40.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box27773_3_gram40_run (by decide +kernel)

def box27773_3_gram38 : Tree 12 := .split 0 0x0 0 5 (182293738467435) box27773_3_gram39 box27773_3_gram40
private theorem box27773_3_gram38_checked : box27773_3_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box27773_3_gram38_run box27773_3_gram38_left_eq box27773_3_gram38_right_eq box27773_3_gram39_checked box27773_3_gram40_checked

private def box27773_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram37_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_3_gram41_run0 : Option (Grid 12) := box27773_3_gram41_run0Rows.map Grid.ofRows
private theorem box27773_3_gram41_run0_eq : (box27773_3_gram37_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_3_gram41_run0 := by decide +kernel

private theorem box27773_3_gram41_run : box27773_3_gram37_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_3_gram41_run0 :=
  box27773_3_gram41_run0_eq

def box27773_3_gram41 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_3_gram41_checked : box27773_3_gram41.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box27773_3_gram41_run (by decide +kernel)

def box27773_3_gram37 : Tree 12 := .split 2 0x43904051 1 2 (50143490294874) box27773_3_gram38 box27773_3_gram41
private theorem box27773_3_gram37_checked : box27773_3_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box27773_3_gram37_run box27773_3_gram37_left_eq box27773_3_gram37_right_eq box27773_3_gram38_checked box27773_3_gram41_checked

def box27773_3_gram23 : Tree 12 := .split 2 0xa2878271 0 5 (159321850168625) box27773_3_gram24 box27773_3_gram37
private theorem box27773_3_gram23_checked : box27773_3_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box27773_3_gram23_run box27773_3_gram23_left_eq box27773_3_gram23_right_eq box27773_3_gram24_checked box27773_3_gram37_checked

private def box27773_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram22_right.bind (run row27773Orientation.signs 32 0x816286a182a18231a621321086a56172a16261428532813282a1a281425182312130321076a5a26561527532a6715241762121305210321061527642524150212130732052103210))).map Grid.toRows)
private def box27773_3_gram42_run0 : Option (Grid 12) := box27773_3_gram42_run0Rows.map Grid.ofRows
private theorem box27773_3_gram42_run0_eq : (box27773_3_gram22_right.bind (run row27773Orientation.signs 32 0x816286a182a18231a621321086a56172a16261428532813282a1a281425182312130321076a5a26561527532a6715241762121305210321061527642524150212130732052103210)) = box27773_3_gram42_run0 := by decide +kernel

private def box27773_3_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram42_run0.bind (run row27773Orientation.signs 4 0x816286a182a18231))).map Grid.toRows)
private def box27773_3_gram42_run32 : Option (Grid 12) := box27773_3_gram42_run32Rows.map Grid.ofRows
private theorem box27773_3_gram42_run32_eq : (box27773_3_gram42_run0.bind (run row27773Orientation.signs 4 0x816286a182a18231)) = box27773_3_gram42_run32 := by decide +kernel

private theorem box27773_3_gram42_run : box27773_3_gram22_right.bind (run row27773Orientation.signs 36 0x816286a182a18231a621321086a56172a16261428532813282a1a281425182312130321076a5a26561527532a6715241762121305210321061527642524150212130732052103210) = box27773_3_gram42_run32 :=
  run_from_eq row27773Orientation.signs 32 4 0x816286a182a18231a621321086a56172a16261428532813282a1a281425182312130321076a5a26561527532a6715241762121305210321061527642524150212130732052103210 box27773_3_gram42_run0_eq (box27773_3_gram42_run32_eq)

def box27773_3_gram42 : Tree 12 := .close 36 0x816286a182a18231a621321086a56172a16261428532813282a1a281425182312130321076a5a26561527532a6715241762121305210321061527642524150212130732052103210
private theorem box27773_3_gram42_checked : box27773_3_gram42.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box27773_3_gram42_run (by decide +kernel)

def box27773_3_gram22 : Tree 12 := .split 0 0x0 1 2 (83458715433106) box27773_3_gram23 box27773_3_gram42
theorem box27773_3_gram22_checked : box27773_3_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_3_gram22_run box27773_3_gram22_left_eq box27773_3_gram22_right_eq box27773_3_gram23_checked box27773_3_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
