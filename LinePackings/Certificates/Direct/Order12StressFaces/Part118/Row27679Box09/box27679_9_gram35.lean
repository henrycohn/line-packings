module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_9_gram35_run : box27679_9_gram15_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram15_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram15_right

private def box27679_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram15_right 0 0 3 4 (90010410399583) false).map Grid.toRows)
private def box27679_9_gram35_left : Option (Grid 12) := box27679_9_gram35_leftRows.map Grid.ofRows
private theorem box27679_9_gram35_left_eq : splitChild? row27679Orientation.signs box27679_9_gram15_right 0 0 3 4 (90010410399583) false = box27679_9_gram35_left := by decide +kernel

private def box27679_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram15_right 0 0 3 4 (90010410399583) true).map Grid.toRows)
private def box27679_9_gram35_right : Option (Grid 12) := box27679_9_gram35_rightRows.map Grid.ofRows
private theorem box27679_9_gram35_right_eq : splitChild? row27679Orientation.signs box27679_9_gram15_right 0 0 3 4 (90010410399583) true = box27679_9_gram35_right := by decide +kernel

private def box27679_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram35_left.bind (run row27679Orientation.signs 9 0x319663b46194b384b3646493b64391436431))).map Grid.toRows)
private def box27679_9_gram36_run0 : Option (Grid 12) := box27679_9_gram36_run0Rows.map Grid.ofRows
private theorem box27679_9_gram36_run0_eq : (box27679_9_gram35_left.bind (run row27679Orientation.signs 9 0x319663b46194b384b3646493b64391436431)) = box27679_9_gram36_run0 := by decide +kernel

private theorem box27679_9_gram36_run : box27679_9_gram35_left.bind (run row27679Orientation.signs 9 0x319663b46194b384b3646493b64391436431) = box27679_9_gram36_run0 :=
  box27679_9_gram36_run0_eq

def box27679_9_gram36 : Tree 12 := .close 9 0x319663b46194b384b3646493b64391436431
private theorem box27679_9_gram36_checked : box27679_9_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram36_run (by decide +kernel)

private def box27679_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram35_right.bind (run row27679Orientation.signs 2 0xb3649143))).map Grid.toRows)
private def box27679_9_gram37_run0 : Option (Grid 12) := box27679_9_gram37_run0Rows.map Grid.ofRows
private theorem box27679_9_gram37_run0_eq : (box27679_9_gram35_right.bind (run row27679Orientation.signs 2 0xb3649143)) = box27679_9_gram37_run0 := by decide +kernel

private theorem box27679_9_gram37_run : box27679_9_gram35_right.bind (run row27679Orientation.signs 2 0xb3649143) = box27679_9_gram37_run0 :=
  box27679_9_gram37_run0_eq

private def box27679_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram37_run0 0 0 1 7 (-42264331386573) false).map Grid.toRows)
private def box27679_9_gram37_left : Option (Grid 12) := box27679_9_gram37_leftRows.map Grid.ofRows
private theorem box27679_9_gram37_left_eq : splitChild? row27679Orientation.signs box27679_9_gram37_run0 0 0 1 7 (-42264331386573) false = box27679_9_gram37_left := by decide +kernel

private def box27679_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram37_run0 0 0 1 7 (-42264331386573) true).map Grid.toRows)
private def box27679_9_gram37_right : Option (Grid 12) := box27679_9_gram37_rightRows.map Grid.ofRows
private theorem box27679_9_gram37_right_eq : splitChild? row27679Orientation.signs box27679_9_gram37_run0 0 0 1 7 (-42264331386573) true = box27679_9_gram37_right := by decide +kernel

private theorem box27679_9_gram38_run : box27679_9_gram37_left.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram37_left :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram37_left

private def box27679_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram37_left 0 0 3 4 (108496484275127) false).map Grid.toRows)
private def box27679_9_gram38_left : Option (Grid 12) := box27679_9_gram38_leftRows.map Grid.ofRows
private theorem box27679_9_gram38_left_eq : splitChild? row27679Orientation.signs box27679_9_gram37_left 0 0 3 4 (108496484275127) false = box27679_9_gram38_left := by decide +kernel

private def box27679_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram37_left 0 0 3 4 (108496484275127) true).map Grid.toRows)
private def box27679_9_gram38_right : Option (Grid 12) := box27679_9_gram38_rightRows.map Grid.ofRows
private theorem box27679_9_gram38_right_eq : splitChild? row27679Orientation.signs box27679_9_gram37_left 0 0 3 4 (108496484275127) true = box27679_9_gram38_right := by decide +kernel

private def box27679_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram38_left.bind (run row27679Orientation.signs 32 0x73107385538470545483845385437062768175815481608185ba86b9a8b7619464938193985385436072b78176815481754185ba86b963b9a8b7b364b593b19381939843b6435043b7819571974185419840b74063b9b1966194b384b084b36464935493b193b083b643914380437041643154314031))).map Grid.toRows)
private def box27679_9_gram39_run0 : Option (Grid 12) := box27679_9_gram39_run0Rows.map Grid.ofRows
private theorem box27679_9_gram39_run0_eq : (box27679_9_gram38_left.bind (run row27679Orientation.signs 32 0x73107385538470545483845385437062768175815481608185ba86b9a8b7619464938193985385436072b78176815481754185ba86b963b9a8b7b364b593b19381939843b6435043b7819571974185419840b74063b9b1966194b384b084b36464935493b193b083b643914380437041643154314031)) = box27679_9_gram39_run0 := by decide +kernel

private def box27679_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram39_run0.bind (run row27679Orientation.signs 27 0x73107385538470545483845385437062768175815481608185ba86b9a8b7619464938193985385436072b78176815481754185ba86b9))).map Grid.toRows)
private def box27679_9_gram39_run32 : Option (Grid 12) := box27679_9_gram39_run32Rows.map Grid.ofRows
private theorem box27679_9_gram39_run32_eq : (box27679_9_gram39_run0.bind (run row27679Orientation.signs 27 0x73107385538470545483845385437062768175815481608185ba86b9a8b7619464938193985385436072b78176815481754185ba86b9)) = box27679_9_gram39_run32 := by decide +kernel

private theorem box27679_9_gram39_run : box27679_9_gram38_left.bind (run row27679Orientation.signs 59 0x73107385538470545483845385437062768175815481608185ba86b9a8b7619464938193985385436072b78176815481754185ba86b963b9a8b7b364b593b19381939843b6435043b7819571974185419840b74063b9b1966194b384b084b36464935493b193b083b643914380437041643154314031) = box27679_9_gram39_run32 :=
  run_from_eq row27679Orientation.signs 32 27 0x73107385538470545483845385437062768175815481608185ba86b9a8b7619464938193985385436072b78176815481754185ba86b963b9a8b7b364b593b19381939843b6435043b7819571974185419840b74063b9b1966194b384b084b36464935493b193b083b643914380437041643154314031 box27679_9_gram39_run0_eq (box27679_9_gram39_run32_eq)

def box27679_9_gram39 : Tree 12 := .close 59 0x73107385538470545483845385437062768175815481608185ba86b9a8b7619464938193985385436072b78176815481754185ba86b963b9a8b7b364b593b19381939843b6435043b7819571974185419840b74063b9b1966194b384b084b36464935493b193b083b643914380437041643154314031
private theorem box27679_9_gram39_checked : box27679_9_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram39_run (by decide +kernel)

private def box27679_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram38_right.bind (run row27679Orientation.signs 7 0xb193b38464939143904350434031))).map Grid.toRows)
private def box27679_9_gram40_run0 : Option (Grid 12) := box27679_9_gram40_run0Rows.map Grid.ofRows
private theorem box27679_9_gram40_run0_eq : (box27679_9_gram38_right.bind (run row27679Orientation.signs 7 0xb193b38464939143904350434031)) = box27679_9_gram40_run0 := by decide +kernel

private theorem box27679_9_gram40_run : box27679_9_gram38_right.bind (run row27679Orientation.signs 7 0xb193b38464939143904350434031) = box27679_9_gram40_run0 :=
  box27679_9_gram40_run0_eq

private def box27679_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram40_run0 0 0 1 7 (-51737793648902) false).map Grid.toRows)
private def box27679_9_gram40_left : Option (Grid 12) := box27679_9_gram40_leftRows.map Grid.ofRows
private theorem box27679_9_gram40_left_eq : splitChild? row27679Orientation.signs box27679_9_gram40_run0 0 0 1 7 (-51737793648902) false = box27679_9_gram40_left := by decide +kernel

private def box27679_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram40_run0 0 0 1 7 (-51737793648902) true).map Grid.toRows)
private def box27679_9_gram40_right : Option (Grid 12) := box27679_9_gram40_rightRows.map Grid.ofRows
private theorem box27679_9_gram40_right_eq : splitChild? row27679Orientation.signs box27679_9_gram40_run0 0 0 1 7 (-51737793648902) true = box27679_9_gram40_right := by decide +kernel

private def box27679_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram40_left.bind (run row27679Orientation.signs 16 0xa051a387a1877031a8b7a397a17580737563b78195718271b741974173417041))).map Grid.toRows)
private def box27679_9_gram41_run0 : Option (Grid 12) := box27679_9_gram41_run0Rows.map Grid.ofRows
private theorem box27679_9_gram41_run0_eq : (box27679_9_gram40_left.bind (run row27679Orientation.signs 16 0xa051a387a1877031a8b7a397a17580737563b78195718271b741974173417041)) = box27679_9_gram41_run0 := by decide +kernel

private theorem box27679_9_gram41_run : box27679_9_gram40_left.bind (run row27679Orientation.signs 16 0xa051a387a1877031a8b7a397a17580737563b78195718271b741974173417041) = box27679_9_gram41_run0 :=
  box27679_9_gram41_run0_eq

private def box27679_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram41_run0 0 0 3 4 (117739521212899) false).map Grid.toRows)
private def box27679_9_gram41_left : Option (Grid 12) := box27679_9_gram41_leftRows.map Grid.ofRows
private theorem box27679_9_gram41_left_eq : splitChild? row27679Orientation.signs box27679_9_gram41_run0 0 0 3 4 (117739521212899) false = box27679_9_gram41_left := by decide +kernel

private def box27679_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram41_run0 0 0 3 4 (117739521212899) true).map Grid.toRows)
private def box27679_9_gram41_right : Option (Grid 12) := box27679_9_gram41_rightRows.map Grid.ofRows
private theorem box27679_9_gram41_right_eq : splitChild? row27679Orientation.signs box27679_9_gram41_run0 0 0 3 4 (117739521212899) true = box27679_9_gram41_right := by decide +kernel

private def box27679_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram41_left.bind (run row27679Orientation.signs 32 0x861086b9984380436072768186718471762086b984a761a5a69581939843b643a871957197417031a490a8409840a187a08791438143904380436043a47173414031))).map Grid.toRows)
private def box27679_9_gram42_run0 : Option (Grid 12) := box27679_9_gram42_run0Rows.map Grid.ofRows
private theorem box27679_9_gram42_run0_eq : (box27679_9_gram41_left.bind (run row27679Orientation.signs 32 0x861086b9984380436072768186718471762086b984a761a5a69581939843b643a871957197417031a490a8409840a187a08791438143904380436043a47173414031)) = box27679_9_gram42_run0 := by decide +kernel

private def box27679_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram42_run0.bind (run row27679Orientation.signs 1 0x8610))).map Grid.toRows)
private def box27679_9_gram42_run32 : Option (Grid 12) := box27679_9_gram42_run32Rows.map Grid.ofRows
private theorem box27679_9_gram42_run32_eq : (box27679_9_gram42_run0.bind (run row27679Orientation.signs 1 0x8610)) = box27679_9_gram42_run32 := by decide +kernel

private theorem box27679_9_gram42_run : box27679_9_gram41_left.bind (run row27679Orientation.signs 33 0x861086b9984380436072768186718471762086b984a761a5a69581939843b643a871957197417031a490a8409840a187a08791438143904380436043a47173414031) = box27679_9_gram42_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x861086b9984380436072768186718471762086b984a761a5a69581939843b643a871957197417031a490a8409840a187a08791438143904380436043a47173414031 box27679_9_gram42_run0_eq (box27679_9_gram42_run32_eq)

def box27679_9_gram42 : Tree 12 := .close 33 0x861086b9984380436072768186718471762086b984a761a5a69581939843b643a871957197417031a490a8409840a187a08791438143904380436043a47173414031
private theorem box27679_9_gram42_checked : box27679_9_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram42_run (by decide +kernel)

private def box27679_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram41_right.bind (run row27679Orientation.signs 32 0x408664858675807470634063645360727062763276817581548160818571847170515341862176212180762085ba86b9b5a960a984a7a08761a55084a17481939853a6539843804375815481a971a871b571a49085ba84a7a387a187a095a17575a3819382739843a043b781a971a871b571a4903270984084a7a397a387a187a087a695a095a175a8b475a3b1938193a973b643b7819571a4715471974190317031a4909840a397a387a187a087a095a175a8b46094b38475a3649381737563914390438043a971a471734170414031))).map Grid.toRows)
private def box27679_9_gram43_run0 : Option (Grid 12) := box27679_9_gram43_run0Rows.map Grid.ofRows
private theorem box27679_9_gram43_run0_eq : (box27679_9_gram41_right.bind (run row27679Orientation.signs 32 0x408664858675807470634063645360727062763276817581548160818571847170515341862176212180762085ba86b9b5a960a984a7a08761a55084a17481939853a6539843804375815481a971a871b571a49085ba84a7a387a187a095a17575a3819382739843a043b781a971a871b571a4903270984084a7a397a387a187a087a695a095a175a8b475a3b1938193a973b643b7819571a4715471974190317031a4909840a397a387a187a087a095a175a8b46094b38475a3649381737563914390438043a971a471734170414031)) = box27679_9_gram43_run0 := by decide +kernel

private def box27679_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram43_run0.bind (run row27679Orientation.signs 32 0x408664858675807470634063645360727062763276817581548160818571847170515341862176212180762085ba86b9b5a960a984a7a08761a55084a17481939853a6539843804375815481a971a871b571a49085ba84a7a387a187a095a17575a3819382739843a043b781a971a871b571a4903270984084a7a397a387a187a087a695a095a175a8b475a3b1938193))).map Grid.toRows)
private def box27679_9_gram43_run32 : Option (Grid 12) := box27679_9_gram43_run32Rows.map Grid.ofRows
private theorem box27679_9_gram43_run32_eq : (box27679_9_gram43_run0.bind (run row27679Orientation.signs 32 0x408664858675807470634063645360727062763276817581548160818571847170515341862176212180762085ba86b9b5a960a984a7a08761a55084a17481939853a6539843804375815481a971a871b571a49085ba84a7a387a187a095a17575a3819382739843a043b781a971a871b571a4903270984084a7a397a387a187a087a695a095a175a8b475a3b1938193)) = box27679_9_gram43_run32 := by decide +kernel

private def box27679_9_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram43_run32.bind (run row27679Orientation.signs 32 0x408664858675807470634063645360727062763276817581548160818571847170515341862176212180762085ba86b9b5a960a984a7a08761a55084a17481939853a6539843804375815481a971a871))).map Grid.toRows)
private def box27679_9_gram43_run64 : Option (Grid 12) := box27679_9_gram43_run64Rows.map Grid.ofRows
private theorem box27679_9_gram43_run64_eq : (box27679_9_gram43_run32.bind (run row27679Orientation.signs 32 0x408664858675807470634063645360727062763276817581548160818571847170515341862176212180762085ba86b9b5a960a984a7a08761a55084a17481939853a6539843804375815481a971a871)) = box27679_9_gram43_run64 := by decide +kernel

private def box27679_9_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram43_run64.bind (run row27679Orientation.signs 8 0x40866485867580747063406364536072))).map Grid.toRows)
private def box27679_9_gram43_run96 : Option (Grid 12) := box27679_9_gram43_run96Rows.map Grid.ofRows
private theorem box27679_9_gram43_run96_eq : (box27679_9_gram43_run64.bind (run row27679Orientation.signs 8 0x40866485867580747063406364536072)) = box27679_9_gram43_run96 := by decide +kernel

private theorem box27679_9_gram43_run : box27679_9_gram41_right.bind (run row27679Orientation.signs 104 0x408664858675807470634063645360727062763276817581548160818571847170515341862176212180762085ba86b9b5a960a984a7a08761a55084a17481939853a6539843804375815481a971a871b571a49085ba84a7a387a187a095a17575a3819382739843a043b781a971a871b571a4903270984084a7a397a387a187a087a695a095a175a8b475a3b1938193a973b643b7819571a4715471974190317031a4909840a397a387a187a087a095a175a8b46094b38475a3649381737563914390438043a971a471734170414031) = box27679_9_gram43_run96 :=
  run_from_eq row27679Orientation.signs 32 72 0x408664858675807470634063645360727062763276817581548160818571847170515341862176212180762085ba86b9b5a960a984a7a08761a55084a17481939853a6539843804375815481a971a871b571a49085ba84a7a387a187a095a17575a3819382739843a043b781a971a871b571a4903270984084a7a397a387a187a087a695a095a175a8b475a3b1938193a973b643b7819571a4715471974190317031a4909840a397a387a187a087a095a175a8b46094b38475a3649381737563914390438043a971a471734170414031 box27679_9_gram43_run0_eq (run_from_eq row27679Orientation.signs 32 40 0x408664858675807470634063645360727062763276817581548160818571847170515341862176212180762085ba86b9b5a960a984a7a08761a55084a17481939853a6539843804375815481a971a871b571a49085ba84a7a387a187a095a17575a3819382739843a043b781a971a871b571a4903270984084a7a397a387a187a087a695a095a175a8b475a3b1938193 box27679_9_gram43_run32_eq (run_from_eq row27679Orientation.signs 32 8 0x408664858675807470634063645360727062763276817581548160818571847170515341862176212180762085ba86b9b5a960a984a7a08761a55084a17481939853a6539843804375815481a971a871 box27679_9_gram43_run64_eq (box27679_9_gram43_run96_eq)))

def box27679_9_gram43 : Tree 12 := .close 104 0x408664858675807470634063645360727062763276817581548160818571847170515341862176212180762085ba86b9b5a960a984a7a08761a55084a17481939853a6539843804375815481a971a871b571a49085ba84a7a387a187a095a17575a3819382739843a043b781a971a871b571a4903270984084a7a397a387a187a087a695a095a175a8b475a3b1938193a973b643b7819571a4715471974190317031a4909840a397a387a187a087a095a175a8b46094b38475a3649381737563914390438043a971a471734170414031
private theorem box27679_9_gram43_checked : box27679_9_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram43_run (by decide +kernel)

def box27679_9_gram41 : Tree 12 := .split 16 0xa051a387a1877031a8b7a397a17580737563b78195718271b741974173417041 3 4 (117739521212899) box27679_9_gram42 box27679_9_gram43
private theorem box27679_9_gram41_checked : box27679_9_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram41_run box27679_9_gram41_left_eq box27679_9_gram41_right_eq box27679_9_gram42_checked box27679_9_gram43_checked

private def box27679_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram40_right.bind (run row27679Orientation.signs 32 0x85ba84a7a0878043a871b571a49084a7a175a471a051a4905043a051534150435471758185baa871b571a175758185baa871b5718571a17575a3a387a187a395a971a871a187b7817031a8b7a397b174a174b7819571b7419741754173417041))).map Grid.toRows)
private def box27679_9_gram44_run0 : Option (Grid 12) := box27679_9_gram44_run0Rows.map Grid.ofRows
private theorem box27679_9_gram44_run0_eq : (box27679_9_gram40_right.bind (run row27679Orientation.signs 32 0x85ba84a7a0878043a871b571a49084a7a175a471a051a4905043a051534150435471758185baa871b571a175758185baa871b5718571a17575a3a387a187a395a971a871a187b7817031a8b7a397b174a174b7819571b7419741754173417041)) = box27679_9_gram44_run0 := by decide +kernel

private def box27679_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram44_run0.bind (run row27679Orientation.signs 16 0x85ba84a7a0878043a871b571a49084a7a175a471a051a4905043a05153415043))).map Grid.toRows)
private def box27679_9_gram44_run32 : Option (Grid 12) := box27679_9_gram44_run32Rows.map Grid.ofRows
private theorem box27679_9_gram44_run32_eq : (box27679_9_gram44_run0.bind (run row27679Orientation.signs 16 0x85ba84a7a0878043a871b571a49084a7a175a471a051a4905043a05153415043)) = box27679_9_gram44_run32 := by decide +kernel

private theorem box27679_9_gram44_run : box27679_9_gram40_right.bind (run row27679Orientation.signs 48 0x85ba84a7a0878043a871b571a49084a7a175a471a051a4905043a051534150435471758185baa871b571a175758185baa871b5718571a17575a3a387a187a395a971a871a187b7817031a8b7a397b174a174b7819571b7419741754173417041) = box27679_9_gram44_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x85ba84a7a0878043a871b571a49084a7a175a471a051a4905043a051534150435471758185baa871b571a175758185baa871b5718571a17575a3a387a187a395a971a871a187b7817031a8b7a397b174a174b7819571b7419741754173417041 box27679_9_gram44_run0_eq (box27679_9_gram44_run32_eq)

private def box27679_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram44_run32 0 0 3 4 (117739521212899) false).map Grid.toRows)
private def box27679_9_gram44_left : Option (Grid 12) := box27679_9_gram44_leftRows.map Grid.ofRows
private theorem box27679_9_gram44_left_eq : splitChild? row27679Orientation.signs box27679_9_gram44_run32 0 0 3 4 (117739521212899) false = box27679_9_gram44_left := by decide +kernel

private def box27679_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram44_run32 0 0 3 4 (117739521212899) true).map Grid.toRows)
private def box27679_9_gram44_right : Option (Grid 12) := box27679_9_gram44_rightRows.map Grid.ofRows
private theorem box27679_9_gram44_right_eq : splitChild? row27679Orientation.signs box27679_9_gram44_run32 0 0 3 4 (117739521212899) true = box27679_9_gram44_right := by decide +kernel

private def box27679_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram44_left.bind (run row27679Orientation.signs 13 0x70627681608186b986958193619398539843b643914380439840))).map Grid.toRows)
private def box27679_9_gram45_run0 : Option (Grid 12) := box27679_9_gram45_run0Rows.map Grid.ofRows
private theorem box27679_9_gram45_run0_eq : (box27679_9_gram44_left.bind (run row27679Orientation.signs 13 0x70627681608186b986958193619398539843b643914380439840)) = box27679_9_gram45_run0 := by decide +kernel

private theorem box27679_9_gram45_run : box27679_9_gram44_left.bind (run row27679Orientation.signs 13 0x70627681608186b986958193619398539843b643914380439840) = box27679_9_gram45_run0 :=
  box27679_9_gram45_run0_eq

def box27679_9_gram45 : Tree 12 := .close 13 0x70627681608186b986958193619398539843b643914380439840
private theorem box27679_9_gram45_checked : box27679_9_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram45_run (by decide +kernel)

private def box27679_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram44_right.bind (run row27679Orientation.signs 32 0x816086306130631086b963b9b6a960a980a7a087a09661a5a695b384a17495a3a65398438043607270627681a97195718471974190317031a49086b984a7a387a187a0878695a3958193619398539843b6439143904360437341534170414031a490a9409840))).map Grid.toRows)
private def box27679_9_gram46_run0 : Option (Grid 12) := box27679_9_gram46_run0Rows.map Grid.ofRows
private theorem box27679_9_gram46_run0_eq : (box27679_9_gram44_right.bind (run row27679Orientation.signs 32 0x816086306130631086b963b9b6a960a980a7a087a09661a5a695b384a17495a3a65398438043607270627681a97195718471974190317031a49086b984a7a387a187a0878695a3958193619398539843b6439143904360437341534170414031a490a9409840)) = box27679_9_gram46_run0 := by decide +kernel

private def box27679_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram46_run0.bind (run row27679Orientation.signs 19 0x816086306130631086b963b9b6a960a980a7a087a09661a5a695b384a17495a3a65398438043))).map Grid.toRows)
private def box27679_9_gram46_run32 : Option (Grid 12) := box27679_9_gram46_run32Rows.map Grid.ofRows
private theorem box27679_9_gram46_run32_eq : (box27679_9_gram46_run0.bind (run row27679Orientation.signs 19 0x816086306130631086b963b9b6a960a980a7a087a09661a5a695b384a17495a3a65398438043)) = box27679_9_gram46_run32 := by decide +kernel

private theorem box27679_9_gram46_run : box27679_9_gram44_right.bind (run row27679Orientation.signs 51 0x816086306130631086b963b9b6a960a980a7a087a09661a5a695b384a17495a3a65398438043607270627681a97195718471974190317031a49086b984a7a387a187a0878695a3958193619398539843b6439143904360437341534170414031a490a9409840) = box27679_9_gram46_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x816086306130631086b963b9b6a960a980a7a087a09661a5a695b384a17495a3a65398438043607270627681a97195718471974190317031a49086b984a7a387a187a0878695a3958193619398539843b6439143904360437341534170414031a490a9409840 box27679_9_gram46_run0_eq (box27679_9_gram46_run32_eq)

def box27679_9_gram46 : Tree 12 := .close 51 0x816086306130631086b963b9b6a960a980a7a087a09661a5a695b384a17495a3a65398438043607270627681a97195718471974190317031a49086b984a7a387a187a0878695a3958193619398539843b6439143904360437341534170414031a490a9409840
private theorem box27679_9_gram46_checked : box27679_9_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram46_run (by decide +kernel)

def box27679_9_gram44 : Tree 12 := .split 48 0x85ba84a7a0878043a871b571a49084a7a175a471a051a4905043a051534150435471758185baa871b571a175758185baa871b5718571a17575a3a387a187a395a971a871a187b7817031a8b7a397b174a174b7819571b7419741754173417041 3 4 (117739521212899) box27679_9_gram45 box27679_9_gram46
private theorem box27679_9_gram44_checked : box27679_9_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram44_run box27679_9_gram44_left_eq box27679_9_gram44_right_eq box27679_9_gram45_checked box27679_9_gram46_checked

def box27679_9_gram40 : Tree 12 := .split 7 0xb193b38464939143904350434031 1 7 (-51737793648902) box27679_9_gram41 box27679_9_gram44
private theorem box27679_9_gram40_checked : box27679_9_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram40_run box27679_9_gram40_left_eq box27679_9_gram40_right_eq box27679_9_gram41_checked box27679_9_gram44_checked

def box27679_9_gram38 : Tree 12 := .split 0 0x0 3 4 (108496484275127) box27679_9_gram39 box27679_9_gram40
private theorem box27679_9_gram38_checked : box27679_9_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram38_run box27679_9_gram38_left_eq box27679_9_gram38_right_eq box27679_9_gram39_checked box27679_9_gram40_checked

private def box27679_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram37_right.bind (run row27679Orientation.signs 32 0x73855371a051738553717385537173855043857185ba75815481b5718571a47185ba75a1b571a8b7b1a7a17575a1b781a187a8b4b184b193a47184718271a187a8b4b384b174a1748174a471847154717341))).map Grid.toRows)
private def box27679_9_gram47_run0 : Option (Grid 12) := box27679_9_gram47_run0Rows.map Grid.ofRows
private theorem box27679_9_gram47_run0_eq : (box27679_9_gram37_right.bind (run row27679Orientation.signs 32 0x73855371a051738553717385537173855043857185ba75815481b5718571a47185ba75a1b571a8b7b1a7a17575a1b781a187a8b4b184b193a47184718271a187a8b4b384b174a1748174a471847154717341)) = box27679_9_gram47_run0 := by decide +kernel

private def box27679_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram47_run0.bind (run row27679Orientation.signs 9 0x73855371a051738553717385537173855043))).map Grid.toRows)
private def box27679_9_gram47_run32 : Option (Grid 12) := box27679_9_gram47_run32Rows.map Grid.ofRows
private theorem box27679_9_gram47_run32_eq : (box27679_9_gram47_run0.bind (run row27679Orientation.signs 9 0x73855371a051738553717385537173855043)) = box27679_9_gram47_run32 := by decide +kernel

private theorem box27679_9_gram47_run : box27679_9_gram37_right.bind (run row27679Orientation.signs 41 0x73855371a051738553717385537173855043857185ba75815481b5718571a47185ba75a1b571a8b7b1a7a17575a1b781a187a8b4b184b193a47184718271a187a8b4b384b174a1748174a471847154717341) = box27679_9_gram47_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0x73855371a051738553717385537173855043857185ba75815481b5718571a47185ba75a1b571a8b7b1a7a17575a1b781a187a8b4b184b193a47184718271a187a8b4b384b174a1748174a471847154717341 box27679_9_gram47_run0_eq (box27679_9_gram47_run32_eq)

private def box27679_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram47_run32 0 0 3 4 (108496484275127) false).map Grid.toRows)
private def box27679_9_gram47_left : Option (Grid 12) := box27679_9_gram47_leftRows.map Grid.ofRows
private theorem box27679_9_gram47_left_eq : splitChild? row27679Orientation.signs box27679_9_gram47_run32 0 0 3 4 (108496484275127) false = box27679_9_gram47_left := by decide +kernel

private def box27679_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram47_run32 0 0 3 4 (108496484275127) true).map Grid.toRows)
private def box27679_9_gram47_right : Option (Grid 12) := box27679_9_gram47_rightRows.map Grid.ofRows
private theorem box27679_9_gram47_right_eq : splitChild? row27679Orientation.signs box27679_9_gram47_run32 0 0 3 4 (108496484275127) true = box27679_9_gram47_right := by decide +kernel

private def box27679_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram47_left.bind (run row27679Orientation.signs 32 0x6082807260727681608186718271826170318621762173802180827086b998a57385619453846493708380739853b643954385439143814380435371534164317031a940))).map Grid.toRows)
private def box27679_9_gram48_run0 : Option (Grid 12) := box27679_9_gram48_run0Rows.map Grid.ofRows
private theorem box27679_9_gram48_run0_eq : (box27679_9_gram47_left.bind (run row27679Orientation.signs 32 0x6082807260727681608186718271826170318621762173802180827086b998a57385619453846493708380739853b643954385439143814380435371534164317031a940)) = box27679_9_gram48_run0 := by decide +kernel

private def box27679_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram48_run0.bind (run row27679Orientation.signs 2 0x60828072))).map Grid.toRows)
private def box27679_9_gram48_run32 : Option (Grid 12) := box27679_9_gram48_run32Rows.map Grid.ofRows
private theorem box27679_9_gram48_run32_eq : (box27679_9_gram48_run0.bind (run row27679Orientation.signs 2 0x60828072)) = box27679_9_gram48_run32 := by decide +kernel

private theorem box27679_9_gram48_run : box27679_9_gram47_left.bind (run row27679Orientation.signs 34 0x6082807260727681608186718271826170318621762173802180827086b998a57385619453846493708380739853b643954385439143814380435371534164317031a940) = box27679_9_gram48_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0x6082807260727681608186718271826170318621762173802180827086b998a57385619453846493708380739853b643954385439143814380435371534164317031a940 box27679_9_gram48_run0_eq (box27679_9_gram48_run32_eq)

def box27679_9_gram48 : Tree 12 := .close 34 0x6082807260727681608186718271826170318621762173802180827086b998a57385619453846493708380739853b643954385439143814380435371534164317031a940
private theorem box27679_9_gram48_checked : box27679_9_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram48_run (by decide +kernel)

private def box27679_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram47_right.bind (run row27679Orientation.signs 32 0x40636072706276817081803186b98174819398539843b6438043984084a780439571a49084a7a05197415031a49064856493619386539143904360435043a051534150314031))).map Grid.toRows)
private def box27679_9_gram49_run0 : Option (Grid 12) := box27679_9_gram49_run0Rows.map Grid.ofRows
private theorem box27679_9_gram49_run0_eq : (box27679_9_gram47_right.bind (run row27679Orientation.signs 32 0x40636072706276817081803186b98174819398539843b6438043984084a780439571a49084a7a05197415031a49064856493619386539143904360435043a051534150314031)) = box27679_9_gram49_run0 := by decide +kernel

private def box27679_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram49_run0.bind (run row27679Orientation.signs 3 0x406360727062))).map Grid.toRows)
private def box27679_9_gram49_run32 : Option (Grid 12) := box27679_9_gram49_run32Rows.map Grid.ofRows
private theorem box27679_9_gram49_run32_eq : (box27679_9_gram49_run0.bind (run row27679Orientation.signs 3 0x406360727062)) = box27679_9_gram49_run32 := by decide +kernel

private theorem box27679_9_gram49_run : box27679_9_gram47_right.bind (run row27679Orientation.signs 35 0x40636072706276817081803186b98174819398539843b6438043984084a780439571a49084a7a05197415031a49064856493619386539143904360435043a051534150314031) = box27679_9_gram49_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x40636072706276817081803186b98174819398539843b6438043984084a780439571a49084a7a05197415031a49064856493619386539143904360435043a051534150314031 box27679_9_gram49_run0_eq (box27679_9_gram49_run32_eq)

def box27679_9_gram49 : Tree 12 := .close 35 0x40636072706276817081803186b98174819398539843b6438043984084a780439571a49084a7a05197415031a49064856493619386539143904360435043a051534150314031
private theorem box27679_9_gram49_checked : box27679_9_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram49_run (by decide +kernel)

def box27679_9_gram47 : Tree 12 := .split 41 0x73855371a051738553717385537173855043857185ba75815481b5718571a47185ba75a1b571a8b7b1a7a17575a1b781a187a8b4b184b193a47184718271a187a8b4b384b174a1748174a471847154717341 3 4 (108496484275127) box27679_9_gram48 box27679_9_gram49
private theorem box27679_9_gram47_checked : box27679_9_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram47_run box27679_9_gram47_left_eq box27679_9_gram47_right_eq box27679_9_gram48_checked box27679_9_gram49_checked

def box27679_9_gram37 : Tree 12 := .split 2 0xb3649143 1 7 (-42264331386573) box27679_9_gram38 box27679_9_gram47
private theorem box27679_9_gram37_checked : box27679_9_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram37_run box27679_9_gram37_left_eq box27679_9_gram37_right_eq box27679_9_gram38_checked box27679_9_gram47_checked

def box27679_9_gram35 : Tree 12 := .split 0 0x0 3 4 (90010410399583) box27679_9_gram36 box27679_9_gram37
theorem box27679_9_gram35_checked : box27679_9_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram35_run box27679_9_gram35_left_eq box27679_9_gram35_right_eq box27679_9_gram36_checked box27679_9_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
