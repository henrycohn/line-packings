module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_12_gram16_run : box27679_12_gram15_left.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram15_left :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram15_left

private def box27679_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram15_left 0 0 3 4 (94623143959797) false).map Grid.toRows)
private def box27679_12_gram16_left : Option (Grid 12) := box27679_12_gram16_leftRows.map Grid.ofRows
private theorem box27679_12_gram16_left_eq : splitChild? row27679Orientation.signs box27679_12_gram15_left 0 0 3 4 (94623143959797) false = box27679_12_gram16_left := by decide +kernel

private def box27679_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram15_left 0 0 3 4 (94623143959797) true).map Grid.toRows)
private def box27679_12_gram16_right : Option (Grid 12) := box27679_12_gram16_rightRows.map Grid.ofRows
private theorem box27679_12_gram16_right_eq : splitChild? row27679Orientation.signs box27679_12_gram15_left 0 0 3 4 (94623143959797) true = box27679_12_gram16_right := by decide +kernel

private def box27679_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram16_left.bind (run row27679Orientation.signs 2 0x10959143))).map Grid.toRows)
private def box27679_12_gram17_run0 : Option (Grid 12) := box27679_12_gram17_run0Rows.map Grid.ofRows
private theorem box27679_12_gram17_run0_eq : (box27679_12_gram16_left.bind (run row27679Orientation.signs 2 0x10959143)) = box27679_12_gram17_run0 := by decide +kernel

private theorem box27679_12_gram17_run : box27679_12_gram16_left.bind (run row27679Orientation.signs 2 0x10959143) = box27679_12_gram17_run0 :=
  box27679_12_gram17_run0_eq

def box27679_12_gram17 : Tree 12 := .close 2 0x10959143
private theorem box27679_12_gram17_checked : box27679_12_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram17_run (by decide +kernel)

private theorem box27679_12_gram18_run : box27679_12_gram16_right.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram16_right :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram16_right

private def box27679_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram16_right 0 0 1 7 (-79848293689570) false).map Grid.toRows)
private def box27679_12_gram18_left : Option (Grid 12) := box27679_12_gram18_leftRows.map Grid.ofRows
private theorem box27679_12_gram18_left_eq : splitChild? row27679Orientation.signs box27679_12_gram16_right 0 0 1 7 (-79848293689570) false = box27679_12_gram18_left := by decide +kernel

private def box27679_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram16_right 0 0 1 7 (-79848293689570) true).map Grid.toRows)
private def box27679_12_gram18_right : Option (Grid 12) := box27679_12_gram18_rightRows.map Grid.ofRows
private theorem box27679_12_gram18_right_eq : splitChild? row27679Orientation.signs box27679_12_gram16_right 0 0 1 7 (-79848293689570) true = box27679_12_gram18_right := by decide +kernel

private def box27679_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram18_left.bind (run row27679Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27679_12_gram19_run0 : Option (Grid 12) := box27679_12_gram19_run0Rows.map Grid.ofRows
private theorem box27679_12_gram19_run0_eq : (box27679_12_gram18_left.bind (run row27679Orientation.signs 1 0x7541)) = box27679_12_gram19_run0 := by decide +kernel

private theorem box27679_12_gram19_run : box27679_12_gram18_left.bind (run row27679Orientation.signs 1 0x7541) = box27679_12_gram19_run0 :=
  box27679_12_gram19_run0_eq

private def box27679_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram19_run0 0 0 3 4 (110692205714918) false).map Grid.toRows)
private def box27679_12_gram19_left : Option (Grid 12) := box27679_12_gram19_leftRows.map Grid.ofRows
private theorem box27679_12_gram19_left_eq : splitChild? row27679Orientation.signs box27679_12_gram19_run0 0 0 3 4 (110692205714918) false = box27679_12_gram19_left := by decide +kernel

private def box27679_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram19_run0 0 0 3 4 (110692205714918) true).map Grid.toRows)
private def box27679_12_gram19_right : Option (Grid 12) := box27679_12_gram19_rightRows.map Grid.ofRows
private theorem box27679_12_gram19_right_eq : splitChild? row27679Orientation.signs box27679_12_gram19_run0 0 0 3 4 (110692205714918) true = box27679_12_gram19_right := by decide +kernel

private def box27679_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram19_left.bind (run row27679Orientation.signs 32 0x71a5a174a451a490a187a087a865a0658193984386438543847186b985a7a897a695a1756493549381939843b643974195419840864085106094865391438143904380436043504375417041643154314031))).map Grid.toRows)
private def box27679_12_gram20_run0 : Option (Grid 12) := box27679_12_gram20_run0Rows.map Grid.ofRows
private theorem box27679_12_gram20_run0_eq : (box27679_12_gram19_left.bind (run row27679Orientation.signs 32 0x71a5a174a451a490a187a087a865a0658193984386438543847186b985a7a897a695a1756493549381939843b643974195419840864085106094865391438143904380436043504375417041643154314031)) = box27679_12_gram20_run0 := by decide +kernel

private def box27679_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram20_run0.bind (run row27679Orientation.signs 9 0x71a5a174a451a490a187a087a865a0658193))).map Grid.toRows)
private def box27679_12_gram20_run32 : Option (Grid 12) := box27679_12_gram20_run32Rows.map Grid.ofRows
private theorem box27679_12_gram20_run32_eq : (box27679_12_gram20_run0.bind (run row27679Orientation.signs 9 0x71a5a174a451a490a187a087a865a0658193)) = box27679_12_gram20_run32 := by decide +kernel

private theorem box27679_12_gram20_run : box27679_12_gram19_left.bind (run row27679Orientation.signs 41 0x71a5a174a451a490a187a087a865a0658193984386438543847186b985a7a897a695a1756493549381939843b643974195419840864085106094865391438143904380436043504375417041643154314031) = box27679_12_gram20_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0x71a5a174a451a490a187a087a865a0658193984386438543847186b985a7a897a695a1756493549381939843b643974195419840864085106094865391438143904380436043504375417041643154314031 box27679_12_gram20_run0_eq (box27679_12_gram20_run32_eq)

def box27679_12_gram20 : Tree 12 := .close 41 0x71a5a174a451a490a187a087a865a0658193984386438543847186b985a7a897a695a1756493549381939843b643974195419840864085106094865391438143904380436043504375417041643154314031
private theorem box27679_12_gram20_checked : box27679_12_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram20_run (by decide +kernel)

private def box27679_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram19_right.bind (run row27679Orientation.signs 4 0x9143904380434031))).map Grid.toRows)
private def box27679_12_gram21_run0 : Option (Grid 12) := box27679_12_gram21_run0Rows.map Grid.ofRows
private theorem box27679_12_gram21_run0_eq : (box27679_12_gram19_right.bind (run row27679Orientation.signs 4 0x9143904380434031)) = box27679_12_gram21_run0 := by decide +kernel

private theorem box27679_12_gram21_run : box27679_12_gram19_right.bind (run row27679Orientation.signs 4 0x9143904380434031) = box27679_12_gram21_run0 :=
  box27679_12_gram21_run0_eq

private def box27679_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram21_run0 0 0 1 7 (-88724982390422) false).map Grid.toRows)
private def box27679_12_gram21_left : Option (Grid 12) := box27679_12_gram21_leftRows.map Grid.ofRows
private theorem box27679_12_gram21_left_eq : splitChild? row27679Orientation.signs box27679_12_gram21_run0 0 0 1 7 (-88724982390422) false = box27679_12_gram21_left := by decide +kernel

private def box27679_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram21_run0 0 0 1 7 (-88724982390422) true).map Grid.toRows)
private def box27679_12_gram21_right : Option (Grid 12) := box27679_12_gram21_rightRows.map Grid.ofRows
private theorem box27679_12_gram21_right_eq : splitChild? row27679Orientation.signs box27679_12_gram21_run0 0 0 1 7 (-88724982390422) true = box27679_12_gram21_right := by decide +kernel

private def box27679_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram21_left.bind (run row27679Orientation.signs 32 0xa8978193547198403210a387847181939840847121303210a897819398402130756384715341819398408471547181939840847181939840a3978073847132719741754173417041))).map Grid.toRows)
private def box27679_12_gram22_run0 : Option (Grid 12) := box27679_12_gram22_run0Rows.map Grid.ofRows
private theorem box27679_12_gram22_run0_eq : (box27679_12_gram21_left.bind (run row27679Orientation.signs 32 0xa8978193547198403210a387847181939840847121303210a897819398402130756384715341819398408471547181939840847181939840a3978073847132719741754173417041)) = box27679_12_gram22_run0 := by decide +kernel

private def box27679_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram22_run0.bind (run row27679Orientation.signs 4 0xa897819354719840))).map Grid.toRows)
private def box27679_12_gram22_run32 : Option (Grid 12) := box27679_12_gram22_run32Rows.map Grid.ofRows
private theorem box27679_12_gram22_run32_eq : (box27679_12_gram22_run0.bind (run row27679Orientation.signs 4 0xa897819354719840)) = box27679_12_gram22_run32 := by decide +kernel

private theorem box27679_12_gram22_run : box27679_12_gram21_left.bind (run row27679Orientation.signs 36 0xa8978193547198403210a387847181939840847121303210a897819398402130756384715341819398408471547181939840847181939840a3978073847132719741754173417041) = box27679_12_gram22_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0xa8978193547198403210a387847181939840847121303210a897819398402130756384715341819398408471547181939840847181939840a3978073847132719741754173417041 box27679_12_gram22_run0_eq (box27679_12_gram22_run32_eq)

private def box27679_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram22_run32 0 0 3 4 (118726736592479) false).map Grid.toRows)
private def box27679_12_gram22_left : Option (Grid 12) := box27679_12_gram22_leftRows.map Grid.ofRows
private theorem box27679_12_gram22_left_eq : splitChild? row27679Orientation.signs box27679_12_gram22_run32 0 0 3 4 (118726736592479) false = box27679_12_gram22_left := by decide +kernel

private def box27679_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram22_run32 0 0 3 4 (118726736592479) true).map Grid.toRows)
private def box27679_12_gram22_right : Option (Grid 12) := box27679_12_gram22_rightRows.map Grid.ofRows
private theorem box27679_12_gram22_right_eq : splitChild? row27679Orientation.signs box27679_12_gram22_run32 0 0 3 4 (118726736592479) true = box27679_12_gram22_right := by decide +kernel

private def box27679_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram22_left.bind (run row27679Orientation.signs 30 0xa185a175a17475a381939853a45398438543548195718471a821a321213085a7a897a387a17575a38193756398439143847132717541734153415431))).map Grid.toRows)
private def box27679_12_gram23_run0 : Option (Grid 12) := box27679_12_gram23_run0Rows.map Grid.ofRows
private theorem box27679_12_gram23_run0_eq : (box27679_12_gram22_left.bind (run row27679Orientation.signs 30 0xa185a175a17475a381939853a45398438543548195718471a821a321213085a7a897a387a17575a38193756398439143847132717541734153415431)) = box27679_12_gram23_run0 := by decide +kernel

private theorem box27679_12_gram23_run : box27679_12_gram22_left.bind (run row27679Orientation.signs 30 0xa185a175a17475a381939853a45398438543548195718471a821a321213085a7a897a387a17575a38193756398439143847132717541734153415431) = box27679_12_gram23_run0 :=
  box27679_12_gram23_run0_eq

def box27679_12_gram23 : Tree 12 := .close 30 0xa185a175a17475a381939853a45398438543548195718471a821a321213085a7a897a387a17575a38193756398439143847132717541734153415431
private theorem box27679_12_gram23_checked : box27679_12_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram23_run (by decide +kernel)

private def box27679_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram22_right.bind (run row27679Orientation.signs 32 0xa175a17475a3a471a371a451a387a187a895a175a85475a38193a973987385738543987195718571a47184715471974185a7a387a17575a3817398439143734153418540))).map Grid.toRows)
private def box27679_12_gram24_run0 : Option (Grid 12) := box27679_12_gram24_run0Rows.map Grid.ofRows
private theorem box27679_12_gram24_run0_eq : (box27679_12_gram22_right.bind (run row27679Orientation.signs 32 0xa175a17475a3a471a371a451a387a187a895a175a85475a38193a973987385738543987195718571a47184715471974185a7a387a17575a3817398439143734153418540)) = box27679_12_gram24_run0 := by decide +kernel

private def box27679_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram24_run0.bind (run row27679Orientation.signs 2 0xa175a174))).map Grid.toRows)
private def box27679_12_gram24_run32 : Option (Grid 12) := box27679_12_gram24_run32Rows.map Grid.ofRows
private theorem box27679_12_gram24_run32_eq : (box27679_12_gram24_run0.bind (run row27679Orientation.signs 2 0xa175a174)) = box27679_12_gram24_run32 := by decide +kernel

private theorem box27679_12_gram24_run : box27679_12_gram22_right.bind (run row27679Orientation.signs 34 0xa175a17475a3a471a371a451a387a187a895a175a85475a38193a973987385738543987195718571a47184715471974185a7a387a17575a3817398439143734153418540) = box27679_12_gram24_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0xa175a17475a3a471a371a451a387a187a895a175a85475a38193a973987385738543987195718571a47184715471974185a7a387a17575a3817398439143734153418540 box27679_12_gram24_run0_eq (box27679_12_gram24_run32_eq)

def box27679_12_gram24 : Tree 12 := .close 34 0xa175a17475a3a471a371a451a387a187a895a175a85475a38193a973987385738543987195718571a47184715471974185a7a387a17575a3817398439143734153418540
private theorem box27679_12_gram24_checked : box27679_12_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram24_run (by decide +kernel)

def box27679_12_gram22 : Tree 12 := .split 36 0xa8978193547198403210a387847181939840847121303210a897819398402130756384715341819398408471547181939840847181939840a3978073847132719741754173417041 3 4 (118726736592479) box27679_12_gram23 box27679_12_gram24
private theorem box27679_12_gram22_checked : box27679_12_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram22_run box27679_12_gram22_left_eq box27679_12_gram22_right_eq box27679_12_gram23_checked box27679_12_gram24_checked

private def box27679_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram21_right.bind (run row27679Orientation.signs 6 0xa387a8979871547197417341))).map Grid.toRows)
private def box27679_12_gram25_run0 : Option (Grid 12) := box27679_12_gram25_run0Rows.map Grid.ofRows
private theorem box27679_12_gram25_run0_eq : (box27679_12_gram21_right.bind (run row27679Orientation.signs 6 0xa387a8979871547197417341)) = box27679_12_gram25_run0 := by decide +kernel

private theorem box27679_12_gram25_run : box27679_12_gram21_right.bind (run row27679Orientation.signs 6 0xa387a8979871547197417341) = box27679_12_gram25_run0 :=
  box27679_12_gram25_run0_eq

private def box27679_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram25_run0 0 0 3 4 (118726736592479) false).map Grid.toRows)
private def box27679_12_gram25_left : Option (Grid 12) := box27679_12_gram25_leftRows.map Grid.ofRows
private theorem box27679_12_gram25_left_eq : splitChild? row27679Orientation.signs box27679_12_gram25_run0 0 0 3 4 (118726736592479) false = box27679_12_gram25_left := by decide +kernel

private def box27679_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram25_run0 0 0 3 4 (118726736592479) true).map Grid.toRows)
private def box27679_12_gram25_right : Option (Grid 12) := box27679_12_gram25_rightRows.map Grid.ofRows
private theorem box27679_12_gram25_right_eq : splitChild? row27679Orientation.signs box27679_12_gram25_run0 0 0 3 4 (118726736592479) true = box27679_12_gram25_right := by decide +kernel

private def box27679_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram25_left.bind (run row27679Orientation.signs 31 0xa187a175819398437581a8718571847185a7a897a187a175a17475a38193a4539843847154719741a397a387a8b4a4738173756391437541734153415431))).map Grid.toRows)
private def box27679_12_gram26_run0 : Option (Grid 12) := box27679_12_gram26_run0Rows.map Grid.ofRows
private theorem box27679_12_gram26_run0_eq : (box27679_12_gram25_left.bind (run row27679Orientation.signs 31 0xa187a175819398437581a8718571847185a7a897a187a175a17475a38193a4539843847154719741a397a387a8b4a4738173756391437541734153415431)) = box27679_12_gram26_run0 := by decide +kernel

private theorem box27679_12_gram26_run : box27679_12_gram25_left.bind (run row27679Orientation.signs 31 0xa187a175819398437581a8718571847185a7a897a187a175a17475a38193a4539843847154719741a397a387a8b4a4738173756391437541734153415431) = box27679_12_gram26_run0 :=
  box27679_12_gram26_run0_eq

def box27679_12_gram26 : Tree 12 := .close 31 0xa187a175819398437581a8718571847185a7a897a187a175a17475a38193a4539843847154719741a397a387a8b4a4738173756391437541734153415431
private theorem box27679_12_gram26_checked : box27679_12_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram26_run (by decide +kernel)

private def box27679_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram25_right.bind (run row27679Orientation.signs 32 0x73a553a7a38773a5a37575a35341a395a97195715471a387a187a89575a38193a97398719571857185a7a397a387a8b475a381939873a4539843987154719741a397a387a8b4a4738173756391437341))).map Grid.toRows)
private def box27679_12_gram27_run0 : Option (Grid 12) := box27679_12_gram27_run0Rows.map Grid.ofRows
private theorem box27679_12_gram27_run0_eq : (box27679_12_gram25_right.bind (run row27679Orientation.signs 32 0x73a553a7a38773a5a37575a35341a395a97195715471a387a187a89575a38193a97398719571857185a7a397a387a8b475a381939873a4539843987154719741a397a387a8b4a4738173756391437341)) = box27679_12_gram27_run0 := by decide +kernel

private def box27679_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram27_run0.bind (run row27679Orientation.signs 8 0x73a553a7a38773a5a37575a35341a395))).map Grid.toRows)
private def box27679_12_gram27_run32 : Option (Grid 12) := box27679_12_gram27_run32Rows.map Grid.ofRows
private theorem box27679_12_gram27_run32_eq : (box27679_12_gram27_run0.bind (run row27679Orientation.signs 8 0x73a553a7a38773a5a37575a35341a395)) = box27679_12_gram27_run32 := by decide +kernel

private theorem box27679_12_gram27_run : box27679_12_gram25_right.bind (run row27679Orientation.signs 40 0x73a553a7a38773a5a37575a35341a395a97195715471a387a187a89575a38193a97398719571857185a7a397a387a8b475a381939873a4539843987154719741a397a387a8b4a4738173756391437341) = box27679_12_gram27_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x73a553a7a38773a5a37575a35341a395a97195715471a387a187a89575a38193a97398719571857185a7a397a387a8b475a381939873a4539843987154719741a397a387a8b4a4738173756391437341 box27679_12_gram27_run0_eq (box27679_12_gram27_run32_eq)

def box27679_12_gram27 : Tree 12 := .close 40 0x73a553a7a38773a5a37575a35341a395a97195715471a387a187a89575a38193a97398719571857185a7a397a387a8b475a381939873a4539843987154719741a397a387a8b4a4738173756391437341
private theorem box27679_12_gram27_checked : box27679_12_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram27_run (by decide +kernel)

def box27679_12_gram25 : Tree 12 := .split 6 0xa387a8979871547197417341 3 4 (118726736592479) box27679_12_gram26 box27679_12_gram27
private theorem box27679_12_gram25_checked : box27679_12_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram25_run box27679_12_gram25_left_eq box27679_12_gram25_right_eq box27679_12_gram26_checked box27679_12_gram27_checked

def box27679_12_gram21 : Tree 12 := .split 4 0x9143904380434031 1 7 (-88724982390422) box27679_12_gram22 box27679_12_gram25
private theorem box27679_12_gram21_checked : box27679_12_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram21_run box27679_12_gram21_left_eq box27679_12_gram21_right_eq box27679_12_gram22_checked box27679_12_gram25_checked

def box27679_12_gram19 : Tree 12 := .split 1 0x7541 3 4 (110692205714918) box27679_12_gram20 box27679_12_gram21
private theorem box27679_12_gram19_checked : box27679_12_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram19_run box27679_12_gram19_left_eq box27679_12_gram19_right_eq box27679_12_gram20_checked box27679_12_gram21_checked

private theorem box27679_12_gram28_run : box27679_12_gram18_right.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram18_right :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram18_right

private def box27679_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram18_right 0 0 3 4 (110692205714918) false).map Grid.toRows)
private def box27679_12_gram28_left : Option (Grid 12) := box27679_12_gram28_leftRows.map Grid.ofRows
private theorem box27679_12_gram28_left_eq : splitChild? row27679Orientation.signs box27679_12_gram18_right 0 0 3 4 (110692205714918) false = box27679_12_gram28_left := by decide +kernel

private def box27679_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram18_right 0 0 3 4 (110692205714918) true).map Grid.toRows)
private def box27679_12_gram28_right : Option (Grid 12) := box27679_12_gram28_rightRows.map Grid.ofRows
private theorem box27679_12_gram28_right_eq : splitChild? row27679Orientation.signs box27679_12_gram18_right 0 0 3 4 (110692205714918) true = box27679_12_gram28_right := by decide +kernel

private def box27679_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram28_left.bind (run row27679Orientation.signs 32 0x7062768160817051618086b9819398539843804360727681758195718051705185ba86b9a8b784a7819375839853b7817581a4515341a49085baa8b7a187a087b596a865a06561946094b59364935493b193864385436043b78195717561705185415341503185ba86b963b9a897b596a6956194b364b59364935493b1938193756398439571974153419840864063b96094b384b3646493549375638653b6439143904380435043754173417041643154314031))).map Grid.toRows)
private def box27679_12_gram29_run0 : Option (Grid 12) := box27679_12_gram29_run0Rows.map Grid.ofRows
private theorem box27679_12_gram29_run0_eq : (box27679_12_gram28_left.bind (run row27679Orientation.signs 32 0x7062768160817051618086b9819398539843804360727681758195718051705185ba86b9a8b784a7819375839853b7817581a4515341a49085baa8b7a187a087b596a865a06561946094b59364935493b193864385436043b78195717561705185415341503185ba86b963b9a897b596a6956194b364b59364935493b1938193756398439571974153419840864063b96094b384b3646493549375638653b6439143904380435043754173417041643154314031)) = box27679_12_gram29_run0 := by decide +kernel

private def box27679_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram29_run0.bind (run row27679Orientation.signs 32 0x7062768160817051618086b9819398539843804360727681758195718051705185ba86b9a8b784a7819375839853b7817581a4515341a49085baa8b7a187a087b596a865a06561946094b59364935493b193864385436043b78195717561705185415341503185ba86b963b9a897b596a6956194))).map Grid.toRows)
private def box27679_12_gram29_run32 : Option (Grid 12) := box27679_12_gram29_run32Rows.map Grid.ofRows
private theorem box27679_12_gram29_run32_eq : (box27679_12_gram29_run0.bind (run row27679Orientation.signs 32 0x7062768160817051618086b9819398539843804360727681758195718051705185ba86b9a8b784a7819375839853b7817581a4515341a49085baa8b7a187a087b596a865a06561946094b59364935493b193864385436043b78195717561705185415341503185ba86b963b9a897b596a6956194)) = box27679_12_gram29_run32 := by decide +kernel

private def box27679_12_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram29_run32.bind (run row27679Orientation.signs 26 0x7062768160817051618086b9819398539843804360727681758195718051705185ba86b9a8b784a7819375839853b7817581a451))).map Grid.toRows)
private def box27679_12_gram29_run64 : Option (Grid 12) := box27679_12_gram29_run64Rows.map Grid.ofRows
private theorem box27679_12_gram29_run64_eq : (box27679_12_gram29_run32.bind (run row27679Orientation.signs 26 0x7062768160817051618086b9819398539843804360727681758195718051705185ba86b9a8b784a7819375839853b7817581a451)) = box27679_12_gram29_run64 := by decide +kernel

private theorem box27679_12_gram29_run : box27679_12_gram28_left.bind (run row27679Orientation.signs 90 0x7062768160817051618086b9819398539843804360727681758195718051705185ba86b9a8b784a7819375839853b7817581a4515341a49085baa8b7a187a087b596a865a06561946094b59364935493b193864385436043b78195717561705185415341503185ba86b963b9a897b596a6956194b364b59364935493b1938193756398439571974153419840864063b96094b384b3646493549375638653b6439143904380435043754173417041643154314031) = box27679_12_gram29_run64 :=
  run_from_eq row27679Orientation.signs 32 58 0x7062768160817051618086b9819398539843804360727681758195718051705185ba86b9a8b784a7819375839853b7817581a4515341a49085baa8b7a187a087b596a865a06561946094b59364935493b193864385436043b78195717561705185415341503185ba86b963b9a897b596a6956194b364b59364935493b1938193756398439571974153419840864063b96094b384b3646493549375638653b6439143904380435043754173417041643154314031 box27679_12_gram29_run0_eq (run_from_eq row27679Orientation.signs 32 26 0x7062768160817051618086b9819398539843804360727681758195718051705185ba86b9a8b784a7819375839853b7817581a4515341a49085baa8b7a187a087b596a865a06561946094b59364935493b193864385436043b78195717561705185415341503185ba86b963b9a897b596a6956194 box27679_12_gram29_run32_eq (box27679_12_gram29_run64_eq))

def box27679_12_gram29 : Tree 12 := .close 90 0x7062768160817051618086b9819398539843804360727681758195718051705185ba86b9a8b784a7819375839853b7817581a4515341a49085baa8b7a187a087b596a865a06561946094b59364935493b193864385436043b78195717561705185415341503185ba86b963b9a897b596a6956194b364b59364935493b1938193756398439571974153419840864063b96094b384b3646493549375638653b6439143904380435043754173417041643154314031
private theorem box27679_12_gram29_checked : box27679_12_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram29_run (by decide +kernel)

private def box27679_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram28_right.bind (run row27679Orientation.signs 4 0xb193b543b3849143))).map Grid.toRows)
private def box27679_12_gram30_run0 : Option (Grid 12) := box27679_12_gram30_run0Rows.map Grid.ofRows
private theorem box27679_12_gram30_run0_eq : (box27679_12_gram28_right.bind (run row27679Orientation.signs 4 0xb193b543b3849143)) = box27679_12_gram30_run0 := by decide +kernel

private theorem box27679_12_gram30_run : box27679_12_gram28_right.bind (run row27679Orientation.signs 4 0xb193b543b3849143) = box27679_12_gram30_run0 :=
  box27679_12_gram30_run0_eq

private def box27679_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram30_run0 0 0 1 7 (-70971604988718) false).map Grid.toRows)
private def box27679_12_gram30_left : Option (Grid 12) := box27679_12_gram30_leftRows.map Grid.ofRows
private theorem box27679_12_gram30_left_eq : splitChild? row27679Orientation.signs box27679_12_gram30_run0 0 0 1 7 (-70971604988718) false = box27679_12_gram30_left := by decide +kernel

private def box27679_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram30_run0 0 0 1 7 (-70971604988718) true).map Grid.toRows)
private def box27679_12_gram30_right : Option (Grid 12) := box27679_12_gram30_rightRows.map Grid.ofRows
private theorem box27679_12_gram30_right_eq : splitChild? row27679Orientation.signs box27679_12_gram30_run0 0 0 1 7 (-70971604988718) true = box27679_12_gram30_right := by decide +kernel

private def box27679_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram30_left.bind (run row27679Orientation.signs 5 0xa387a897987197417341))).map Grid.toRows)
private def box27679_12_gram31_run0 : Option (Grid 12) := box27679_12_gram31_run0Rows.map Grid.ofRows
private theorem box27679_12_gram31_run0_eq : (box27679_12_gram30_left.bind (run row27679Orientation.signs 5 0xa387a897987197417341)) = box27679_12_gram31_run0 := by decide +kernel

private theorem box27679_12_gram31_run : box27679_12_gram30_left.bind (run row27679Orientation.signs 5 0xa387a897987197417341) = box27679_12_gram31_run0 :=
  box27679_12_gram31_run0_eq

private def box27679_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram31_run0 0 0 3 4 (118726736592479) false).map Grid.toRows)
private def box27679_12_gram31_left : Option (Grid 12) := box27679_12_gram31_leftRows.map Grid.ofRows
private theorem box27679_12_gram31_left_eq : splitChild? row27679Orientation.signs box27679_12_gram31_run0 0 0 3 4 (118726736592479) false = box27679_12_gram31_left := by decide +kernel

private def box27679_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram31_run0 0 0 3 4 (118726736592479) true).map Grid.toRows)
private def box27679_12_gram31_right : Option (Grid 12) := box27679_12_gram31_rightRows.map Grid.ofRows
private theorem box27679_12_gram31_right_eq : splitChild? row27679Orientation.signs box27679_12_gram31_run0 0 0 3 4 (118726736592479) true = box27679_12_gram31_right := by decide +kernel

private def box27679_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram31_left.bind (run row27679Orientation.signs 32 0x815085ba80ba50bab5a9a895a095b584b084a074b064b054a9539853804360727062768154815381b08170816081957185718471a4518051a49085ba86b9b5976197a387a187a087b5967695a095a17575a3b5938193984380435043b7817681a971a8719571847186b9a897a3976197a387a187a175a8b475a3b193819375637653a4539843b6435491987184719741a397a097a387a8b46094b3646493a473817391439043754173417041643154314031))).map Grid.toRows)
private def box27679_12_gram32_run0 : Option (Grid 12) := box27679_12_gram32_run0Rows.map Grid.ofRows
private theorem box27679_12_gram32_run0_eq : (box27679_12_gram31_left.bind (run row27679Orientation.signs 32 0x815085ba80ba50bab5a9a895a095b584b084a074b064b054a9539853804360727062768154815381b08170816081957185718471a4518051a49085ba86b9b5976197a387a187a087b5967695a095a17575a3b5938193984380435043b7817681a971a8719571847186b9a897a3976197a387a187a175a8b475a3b193819375637653a4539843b6435491987184719741a397a097a387a8b46094b3646493a473817391439043754173417041643154314031)) = box27679_12_gram32_run0 := by decide +kernel

private def box27679_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram32_run0.bind (run row27679Orientation.signs 32 0x815085ba80ba50bab5a9a895a095b584b084a074b064b054a9539853804360727062768154815381b08170816081957185718471a4518051a49085ba86b9b5976197a387a187a087b5967695a095a17575a3b5938193984380435043b7817681a971a8719571847186b9a897a3976197a387))).map Grid.toRows)
private def box27679_12_gram32_run32 : Option (Grid 12) := box27679_12_gram32_run32Rows.map Grid.ofRows
private theorem box27679_12_gram32_run32_eq : (box27679_12_gram32_run0.bind (run row27679Orientation.signs 32 0x815085ba80ba50bab5a9a895a095b584b084a074b064b054a9539853804360727062768154815381b08170816081957185718471a4518051a49085ba86b9b5976197a387a187a087b5967695a095a17575a3b5938193984380435043b7817681a971a8719571847186b9a897a3976197a387)) = box27679_12_gram32_run32 := by decide +kernel

private def box27679_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram32_run32.bind (run row27679Orientation.signs 25 0x815085ba80ba50bab5a9a895a095b584b084a074b064b054a9539853804360727062768154815381b0817081608195718571))).map Grid.toRows)
private def box27679_12_gram32_run64 : Option (Grid 12) := box27679_12_gram32_run64Rows.map Grid.ofRows
private theorem box27679_12_gram32_run64_eq : (box27679_12_gram32_run32.bind (run row27679Orientation.signs 25 0x815085ba80ba50bab5a9a895a095b584b084a074b064b054a9539853804360727062768154815381b0817081608195718571)) = box27679_12_gram32_run64 := by decide +kernel

private theorem box27679_12_gram32_run : box27679_12_gram31_left.bind (run row27679Orientation.signs 89 0x815085ba80ba50bab5a9a895a095b584b084a074b064b054a9539853804360727062768154815381b08170816081957185718471a4518051a49085ba86b9b5976197a387a187a087b5967695a095a17575a3b5938193984380435043b7817681a971a8719571847186b9a897a3976197a387a187a175a8b475a3b193819375637653a4539843b6435491987184719741a397a097a387a8b46094b3646493a473817391439043754173417041643154314031) = box27679_12_gram32_run64 :=
  run_from_eq row27679Orientation.signs 32 57 0x815085ba80ba50bab5a9a895a095b584b084a074b064b054a9539853804360727062768154815381b08170816081957185718471a4518051a49085ba86b9b5976197a387a187a087b5967695a095a17575a3b5938193984380435043b7817681a971a8719571847186b9a897a3976197a387a187a175a8b475a3b193819375637653a4539843b6435491987184719741a397a097a387a8b46094b3646493a473817391439043754173417041643154314031 box27679_12_gram32_run0_eq (run_from_eq row27679Orientation.signs 32 25 0x815085ba80ba50bab5a9a895a095b584b084a074b064b054a9539853804360727062768154815381b08170816081957185718471a4518051a49085ba86b9b5976197a387a187a087b5967695a095a17575a3b5938193984380435043b7817681a971a8719571847186b9a897a3976197a387 box27679_12_gram32_run32_eq (box27679_12_gram32_run64_eq))

def box27679_12_gram32 : Tree 12 := .close 89 0x815085ba80ba50bab5a9a895a095b584b084a074b064b054a9539853804360727062768154815381b08170816081957185718471a4518051a49085ba86b9b5976197a387a187a087b5967695a095a17575a3b5938193984380435043b7817681a971a8719571847186b9a897a3976197a387a187a175a8b475a3b193819375637653a4539843b6435491987184719741a397a097a387a8b46094b3646493a473817391439043754173417041643154314031
private theorem box27679_12_gram32_checked : box27679_12_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram32_run (by decide +kernel)

private def box27679_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram31_right.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843b643a871b5718051705153415041a49085bab5a984a7a187a087a395a095b384b18475a3a1938193a95398438043a871b5715471a45170515341a49084a7a387a187a087a395a095a17575a38193a65398438043b781a971a87184715471a451a490a387a187a087a895a09575a38193a9739843804350438571847185baa8b7a397a197a097a387a695a8b4b18475a3b593b19381939873a473b781987195718471974190317031a397a387a8b4b384b783a473817375639143734170414031))).map Grid.toRows)
private def box27679_12_gram33_run0 : Option (Grid 12) := box27679_12_gram33_run0Rows.map Grid.ofRows
private theorem box27679_12_gram33_run0_eq : (box27679_12_gram31_right.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843b643a871b5718051705153415041a49085bab5a984a7a187a087a395a095b384b18475a3a1938193a95398438043a871b5715471a45170515341a49084a7a387a187a087a395a095a17575a38193a65398438043b781a971a87184715471a451a490a387a187a087a895a09575a38193a9739843804350438571847185baa8b7a397a197a097a387a695a8b4b18475a3b593b19381939873a473b781987195718471974190317031a397a387a8b4b384b783a473817375639143734170414031)) = box27679_12_gram33_run0 := by decide +kernel

private def box27679_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram33_run0.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843b643a871b5718051705153415041a49085bab5a984a7a187a087a395a095b384b18475a3a1938193a95398438043a871b5715471a45170515341a49084a7a387a187a087a395a095a17575a38193a65398438043b781a971a87184715471a451a490a387a187a087a895a09575a38193a9739843804350438571847185baa8b7))).map Grid.toRows)
private def box27679_12_gram33_run32 : Option (Grid 12) := box27679_12_gram33_run32Rows.map Grid.ofRows
private theorem box27679_12_gram33_run32_eq : (box27679_12_gram33_run0.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843b643a871b5718051705153415041a49085bab5a984a7a187a087a395a095b384b18475a3a1938193a95398438043a871b5715471a45170515341a49084a7a387a187a087a395a095a17575a38193a65398438043b781a971a87184715471a451a490a387a187a087a895a09575a38193a9739843804350438571847185baa8b7)) = box27679_12_gram33_run32 := by decide +kernel

private def box27679_12_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram33_run32.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843b643a871b5718051705153415041a49085bab5a984a7a187a087a395a095b384b18475a3a1938193a95398438043a871b5715471a45170515341a49084a7a387))).map Grid.toRows)
private def box27679_12_gram33_run64 : Option (Grid 12) := box27679_12_gram33_run64Rows.map Grid.ofRows
private theorem box27679_12_gram33_run64_eq : (box27679_12_gram33_run32.bind (run row27679Orientation.signs 32 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843b643a871b5718051705153415041a49085bab5a984a7a187a087a395a095b384b18475a3a1938193a95398438043a871b5715471a45170515341a49084a7a387)) = box27679_12_gram33_run64 := by decide +kernel

private def box27679_12_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram33_run64.bind (run row27679Orientation.signs 25 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843))).map Grid.toRows)
private def box27679_12_gram33_run96 : Option (Grid 12) := box27679_12_gram33_run96Rows.map Grid.ofRows
private theorem box27679_12_gram33_run96_eq : (box27679_12_gram33_run64.bind (run row27679Orientation.signs 25 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843)) = box27679_12_gram33_run96 := by decide +kernel

private theorem box27679_12_gram33_run : box27679_12_gram31_right.bind (run row27679Orientation.signs 121 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843b643a871b5718051705153415041a49085bab5a984a7a187a087a395a095b384b18475a3a1938193a95398438043a871b5715471a45170515341a49084a7a387a187a087a395a095a17575a38193a65398438043b781a971a87184715471a451a490a387a187a087a895a09575a38193a9739843804350438571847185baa8b7a397a197a097a387a695a8b4b18475a3b593b19381939873a473b781987195718471974190317031a397a387a8b4b384b783a473817375639143734170414031) = box27679_12_gram33_run96 :=
  run_from_eq row27679Orientation.signs 32 89 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843b643a871b5718051705153415041a49085bab5a984a7a187a087a395a095b384b18475a3a1938193a95398438043a871b5715471a45170515341a49084a7a387a187a087a395a095a17575a38193a65398438043b781a971a87184715471a451a490a387a187a087a895a09575a38193a9739843804350438571847185baa8b7a397a197a097a387a695a8b4b18475a3b593b19381939873a473b781987195718471974190317031a397a387a8b4b384b783a473817375639143734170414031 box27679_12_gram33_run0_eq (run_from_eq row27679Orientation.signs 32 57 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843b643a871b5718051705153415041a49085bab5a984a7a187a087a395a095b384b18475a3a1938193a95398438043a871b5715471a45170515341a49084a7a387a187a087a395a095a17575a38193a65398438043b781a971a87184715471a451a490a387a187a087a895a09575a38193a9739843804350438571847185baa8b7 box27679_12_gram33_run32_eq (run_from_eq row27679Orientation.signs 32 25 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843b643a871b5718051705153415041a49085bab5a984a7a187a087a395a095b384b18475a3a1938193a95398438043a871b5715471a45170515341a49084a7a387 box27679_12_gram33_run64_eq (box27679_12_gram33_run96_eq)))

def box27679_12_gram33 : Tree 12 := .close 121 0x10636072768160817051618086b963b9b384819398539843804360727681758185ba86b984a7b3a561a5a193819398539843b643a871b5718051705153415041a49085bab5a984a7a187a087a395a095b384b18475a3a1938193a95398438043a871b5715471a45170515341a49084a7a387a187a087a395a095a17575a38193a65398438043b781a971a87184715471a451a490a387a187a087a895a09575a38193a9739843804350438571847185baa8b7a397a197a097a387a695a8b4b18475a3b593b19381939873a473b781987195718471974190317031a397a387a8b4b384b783a473817375639143734170414031
private theorem box27679_12_gram33_checked : box27679_12_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram33_run (by decide +kernel)

def box27679_12_gram31 : Tree 12 := .split 5 0xa387a897987197417341 3 4 (118726736592479) box27679_12_gram32 box27679_12_gram33
private theorem box27679_12_gram31_checked : box27679_12_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram31_run box27679_12_gram31_left_eq box27679_12_gram31_right_eq box27679_12_gram32_checked box27679_12_gram33_checked

private def box27679_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram30_right.bind (run row27679Orientation.signs 12 0xa38785baa8b7a097b7817031a397b593b783957197417341))).map Grid.toRows)
private def box27679_12_gram34_run0 : Option (Grid 12) := box27679_12_gram34_run0Rows.map Grid.ofRows
private theorem box27679_12_gram34_run0_eq : (box27679_12_gram30_right.bind (run row27679Orientation.signs 12 0xa38785baa8b7a097b7817031a397b593b783957197417341)) = box27679_12_gram34_run0 := by decide +kernel

private theorem box27679_12_gram34_run : box27679_12_gram30_right.bind (run row27679Orientation.signs 12 0xa38785baa8b7a097b7817031a397b593b783957197417341) = box27679_12_gram34_run0 :=
  box27679_12_gram34_run0_eq

private def box27679_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram34_run0 0 0 3 4 (118726736592479) false).map Grid.toRows)
private def box27679_12_gram34_left : Option (Grid 12) := box27679_12_gram34_leftRows.map Grid.ofRows
private theorem box27679_12_gram34_left_eq : splitChild? row27679Orientation.signs box27679_12_gram34_run0 0 0 3 4 (118726736592479) false = box27679_12_gram34_left := by decide +kernel

private def box27679_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram34_run0 0 0 3 4 (118726736592479) true).map Grid.toRows)
private def box27679_12_gram34_right : Option (Grid 12) := box27679_12_gram34_rightRows.map Grid.ofRows
private theorem box27679_12_gram34_right_eq : splitChild? row27679Orientation.signs box27679_12_gram34_run0 0 0 3 4 (118726736592479) true = box27679_12_gram34_right := by decide +kernel

private def box27679_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram34_left.bind (run row27679Orientation.signs 32 0xb084b064b0838043607276816481705186b984a761a575a3a1938193a9539853a6539843a4515341a49085ba84a7a387a187b596a895a695a395a095b5938193a9738573a4539843b643b043a04360435091987195718571547197415341a490a397a387a087b36475a3649354938173756391439043804373417041643154314031))).map Grid.toRows)
private def box27679_12_gram35_run0 : Option (Grid 12) := box27679_12_gram35_run0Rows.map Grid.ofRows
private theorem box27679_12_gram35_run0_eq : (box27679_12_gram34_left.bind (run row27679Orientation.signs 32 0xb084b064b0838043607276816481705186b984a761a575a3a1938193a9539853a6539843a4515341a49085ba84a7a387a187b596a895a695a395a095b5938193a9738573a4539843b643b043a04360435091987195718571547197415341a490a397a387a087b36475a3649354938173756391439043804373417041643154314031)) = box27679_12_gram35_run0 := by decide +kernel

private def box27679_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram35_run0.bind (run row27679Orientation.signs 32 0xb084b064b0838043607276816481705186b984a761a575a3a1938193a9539853a6539843a4515341a49085ba84a7a387a187b596a895a695a395a095b5938193a973))).map Grid.toRows)
private def box27679_12_gram35_run32 : Option (Grid 12) := box27679_12_gram35_run32Rows.map Grid.ofRows
private theorem box27679_12_gram35_run32_eq : (box27679_12_gram35_run0.bind (run row27679Orientation.signs 32 0xb084b064b0838043607276816481705186b984a761a575a3a1938193a9539853a6539843a4515341a49085ba84a7a387a187b596a895a695a395a095b5938193a973)) = box27679_12_gram35_run32 := by decide +kernel

private def box27679_12_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram35_run32.bind (run row27679Orientation.signs 1 0xb084))).map Grid.toRows)
private def box27679_12_gram35_run64 : Option (Grid 12) := box27679_12_gram35_run64Rows.map Grid.ofRows
private theorem box27679_12_gram35_run64_eq : (box27679_12_gram35_run32.bind (run row27679Orientation.signs 1 0xb084)) = box27679_12_gram35_run64 := by decide +kernel

private theorem box27679_12_gram35_run : box27679_12_gram34_left.bind (run row27679Orientation.signs 65 0xb084b064b0838043607276816481705186b984a761a575a3a1938193a9539853a6539843a4515341a49085ba84a7a387a187b596a895a695a395a095b5938193a9738573a4539843b643b043a04360435091987195718571547197415341a490a397a387a087b36475a3649354938173756391439043804373417041643154314031) = box27679_12_gram35_run64 :=
  run_from_eq row27679Orientation.signs 32 33 0xb084b064b0838043607276816481705186b984a761a575a3a1938193a9539853a6539843a4515341a49085ba84a7a387a187b596a895a695a395a095b5938193a9738573a4539843b643b043a04360435091987195718571547197415341a490a397a387a087b36475a3649354938173756391439043804373417041643154314031 box27679_12_gram35_run0_eq (run_from_eq row27679Orientation.signs 32 1 0xb084b064b0838043607276816481705186b984a761a575a3a1938193a9539853a6539843a4515341a49085ba84a7a387a187b596a895a695a395a095b5938193a973 box27679_12_gram35_run32_eq (box27679_12_gram35_run64_eq))

def box27679_12_gram35 : Tree 12 := .close 65 0xb084b064b0838043607276816481705186b984a761a575a3a1938193a9539853a6539843a4515341a49085ba84a7a387a187b596a895a695a395a095b5938193a9738573a4539843b643b043a04360435091987195718571547197415341a490a397a387a087b36475a3649354938173756391439043804373417041643154314031
private theorem box27679_12_gram35_checked : box27679_12_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram35_run (by decide +kernel)

private def box27679_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram34_right.bind (run row27679Orientation.signs 32 0x64306410631063b960b9b384b084b064b64380436072768164818471705186b984a761a58695b384b084a174819398539843b6437581a49085bab5a984a7a1878193b083a873a953a6539843a043b571a471a49084a7a387a187a395a095a17475a38193a953a043b781a8719871a471a490a387a187a087a895a695a395a095a17575a3b1938193a973987195718571974190317031a397a387b38475a381738073756398439143804360435043734170414031))).map Grid.toRows)
private def box27679_12_gram36_run0 : Option (Grid 12) := box27679_12_gram36_run0Rows.map Grid.ofRows
private theorem box27679_12_gram36_run0_eq : (box27679_12_gram34_right.bind (run row27679Orientation.signs 32 0x64306410631063b960b9b384b084b064b64380436072768164818471705186b984a761a58695b384b084a174819398539843b6437581a49085bab5a984a7a1878193b083a873a953a6539843a043b571a471a49084a7a387a187a395a095a17475a38193a953a043b781a8719871a471a490a387a187a087a895a695a395a095a17575a3b1938193a973987195718571974190317031a397a387b38475a381738073756398439143804360435043734170414031)) = box27679_12_gram36_run0 := by decide +kernel

private def box27679_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram36_run0.bind (run row27679Orientation.signs 32 0x64306410631063b960b9b384b084b064b64380436072768164818471705186b984a761a58695b384b084a174819398539843b6437581a49085bab5a984a7a1878193b083a873a953a6539843a043b571a471a49084a7a387a187a395a095a17475a38193a953a043b781a8719871a471a490a387))).map Grid.toRows)
private def box27679_12_gram36_run32 : Option (Grid 12) := box27679_12_gram36_run32Rows.map Grid.ofRows
private theorem box27679_12_gram36_run32_eq : (box27679_12_gram36_run0.bind (run row27679Orientation.signs 32 0x64306410631063b960b9b384b084b064b64380436072768164818471705186b984a761a58695b384b084a174819398539843b6437581a49085bab5a984a7a1878193b083a873a953a6539843a043b571a471a49084a7a387a187a395a095a17475a38193a953a043b781a8719871a471a490a387)) = box27679_12_gram36_run32 := by decide +kernel

private def box27679_12_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram36_run32.bind (run row27679Orientation.signs 26 0x64306410631063b960b9b384b084b064b64380436072768164818471705186b984a761a58695b384b084a174819398539843b643))).map Grid.toRows)
private def box27679_12_gram36_run64 : Option (Grid 12) := box27679_12_gram36_run64Rows.map Grid.ofRows
private theorem box27679_12_gram36_run64_eq : (box27679_12_gram36_run32.bind (run row27679Orientation.signs 26 0x64306410631063b960b9b384b084b064b64380436072768164818471705186b984a761a58695b384b084a174819398539843b643)) = box27679_12_gram36_run64 := by decide +kernel

private theorem box27679_12_gram36_run : box27679_12_gram34_right.bind (run row27679Orientation.signs 90 0x64306410631063b960b9b384b084b064b64380436072768164818471705186b984a761a58695b384b084a174819398539843b6437581a49085bab5a984a7a1878193b083a873a953a6539843a043b571a471a49084a7a387a187a395a095a17475a38193a953a043b781a8719871a471a490a387a187a087a895a695a395a095a17575a3b1938193a973987195718571974190317031a397a387b38475a381738073756398439143804360435043734170414031) = box27679_12_gram36_run64 :=
  run_from_eq row27679Orientation.signs 32 58 0x64306410631063b960b9b384b084b064b64380436072768164818471705186b984a761a58695b384b084a174819398539843b6437581a49085bab5a984a7a1878193b083a873a953a6539843a043b571a471a49084a7a387a187a395a095a17475a38193a953a043b781a8719871a471a490a387a187a087a895a695a395a095a17575a3b1938193a973987195718571974190317031a397a387b38475a381738073756398439143804360435043734170414031 box27679_12_gram36_run0_eq (run_from_eq row27679Orientation.signs 32 26 0x64306410631063b960b9b384b084b064b64380436072768164818471705186b984a761a58695b384b084a174819398539843b6437581a49085bab5a984a7a1878193b083a873a953a6539843a043b571a471a49084a7a387a187a395a095a17475a38193a953a043b781a8719871a471a490a387 box27679_12_gram36_run32_eq (box27679_12_gram36_run64_eq))

def box27679_12_gram36 : Tree 12 := .close 90 0x64306410631063b960b9b384b084b064b64380436072768164818471705186b984a761a58695b384b084a174819398539843b6437581a49085bab5a984a7a1878193b083a873a953a6539843a043b571a471a49084a7a387a187a395a095a17475a38193a953a043b781a8719871a471a490a387a187a087a895a695a395a095a17575a3b1938193a973987195718571974190317031a397a387b38475a381738073756398439143804360435043734170414031
private theorem box27679_12_gram36_checked : box27679_12_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram36_run (by decide +kernel)

def box27679_12_gram34 : Tree 12 := .split 12 0xa38785baa8b7a097b7817031a397b593b783957197417341 3 4 (118726736592479) box27679_12_gram35 box27679_12_gram36
private theorem box27679_12_gram34_checked : box27679_12_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram34_run box27679_12_gram34_left_eq box27679_12_gram34_right_eq box27679_12_gram35_checked box27679_12_gram36_checked

def box27679_12_gram30 : Tree 12 := .split 4 0xb193b543b3849143 1 7 (-70971604988718) box27679_12_gram31 box27679_12_gram34
private theorem box27679_12_gram30_checked : box27679_12_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram30_run box27679_12_gram30_left_eq box27679_12_gram30_right_eq box27679_12_gram31_checked box27679_12_gram34_checked

def box27679_12_gram28 : Tree 12 := .split 0 0x0 3 4 (110692205714918) box27679_12_gram29 box27679_12_gram30
private theorem box27679_12_gram28_checked : box27679_12_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram28_run box27679_12_gram28_left_eq box27679_12_gram28_right_eq box27679_12_gram29_checked box27679_12_gram30_checked

def box27679_12_gram18 : Tree 12 := .split 0 0x0 1 7 (-79848293689570) box27679_12_gram19 box27679_12_gram28
private theorem box27679_12_gram18_checked : box27679_12_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram18_run box27679_12_gram18_left_eq box27679_12_gram18_right_eq box27679_12_gram19_checked box27679_12_gram28_checked

def box27679_12_gram16 : Tree 12 := .split 0 0x0 3 4 (94623143959797) box27679_12_gram17 box27679_12_gram18
theorem box27679_12_gram16_checked : box27679_12_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram16_run box27679_12_gram16_left_eq box27679_12_gram16_right_eq box27679_12_gram17_checked box27679_12_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
