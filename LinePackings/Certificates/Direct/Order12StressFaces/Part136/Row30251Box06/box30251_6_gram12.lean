module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box06.Bounds

/-! # Gram checks for row 30251 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30251_6_gram12_run : box30251_6_gram0_right.bind (run row30251Orientation.signs 0 0x0) = box30251_6_gram0_right :=
  run_from_zero row30251Orientation.signs 0 box30251_6_gram0_right

private def box30251_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram0_right 0 0 3 10 (-113219021286511) false).map Grid.toRows)
private def box30251_6_gram12_left : Option (Grid 12) := box30251_6_gram12_leftRows.map Grid.ofRows
private theorem box30251_6_gram12_left_eq : splitChild? row30251Orientation.signs box30251_6_gram0_right 0 0 3 10 (-113219021286511) false = box30251_6_gram12_left := by decide +kernel

private def box30251_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram0_right 0 0 3 10 (-113219021286511) true).map Grid.toRows)
private def box30251_6_gram12_right : Option (Grid 12) := box30251_6_gram12_rightRows.map Grid.ofRows
private theorem box30251_6_gram12_right_eq : splitChild? row30251Orientation.signs box30251_6_gram0_right 0 0 3 10 (-113219021286511) true = box30251_6_gram12_right := by decide +kernel

private theorem box30251_6_gram13_run : box30251_6_gram12_left.bind (run row30251Orientation.signs 0 0x0) = box30251_6_gram12_left :=
  run_from_zero row30251Orientation.signs 0 box30251_6_gram12_left

private def box30251_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram12_left 0 0 0 5 (113065928756824) false).map Grid.toRows)
private def box30251_6_gram13_left : Option (Grid 12) := box30251_6_gram13_leftRows.map Grid.ofRows
private theorem box30251_6_gram13_left_eq : splitChild? row30251Orientation.signs box30251_6_gram12_left 0 0 0 5 (113065928756824) false = box30251_6_gram13_left := by decide +kernel

private def box30251_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram12_left 0 0 0 5 (113065928756824) true).map Grid.toRows)
private def box30251_6_gram13_right : Option (Grid 12) := box30251_6_gram13_rightRows.map Grid.ofRows
private theorem box30251_6_gram13_right_eq : splitChild? row30251Orientation.signs box30251_6_gram12_left 0 0 0 5 (113065928756824) true = box30251_6_gram13_right := by decide +kernel

private theorem box30251_6_gram14_run : box30251_6_gram13_left.bind (run row30251Orientation.signs 0 0x0) = box30251_6_gram13_left :=
  run_from_zero row30251Orientation.signs 0 box30251_6_gram13_left

private def box30251_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram13_left 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box30251_6_gram14_left : Option (Grid 12) := box30251_6_gram14_leftRows.map Grid.ofRows
private theorem box30251_6_gram14_left_eq : splitChild? row30251Orientation.signs box30251_6_gram13_left 0 0 3 5 (-66641564686245) false = box30251_6_gram14_left := by decide +kernel

private def box30251_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram13_left 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box30251_6_gram14_right : Option (Grid 12) := box30251_6_gram14_rightRows.map Grid.ofRows
private theorem box30251_6_gram14_right_eq : splitChild? row30251Orientation.signs box30251_6_gram13_left 0 0 3 5 (-66641564686245) true = box30251_6_gram14_right := by decide +kernel

private theorem box30251_6_gram15_run : box30251_6_gram14_left.bind (run row30251Orientation.signs 0 0x0) = box30251_6_gram14_left :=
  run_from_zero row30251Orientation.signs 0 box30251_6_gram14_left

private def box30251_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram14_left 0 0 3 10 (-159796477886777) false).map Grid.toRows)
private def box30251_6_gram15_left : Option (Grid 12) := box30251_6_gram15_leftRows.map Grid.ofRows
private theorem box30251_6_gram15_left_eq : splitChild? row30251Orientation.signs box30251_6_gram14_left 0 0 3 10 (-159796477886777) false = box30251_6_gram15_left := by decide +kernel

private def box30251_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram14_left 0 0 3 10 (-159796477886777) true).map Grid.toRows)
private def box30251_6_gram15_right : Option (Grid 12) := box30251_6_gram15_rightRows.map Grid.ofRows
private theorem box30251_6_gram15_right_eq : splitChild? row30251Orientation.signs box30251_6_gram14_left 0 0 3 10 (-159796477886777) true = box30251_6_gram15_right := by decide +kernel

private def box30251_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram15_left.bind (run row30251Orientation.signs 3 0x807387a3a853))).map Grid.toRows)
private def box30251_6_gram16_run0 : Option (Grid 12) := box30251_6_gram16_run0Rows.map Grid.ofRows
private theorem box30251_6_gram16_run0_eq : (box30251_6_gram15_left.bind (run row30251Orientation.signs 3 0x807387a3a853)) = box30251_6_gram16_run0 := by decide +kernel

private theorem box30251_6_gram16_run : box30251_6_gram15_left.bind (run row30251Orientation.signs 3 0x807387a3a853) = box30251_6_gram16_run0 :=
  box30251_6_gram16_run0_eq

private def box30251_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram16_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box30251_6_gram16_left : Option (Grid 12) := box30251_6_gram16_leftRows.map Grid.ofRows
private theorem box30251_6_gram16_left_eq : splitChild? row30251Orientation.signs box30251_6_gram16_run0 0 0 0 5 (66565018421401) false = box30251_6_gram16_left := by decide +kernel

private def box30251_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram16_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box30251_6_gram16_right : Option (Grid 12) := box30251_6_gram16_rightRows.map Grid.ofRows
private theorem box30251_6_gram16_right_eq : splitChild? row30251Orientation.signs box30251_6_gram16_run0 0 0 0 5 (66565018421401) true = box30251_6_gram16_right := by decide +kernel

private def box30251_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram16_left.bind (run row30251Orientation.signs 6 0x502121505021215050212150))).map Grid.toRows)
private def box30251_6_gram17_run0 : Option (Grid 12) := box30251_6_gram17_run0Rows.map Grid.ofRows
private theorem box30251_6_gram17_run0_eq : (box30251_6_gram16_left.bind (run row30251Orientation.signs 6 0x502121505021215050212150)) = box30251_6_gram17_run0 := by decide +kernel

private theorem box30251_6_gram17_run : box30251_6_gram16_left.bind (run row30251Orientation.signs 6 0x502121505021215050212150) = box30251_6_gram17_run0 :=
  box30251_6_gram17_run0_eq

private def box30251_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram17_run0 0 0 3 5 (-89930292986378) false).map Grid.toRows)
private def box30251_6_gram17_left : Option (Grid 12) := box30251_6_gram17_leftRows.map Grid.ofRows
private theorem box30251_6_gram17_left_eq : splitChild? row30251Orientation.signs box30251_6_gram17_run0 0 0 3 5 (-89930292986378) false = box30251_6_gram17_left := by decide +kernel

private def box30251_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram17_run0 0 0 3 5 (-89930292986378) true).map Grid.toRows)
private def box30251_6_gram17_right : Option (Grid 12) := box30251_6_gram17_rightRows.map Grid.ofRows
private theorem box30251_6_gram17_right_eq : splitChild? row30251Orientation.signs box30251_6_gram17_run0 0 0 3 5 (-89930292986378) true = box30251_6_gram17_right := by decide +kernel

private def box30251_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram17_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530))).map Grid.toRows)
private def box30251_6_gram18_run0 : Option (Grid 12) := box30251_6_gram18_run0Rows.map Grid.ofRows
private theorem box30251_6_gram18_run0_eq : (box30251_6_gram17_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530)) = box30251_6_gram18_run0 := by decide +kernel

private theorem box30251_6_gram18_run : box30251_6_gram17_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530) = box30251_6_gram18_run0 :=
  box30251_6_gram18_run0_eq

def box30251_6_gram18 : Tree 12 := .close 4 0x53a7a37575a37530
private theorem box30251_6_gram18_checked : box30251_6_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram18_run (by decide +kernel)

private def box30251_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram17_right.bind (run row30251Orientation.signs 30 0x632032103165657360a261526052768175a071a5a67365738753a0536582768175a08250215081307130612071a575a3a083a8538753805360533180))).map Grid.toRows)
private def box30251_6_gram19_run0 : Option (Grid 12) := box30251_6_gram19_run0Rows.map Grid.ofRows
private theorem box30251_6_gram19_run0_eq : (box30251_6_gram17_right.bind (run row30251Orientation.signs 30 0x632032103165657360a261526052768175a071a5a67365738753a0536582768175a08250215081307130612071a575a3a083a8538753805360533180)) = box30251_6_gram19_run0 := by decide +kernel

private theorem box30251_6_gram19_run : box30251_6_gram17_right.bind (run row30251Orientation.signs 30 0x632032103165657360a261526052768175a071a5a67365738753a0536582768175a08250215081307130612071a575a3a083a8538753805360533180) = box30251_6_gram19_run0 :=
  box30251_6_gram19_run0_eq

def box30251_6_gram19 : Tree 12 := .close 30 0x632032103165657360a261526052768175a071a5a67365738753a0536582768175a08250215081307130612071a575a3a083a8538753805360533180
private theorem box30251_6_gram19_checked : box30251_6_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram19_run (by decide +kernel)

def box30251_6_gram17 : Tree 12 := .split 6 0x502121505021215050212150 3 5 (-89930292986378) box30251_6_gram18 box30251_6_gram19
private theorem box30251_6_gram17_checked : box30251_6_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram17_run box30251_6_gram17_left_eq box30251_6_gram17_right_eq box30251_6_gram18_checked box30251_6_gram19_checked

private def box30251_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram16_right.bind (run row30251Orientation.signs 4 0x7130318080532150))).map Grid.toRows)
private def box30251_6_gram20_run0 : Option (Grid 12) := box30251_6_gram20_run0Rows.map Grid.ofRows
private theorem box30251_6_gram20_run0_eq : (box30251_6_gram16_right.bind (run row30251Orientation.signs 4 0x7130318080532150)) = box30251_6_gram20_run0 := by decide +kernel

private theorem box30251_6_gram20_run : box30251_6_gram16_right.bind (run row30251Orientation.signs 4 0x7130318080532150) = box30251_6_gram20_run0 :=
  box30251_6_gram20_run0_eq

private def box30251_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram20_run0 0 0 3 5 (-89930292986378) false).map Grid.toRows)
private def box30251_6_gram20_left : Option (Grid 12) := box30251_6_gram20_leftRows.map Grid.ofRows
private theorem box30251_6_gram20_left_eq : splitChild? row30251Orientation.signs box30251_6_gram20_run0 0 0 3 5 (-89930292986378) false = box30251_6_gram20_left := by decide +kernel

private def box30251_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram20_run0 0 0 3 5 (-89930292986378) true).map Grid.toRows)
private def box30251_6_gram20_right : Option (Grid 12) := box30251_6_gram20_rightRows.map Grid.ofRows
private theorem box30251_6_gram20_right_eq : splitChild? row30251Orientation.signs box30251_6_gram20_run0 0 0 3 5 (-89930292986378) true = box30251_6_gram20_right := by decide +kernel

private def box30251_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram20_left.bind (run row30251Orientation.signs 5 0xa573753053a775a37530))).map Grid.toRows)
private def box30251_6_gram21_run0 : Option (Grid 12) := box30251_6_gram21_run0Rows.map Grid.ofRows
private theorem box30251_6_gram21_run0_eq : (box30251_6_gram20_left.bind (run row30251Orientation.signs 5 0xa573753053a775a37530)) = box30251_6_gram21_run0 := by decide +kernel

private theorem box30251_6_gram21_run : box30251_6_gram20_left.bind (run row30251Orientation.signs 5 0xa573753053a775a37530) = box30251_6_gram21_run0 :=
  box30251_6_gram21_run0_eq

def box30251_6_gram21 : Tree 12 := .close 5 0xa573753053a775a37530
private theorem box30251_6_gram21_checked : box30251_6_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram21_run (by decide +kernel)

private def box30251_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram20_right.bind (run row30251Orientation.signs 32 0x813080a6a086a0626052a651653131606120a1863165a083a673657361536053615260527681657361527681713065738073875376813180612071a575a3a853875380536053))).map Grid.toRows)
private def box30251_6_gram22_run0 : Option (Grid 12) := box30251_6_gram22_run0Rows.map Grid.ofRows
private theorem box30251_6_gram22_run0_eq : (box30251_6_gram20_right.bind (run row30251Orientation.signs 32 0x813080a6a086a0626052a651653131606120a1863165a083a673657361536053615260527681657361527681713065738073875376813180612071a575a3a853875380536053)) = box30251_6_gram22_run0 := by decide +kernel

private def box30251_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram22_run0.bind (run row30251Orientation.signs 3 0x813080a6a086))).map Grid.toRows)
private def box30251_6_gram22_run32 : Option (Grid 12) := box30251_6_gram22_run32Rows.map Grid.ofRows
private theorem box30251_6_gram22_run32_eq : (box30251_6_gram22_run0.bind (run row30251Orientation.signs 3 0x813080a6a086)) = box30251_6_gram22_run32 := by decide +kernel

private theorem box30251_6_gram22_run : box30251_6_gram20_right.bind (run row30251Orientation.signs 35 0x813080a6a086a0626052a651653131606120a1863165a083a673657361536053615260527681657361527681713065738073875376813180612071a575a3a853875380536053) = box30251_6_gram22_run32 :=
  run_from_eq row30251Orientation.signs 32 3 0x813080a6a086a0626052a651653131606120a1863165a083a673657361536053615260527681657361527681713065738073875376813180612071a575a3a853875380536053 box30251_6_gram22_run0_eq (box30251_6_gram22_run32_eq)

def box30251_6_gram22 : Tree 12 := .close 35 0x813080a6a086a0626052a651653131606120a1863165a083a673657361536053615260527681657361527681713065738073875376813180612071a575a3a853875380536053
private theorem box30251_6_gram22_checked : box30251_6_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram22_run (by decide +kernel)

def box30251_6_gram20 : Tree 12 := .split 4 0x7130318080532150 3 5 (-89930292986378) box30251_6_gram21 box30251_6_gram22
private theorem box30251_6_gram20_checked : box30251_6_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram20_run box30251_6_gram20_left_eq box30251_6_gram20_right_eq box30251_6_gram21_checked box30251_6_gram22_checked

def box30251_6_gram16 : Tree 12 := .split 3 0x807387a3a853 0 5 (66565018421401) box30251_6_gram17 box30251_6_gram20
private theorem box30251_6_gram16_checked : box30251_6_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram16_run box30251_6_gram16_left_eq box30251_6_gram16_right_eq box30251_6_gram17_checked box30251_6_gram20_checked

private def box30251_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram15_right.bind (run row30251Orientation.signs 7 0xa6737683a0838073875375a3a853))).map Grid.toRows)
private def box30251_6_gram23_run0 : Option (Grid 12) := box30251_6_gram23_run0Rows.map Grid.ofRows
private theorem box30251_6_gram23_run0_eq : (box30251_6_gram15_right.bind (run row30251Orientation.signs 7 0xa6737683a0838073875375a3a853)) = box30251_6_gram23_run0 := by decide +kernel

private theorem box30251_6_gram23_run : box30251_6_gram15_right.bind (run row30251Orientation.signs 7 0xa6737683a0838073875375a3a853) = box30251_6_gram23_run0 :=
  box30251_6_gram23_run0_eq

private def box30251_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram23_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box30251_6_gram23_left : Option (Grid 12) := box30251_6_gram23_leftRows.map Grid.ofRows
private theorem box30251_6_gram23_left_eq : splitChild? row30251Orientation.signs box30251_6_gram23_run0 0 0 0 5 (66565018421401) false = box30251_6_gram23_left := by decide +kernel

private def box30251_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram23_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box30251_6_gram23_right : Option (Grid 12) := box30251_6_gram23_rightRows.map Grid.ofRows
private theorem box30251_6_gram23_right_eq : splitChild? row30251Orientation.signs box30251_6_gram23_run0 0 0 0 5 (66565018421401) true = box30251_6_gram23_right := by decide +kernel

private def box30251_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram23_left.bind (run row30251Orientation.signs 32 0x503253a032a03270a350a250725072a5a083807387537053a062603275a0a8703250a083a67380738753a062502175a0a870a8507650a083a67380738753a062603275a0a850765032502150a083a67380738753a06260328021502175a0765032502150a083a67380738753a0626032502175a0765032502150a673a06260325021765032502150a6736053502176502150502121506053a05250212150))).map Grid.toRows)
private def box30251_6_gram24_run0 : Option (Grid 12) := box30251_6_gram24_run0Rows.map Grid.ofRows
private theorem box30251_6_gram24_run0_eq : (box30251_6_gram23_left.bind (run row30251Orientation.signs 32 0x503253a032a03270a350a250725072a5a083807387537053a062603275a0a8703250a083a67380738753a062502175a0a870a8507650a083a67380738753a062603275a0a850765032502150a083a67380738753a06260328021502175a0765032502150a083a67380738753a0626032502175a0765032502150a673a06260325021765032502150a6736053502176502150502121506053a05250212150)) = box30251_6_gram24_run0 := by decide +kernel

private def box30251_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram24_run0.bind (run row30251Orientation.signs 32 0x503253a032a03270a350a250725072a5a083807387537053a062603275a0a8703250a083a67380738753a062502175a0a870a8507650a083a67380738753a062603275a0a850765032502150a083a67380738753a06260328021502175a0))).map Grid.toRows)
private def box30251_6_gram24_run32 : Option (Grid 12) := box30251_6_gram24_run32Rows.map Grid.ofRows
private theorem box30251_6_gram24_run32_eq : (box30251_6_gram24_run0.bind (run row30251Orientation.signs 32 0x503253a032a03270a350a250725072a5a083807387537053a062603275a0a8703250a083a67380738753a062502175a0a870a8507650a083a67380738753a062603275a0a850765032502150a083a67380738753a06260328021502175a0)) = box30251_6_gram24_run32 := by decide +kernel

private def box30251_6_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram24_run32.bind (run row30251Orientation.signs 15 0x503253a032a03270a350a250725072a5a083807387537053a062603275a0))).map Grid.toRows)
private def box30251_6_gram24_run64 : Option (Grid 12) := box30251_6_gram24_run64Rows.map Grid.ofRows
private theorem box30251_6_gram24_run64_eq : (box30251_6_gram24_run32.bind (run row30251Orientation.signs 15 0x503253a032a03270a350a250725072a5a083807387537053a062603275a0)) = box30251_6_gram24_run64 := by decide +kernel

private theorem box30251_6_gram24_run : box30251_6_gram23_left.bind (run row30251Orientation.signs 79 0x503253a032a03270a350a250725072a5a083807387537053a062603275a0a8703250a083a67380738753a062502175a0a870a8507650a083a67380738753a062603275a0a850765032502150a083a67380738753a06260328021502175a0765032502150a083a67380738753a0626032502175a0765032502150a673a06260325021765032502150a6736053502176502150502121506053a05250212150) = box30251_6_gram24_run64 :=
  run_from_eq row30251Orientation.signs 32 47 0x503253a032a03270a350a250725072a5a083807387537053a062603275a0a8703250a083a67380738753a062502175a0a870a8507650a083a67380738753a062603275a0a850765032502150a083a67380738753a06260328021502175a0765032502150a083a67380738753a0626032502175a0765032502150a673a06260325021765032502150a6736053502176502150502121506053a05250212150 box30251_6_gram24_run0_eq (run_from_eq row30251Orientation.signs 32 15 0x503253a032a03270a350a250725072a5a083807387537053a062603275a0a8703250a083a67380738753a062502175a0a870a8507650a083a67380738753a062603275a0a850765032502150a083a67380738753a06260328021502175a0 box30251_6_gram24_run32_eq (box30251_6_gram24_run64_eq))

def box30251_6_gram24 : Tree 12 := .close 79 0x503253a032a03270a350a250725072a5a083807387537053a062603275a0a8703250a083a67380738753a062502175a0a870a8507650a083a67380738753a062603275a0a850765032502150a083a67380738753a06260328021502175a0765032502150a083a67380738753a0626032502175a0765032502150a673a06260325021765032502150a6736053502176502150502121506053a05250212150
private theorem box30251_6_gram24_checked : box30251_6_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram24_run (by decide +kernel)

private def box30251_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram23_right.bind (run row30251Orientation.signs 3 0x713031802150))).map Grid.toRows)
private def box30251_6_gram25_run0 : Option (Grid 12) := box30251_6_gram25_run0Rows.map Grid.ofRows
private theorem box30251_6_gram25_run0_eq : (box30251_6_gram23_right.bind (run row30251Orientation.signs 3 0x713031802150)) = box30251_6_gram25_run0 := by decide +kernel

private theorem box30251_6_gram25_run : box30251_6_gram23_right.bind (run row30251Orientation.signs 3 0x713031802150) = box30251_6_gram25_run0 :=
  box30251_6_gram25_run0_eq

private def box30251_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram25_run0 0 0 3 5 (-89930292986378) false).map Grid.toRows)
private def box30251_6_gram25_left : Option (Grid 12) := box30251_6_gram25_leftRows.map Grid.ofRows
private theorem box30251_6_gram25_left_eq : splitChild? row30251Orientation.signs box30251_6_gram25_run0 0 0 3 5 (-89930292986378) false = box30251_6_gram25_left := by decide +kernel

private def box30251_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram25_run0 0 0 3 5 (-89930292986378) true).map Grid.toRows)
private def box30251_6_gram25_right : Option (Grid 12) := box30251_6_gram25_rightRows.map Grid.ofRows
private theorem box30251_6_gram25_right_eq : splitChild? row30251Orientation.signs box30251_6_gram25_run0 0 0 3 5 (-89930292986378) true = box30251_6_gram25_right := by decide +kernel

private def box30251_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram25_left.bind (run row30251Orientation.signs 20 0xa08680a3a083a67380738753a0627681a051a120612071a575a3a683a0838073a853875380536053))).map Grid.toRows)
private def box30251_6_gram26_run0 : Option (Grid 12) := box30251_6_gram26_run0Rows.map Grid.ofRows
private theorem box30251_6_gram26_run0_eq : (box30251_6_gram25_left.bind (run row30251Orientation.signs 20 0xa08680a3a083a67380738753a0627681a051a120612071a575a3a683a0838073a853875380536053)) = box30251_6_gram26_run0 := by decide +kernel

private theorem box30251_6_gram26_run : box30251_6_gram25_left.bind (run row30251Orientation.signs 20 0xa08680a3a083a67380738753a0627681a051a120612071a575a3a683a0838073a853875380536053) = box30251_6_gram26_run0 :=
  box30251_6_gram26_run0_eq

def box30251_6_gram26 : Tree 12 := .close 20 0xa08680a3a083a67380738753a0627681a051a120612071a575a3a683a0838073a853875380536053
private theorem box30251_6_gram26_checked : box30251_6_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram26_run (by decide +kernel)

private def box30251_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram25_right.bind (run row30251Orientation.signs 20 0x708680a360a2a0626052a051a186a083a6736573807387537681612071a575a3a853875380536053))).map Grid.toRows)
private def box30251_6_gram27_run0 : Option (Grid 12) := box30251_6_gram27_run0Rows.map Grid.ofRows
private theorem box30251_6_gram27_run0_eq : (box30251_6_gram25_right.bind (run row30251Orientation.signs 20 0x708680a360a2a0626052a051a186a083a6736573807387537681612071a575a3a853875380536053)) = box30251_6_gram27_run0 := by decide +kernel

private theorem box30251_6_gram27_run : box30251_6_gram25_right.bind (run row30251Orientation.signs 20 0x708680a360a2a0626052a051a186a083a6736573807387537681612071a575a3a853875380536053) = box30251_6_gram27_run0 :=
  box30251_6_gram27_run0_eq

def box30251_6_gram27 : Tree 12 := .close 20 0x708680a360a2a0626052a051a186a083a6736573807387537681612071a575a3a853875380536053
private theorem box30251_6_gram27_checked : box30251_6_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram27_run (by decide +kernel)

def box30251_6_gram25 : Tree 12 := .split 3 0x713031802150 3 5 (-89930292986378) box30251_6_gram26 box30251_6_gram27
private theorem box30251_6_gram25_checked : box30251_6_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram25_run box30251_6_gram25_left_eq box30251_6_gram25_right_eq box30251_6_gram26_checked box30251_6_gram27_checked

def box30251_6_gram23 : Tree 12 := .split 7 0xa6737683a0838073875375a3a853 0 5 (66565018421401) box30251_6_gram24 box30251_6_gram25
private theorem box30251_6_gram23_checked : box30251_6_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram23_run box30251_6_gram23_left_eq box30251_6_gram23_right_eq box30251_6_gram24_checked box30251_6_gram25_checked

def box30251_6_gram15 : Tree 12 := .split 0 0x0 3 10 (-159796477886777) box30251_6_gram16 box30251_6_gram23
private theorem box30251_6_gram15_checked : box30251_6_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram15_run box30251_6_gram15_left_eq box30251_6_gram15_right_eq box30251_6_gram16_checked box30251_6_gram23_checked

private theorem box30251_6_gram28_run : box30251_6_gram14_right.bind (run row30251Orientation.signs 0 0x0) = box30251_6_gram14_right :=
  run_from_zero row30251Orientation.signs 0 box30251_6_gram14_right

private def box30251_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram14_right 0 0 3 10 (-159796477886777) false).map Grid.toRows)
private def box30251_6_gram28_left : Option (Grid 12) := box30251_6_gram28_leftRows.map Grid.ofRows
private theorem box30251_6_gram28_left_eq : splitChild? row30251Orientation.signs box30251_6_gram14_right 0 0 3 10 (-159796477886777) false = box30251_6_gram28_left := by decide +kernel

private def box30251_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram14_right 0 0 3 10 (-159796477886777) true).map Grid.toRows)
private def box30251_6_gram28_right : Option (Grid 12) := box30251_6_gram28_rightRows.map Grid.ofRows
private theorem box30251_6_gram28_right_eq : splitChild? row30251Orientation.signs box30251_6_gram14_right 0 0 3 10 (-159796477886777) true = box30251_6_gram28_right := by decide +kernel

private def box30251_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram28_left.bind (run row30251Orientation.signs 8 0x8753615353a775837183807387a3a853))).map Grid.toRows)
private def box30251_6_gram29_run0 : Option (Grid 12) := box30251_6_gram29_run0Rows.map Grid.ofRows
private theorem box30251_6_gram29_run0_eq : (box30251_6_gram28_left.bind (run row30251Orientation.signs 8 0x8753615353a775837183807387a3a853)) = box30251_6_gram29_run0 := by decide +kernel

private theorem box30251_6_gram29_run : box30251_6_gram28_left.bind (run row30251Orientation.signs 8 0x8753615353a775837183807387a3a853) = box30251_6_gram29_run0 :=
  box30251_6_gram29_run0_eq

private def box30251_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram29_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box30251_6_gram29_left : Option (Grid 12) := box30251_6_gram29_leftRows.map Grid.ofRows
private theorem box30251_6_gram29_left_eq : splitChild? row30251Orientation.signs box30251_6_gram29_run0 0 0 0 5 (66565018421401) false = box30251_6_gram29_left := by decide +kernel

private def box30251_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram29_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box30251_6_gram29_right : Option (Grid 12) := box30251_6_gram29_rightRows.map Grid.ofRows
private theorem box30251_6_gram29_right_eq : splitChild? row30251Orientation.signs box30251_6_gram29_run0 0 0 0 5 (66565018421401) true = box30251_6_gram29_right := by decide +kernel

private def box30251_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram29_left.bind (run row30251Orientation.signs 18 0x532032103251315050213180215080215021215050212150502121505021215050212150))).map Grid.toRows)
private def box30251_6_gram30_run0 : Option (Grid 12) := box30251_6_gram30_run0Rows.map Grid.ofRows
private theorem box30251_6_gram30_run0_eq : (box30251_6_gram29_left.bind (run row30251Orientation.signs 18 0x532032103251315050213180215080215021215050212150502121505021215050212150)) = box30251_6_gram30_run0 := by decide +kernel

private theorem box30251_6_gram30_run : box30251_6_gram29_left.bind (run row30251Orientation.signs 18 0x532032103251315050213180215080215021215050212150502121505021215050212150) = box30251_6_gram30_run0 :=
  box30251_6_gram30_run0_eq

def box30251_6_gram30 : Tree 12 := .close 18 0x532032103251315050213180215080215021215050212150502121505021215050212150
private theorem box30251_6_gram30_checked : box30251_6_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram30_run (by decide +kernel)

private def box30251_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram29_right.bind (run row30251Orientation.signs 4 0x7130318080532150))).map Grid.toRows)
private def box30251_6_gram31_run0 : Option (Grid 12) := box30251_6_gram31_run0Rows.map Grid.ofRows
private theorem box30251_6_gram31_run0_eq : (box30251_6_gram29_right.bind (run row30251Orientation.signs 4 0x7130318080532150)) = box30251_6_gram31_run0 := by decide +kernel

private theorem box30251_6_gram31_run : box30251_6_gram29_right.bind (run row30251Orientation.signs 4 0x7130318080532150) = box30251_6_gram31_run0 :=
  box30251_6_gram31_run0_eq

private def box30251_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram31_run0 0 0 3 10 (-183085206186910) false).map Grid.toRows)
private def box30251_6_gram31_left : Option (Grid 12) := box30251_6_gram31_leftRows.map Grid.ofRows
private theorem box30251_6_gram31_left_eq : splitChild? row30251Orientation.signs box30251_6_gram31_run0 0 0 3 10 (-183085206186910) false = box30251_6_gram31_left := by decide +kernel

private def box30251_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram31_run0 0 0 3 10 (-183085206186910) true).map Grid.toRows)
private def box30251_6_gram31_right : Option (Grid 12) := box30251_6_gram31_rightRows.map Grid.ofRows
private theorem box30251_6_gram31_right_eq : splitChild? row30251Orientation.signs box30251_6_gram31_run0 0 0 3 10 (-183085206186910) true = box30251_6_gram31_right := by decide +kernel

private def box30251_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram31_left.bind (run row30251Orientation.signs 32 0x61206187608780a6718671a4a18487a37083a6737063a85387536153805360a26152768171a0612074a853a76087a37571a475a3a083a67365738073a8538753615380537681612084a975a874a853a7608784a5a985a18487a3a073a853))).map Grid.toRows)
private def box30251_6_gram32_run0 : Option (Grid 12) := box30251_6_gram32_run0Rows.map Grid.ofRows
private theorem box30251_6_gram32_run0_eq : (box30251_6_gram31_left.bind (run row30251Orientation.signs 32 0x61206187608780a6718671a4a18487a37083a6737063a85387536153805360a26152768171a0612074a853a76087a37571a475a3a083a67365738073a8538753615380537681612084a975a874a853a7608784a5a985a18487a3a073a853)) = box30251_6_gram32_run0 := by decide +kernel

private def box30251_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram32_run0.bind (run row30251Orientation.signs 15 0x61206187608780a6718671a4a18487a37083a6737063a853875361538053))).map Grid.toRows)
private def box30251_6_gram32_run32 : Option (Grid 12) := box30251_6_gram32_run32Rows.map Grid.ofRows
private theorem box30251_6_gram32_run32_eq : (box30251_6_gram32_run0.bind (run row30251Orientation.signs 15 0x61206187608780a6718671a4a18487a37083a6737063a853875361538053)) = box30251_6_gram32_run32 := by decide +kernel

private theorem box30251_6_gram32_run : box30251_6_gram31_left.bind (run row30251Orientation.signs 47 0x61206187608780a6718671a4a18487a37083a6737063a85387536153805360a26152768171a0612074a853a76087a37571a475a3a083a67365738073a8538753615380537681612084a975a874a853a7608784a5a985a18487a3a073a853) = box30251_6_gram32_run32 :=
  run_from_eq row30251Orientation.signs 32 15 0x61206187608780a6718671a4a18487a37083a6737063a85387536153805360a26152768171a0612074a853a76087a37571a475a3a083a67365738073a8538753615380537681612084a975a874a853a7608784a5a985a18487a3a073a853 box30251_6_gram32_run0_eq (box30251_6_gram32_run32_eq)

def box30251_6_gram32 : Tree 12 := .close 47 0x61206187608780a6718671a4a18487a37083a6737063a85387536153805360a26152768171a0612074a853a76087a37571a475a3a083a67365738073a8538753615380537681612084a975a874a853a7608784a5a985a18487a3a073a853
private theorem box30251_6_gram32_checked : box30251_6_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram32_run (by decide +kernel)

private def box30251_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram31_right.bind (run row30251Orientation.signs 16 0xa084a873876060a280626052a083a6736573807376816120608771a587a375a3))).map Grid.toRows)
private def box30251_6_gram33_run0 : Option (Grid 12) := box30251_6_gram33_run0Rows.map Grid.ofRows
private theorem box30251_6_gram33_run0_eq : (box30251_6_gram31_right.bind (run row30251Orientation.signs 16 0xa084a873876060a280626052a083a6736573807376816120608771a587a375a3)) = box30251_6_gram33_run0 := by decide +kernel

private theorem box30251_6_gram33_run : box30251_6_gram31_right.bind (run row30251Orientation.signs 16 0xa084a873876060a280626052a083a6736573807376816120608771a587a375a3) = box30251_6_gram33_run0 :=
  box30251_6_gram33_run0_eq

def box30251_6_gram33 : Tree 12 := .close 16 0xa084a873876060a280626052a083a6736573807376816120608771a587a375a3
private theorem box30251_6_gram33_checked : box30251_6_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram33_run (by decide +kernel)

def box30251_6_gram31 : Tree 12 := .split 4 0x7130318080532150 3 10 (-183085206186910) box30251_6_gram32 box30251_6_gram33
private theorem box30251_6_gram31_checked : box30251_6_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram31_run box30251_6_gram31_left_eq box30251_6_gram31_right_eq box30251_6_gram32_checked box30251_6_gram33_checked

def box30251_6_gram29 : Tree 12 := .split 8 0x8753615353a775837183807387a3a853 0 5 (66565018421401) box30251_6_gram30 box30251_6_gram31
private theorem box30251_6_gram29_checked : box30251_6_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram29_run box30251_6_gram29_left_eq box30251_6_gram29_right_eq box30251_6_gram30_checked box30251_6_gram31_checked

private def box30251_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram28_right.bind (run row30251Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box30251_6_gram34_run0 : Option (Grid 12) := box30251_6_gram34_run0Rows.map Grid.ofRows
private theorem box30251_6_gram34_run0_eq : (box30251_6_gram28_right.bind (run row30251Orientation.signs 1 0x75a3)) = box30251_6_gram34_run0 := by decide +kernel

private theorem box30251_6_gram34_run : box30251_6_gram28_right.bind (run row30251Orientation.signs 1 0x75a3) = box30251_6_gram34_run0 :=
  box30251_6_gram34_run0_eq

private def box30251_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram34_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box30251_6_gram34_left : Option (Grid 12) := box30251_6_gram34_leftRows.map Grid.ofRows
private theorem box30251_6_gram34_left_eq : splitChild? row30251Orientation.signs box30251_6_gram34_run0 0 0 0 5 (66565018421401) false = box30251_6_gram34_left := by decide +kernel

private def box30251_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram34_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box30251_6_gram34_right : Option (Grid 12) := box30251_6_gram34_rightRows.map Grid.ofRows
private theorem box30251_6_gram34_right_eq : splitChild? row30251Orientation.signs box30251_6_gram34_run0 0 0 0 5 (66565018421401) true = box30251_6_gram34_right := by decide +kernel

private def box30251_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram34_left.bind (run row30251Orientation.signs 32 0xa0838063a853a053a0626052603232518031532131503120321065733260765060526573318076506052603280215021215032108265a6736573502131807650215060328021502121503210a05250212150))).map Grid.toRows)
private def box30251_6_gram35_run0 : Option (Grid 12) := box30251_6_gram35_run0Rows.map Grid.ofRows
private theorem box30251_6_gram35_run0_eq : (box30251_6_gram34_left.bind (run row30251Orientation.signs 32 0xa0838063a853a053a0626052603232518031532131503120321065733260765060526573318076506052603280215021215032108265a6736573502131807650215060328021502121503210a05250212150)) = box30251_6_gram35_run0 := by decide +kernel

private def box30251_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram35_run0.bind (run row30251Orientation.signs 9 0xa0838063a853a053a0626052603232518031))).map Grid.toRows)
private def box30251_6_gram35_run32 : Option (Grid 12) := box30251_6_gram35_run32Rows.map Grid.ofRows
private theorem box30251_6_gram35_run32_eq : (box30251_6_gram35_run0.bind (run row30251Orientation.signs 9 0xa0838063a853a053a0626052603232518031)) = box30251_6_gram35_run32 := by decide +kernel

private theorem box30251_6_gram35_run : box30251_6_gram34_left.bind (run row30251Orientation.signs 41 0xa0838063a853a053a0626052603232518031532131503120321065733260765060526573318076506052603280215021215032108265a6736573502131807650215060328021502121503210a05250212150) = box30251_6_gram35_run32 :=
  run_from_eq row30251Orientation.signs 32 9 0xa0838063a853a053a0626052603232518031532131503120321065733260765060526573318076506052603280215021215032108265a6736573502131807650215060328021502121503210a05250212150 box30251_6_gram35_run0_eq (box30251_6_gram35_run32_eq)

def box30251_6_gram35 : Tree 12 := .close 41 0xa0838063a853a053a0626052603232518031532131503120321065733260765060526573318076506052603280215021215032108265a6736573502131807650215060328021502121503210a05250212150
private theorem box30251_6_gram35_checked : box30251_6_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram35_run (by decide +kernel)

private def box30251_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram34_right.bind (run row30251Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30251_6_gram36_run0 : Option (Grid 12) := box30251_6_gram36_run0Rows.map Grid.ofRows
private theorem box30251_6_gram36_run0_eq : (box30251_6_gram34_right.bind (run row30251Orientation.signs 2 0x32102150)) = box30251_6_gram36_run0 := by decide +kernel

private theorem box30251_6_gram36_run : box30251_6_gram34_right.bind (run row30251Orientation.signs 2 0x32102150) = box30251_6_gram36_run0 :=
  box30251_6_gram36_run0_eq

private def box30251_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram36_run0 0 0 3 5 (-43352836386112) false).map Grid.toRows)
private def box30251_6_gram36_left : Option (Grid 12) := box30251_6_gram36_leftRows.map Grid.ofRows
private theorem box30251_6_gram36_left_eq : splitChild? row30251Orientation.signs box30251_6_gram36_run0 0 0 3 5 (-43352836386112) false = box30251_6_gram36_left := by decide +kernel

private def box30251_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram36_run0 0 0 3 5 (-43352836386112) true).map Grid.toRows)
private def box30251_6_gram36_right : Option (Grid 12) := box30251_6_gram36_rightRows.map Grid.ofRows
private theorem box30251_6_gram36_right_eq : splitChild? row30251Orientation.signs box30251_6_gram36_run0 0 0 3 5 (-43352836386112) true = box30251_6_gram36_right := by decide +kernel

private def box30251_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram36_left.bind (run row30251Orientation.signs 32 0x87a2a8618761a6518651863165317150713061303120a18672856185a67365738273726360a28760326076506120a0838063605360a2658260528265a67365737681a0517130615361523180a083657380738753765071a5728575a3a853875380536053))).map Grid.toRows)
private def box30251_6_gram37_run0 : Option (Grid 12) := box30251_6_gram37_run0Rows.map Grid.ofRows
private theorem box30251_6_gram37_run0_eq : (box30251_6_gram36_left.bind (run row30251Orientation.signs 32 0x87a2a8618761a6518651863165317150713061303120a18672856185a67365738273726360a28760326076506120a0838063605360a2658260528265a67365737681a0517130615361523180a083657380738753765071a5728575a3a853875380536053)) = box30251_6_gram37_run0 := by decide +kernel

private def box30251_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram37_run0.bind (run row30251Orientation.signs 18 0x87a2a8618761a6518651863165317150713061303120a18672856185a673657382737263))).map Grid.toRows)
private def box30251_6_gram37_run32 : Option (Grid 12) := box30251_6_gram37_run32Rows.map Grid.ofRows
private theorem box30251_6_gram37_run32_eq : (box30251_6_gram37_run0.bind (run row30251Orientation.signs 18 0x87a2a8618761a6518651863165317150713061303120a18672856185a673657382737263)) = box30251_6_gram37_run32 := by decide +kernel

private theorem box30251_6_gram37_run : box30251_6_gram36_left.bind (run row30251Orientation.signs 50 0x87a2a8618761a6518651863165317150713061303120a18672856185a67365738273726360a28760326076506120a0838063605360a2658260528265a67365737681a0517130615361523180a083657380738753765071a5728575a3a853875380536053) = box30251_6_gram37_run32 :=
  run_from_eq row30251Orientation.signs 32 18 0x87a2a8618761a6518651863165317150713061303120a18672856185a67365738273726360a28760326076506120a0838063605360a2658260528265a67365737681a0517130615361523180a083657380738753765071a5728575a3a853875380536053 box30251_6_gram37_run0_eq (box30251_6_gram37_run32_eq)

def box30251_6_gram37 : Tree 12 := .close 50 0x87a2a8618761a6518651863165317150713061303120a18672856185a67365738273726360a28760326076506120a0838063605360a2658260528265a67365737681a0517130615361523180a083657380738753765071a5728575a3a853875380536053
private theorem box30251_6_gram37_checked : box30251_6_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram37_run (by decide +kernel)

private def box30251_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram36_right.bind (run row30251Orientation.signs 21 0x206360a2a083a673806360a27650a08380636052a051a6736573321076b83185a18475a3a85387538053))).map Grid.toRows)
private def box30251_6_gram38_run0 : Option (Grid 12) := box30251_6_gram38_run0Rows.map Grid.ofRows
private theorem box30251_6_gram38_run0_eq : (box30251_6_gram36_right.bind (run row30251Orientation.signs 21 0x206360a2a083a673806360a27650a08380636052a051a6736573321076b83185a18475a3a85387538053)) = box30251_6_gram38_run0 := by decide +kernel

private theorem box30251_6_gram38_run : box30251_6_gram36_right.bind (run row30251Orientation.signs 21 0x206360a2a083a673806360a27650a08380636052a051a6736573321076b83185a18475a3a85387538053) = box30251_6_gram38_run0 :=
  box30251_6_gram38_run0_eq

def box30251_6_gram38 : Tree 12 := .close 21 0x206360a2a083a673806360a27650a08380636052a051a6736573321076b83185a18475a3a85387538053
private theorem box30251_6_gram38_checked : box30251_6_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram38_run (by decide +kernel)

def box30251_6_gram36 : Tree 12 := .split 2 0x32102150 3 5 (-43352836386112) box30251_6_gram37 box30251_6_gram38
private theorem box30251_6_gram36_checked : box30251_6_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram36_run box30251_6_gram36_left_eq box30251_6_gram36_right_eq box30251_6_gram37_checked box30251_6_gram38_checked

def box30251_6_gram34 : Tree 12 := .split 1 0x75a3 0 5 (66565018421401) box30251_6_gram35 box30251_6_gram36
private theorem box30251_6_gram34_checked : box30251_6_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram34_run box30251_6_gram34_left_eq box30251_6_gram34_right_eq box30251_6_gram35_checked box30251_6_gram36_checked

def box30251_6_gram28 : Tree 12 := .split 0 0x0 3 10 (-159796477886777) box30251_6_gram29 box30251_6_gram34
private theorem box30251_6_gram28_checked : box30251_6_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram28_run box30251_6_gram28_left_eq box30251_6_gram28_right_eq box30251_6_gram29_checked box30251_6_gram34_checked

def box30251_6_gram14 : Tree 12 := .split 0 0x0 3 5 (-66641564686245) box30251_6_gram15 box30251_6_gram28
private theorem box30251_6_gram14_checked : box30251_6_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram14_run box30251_6_gram14_left_eq box30251_6_gram14_right_eq box30251_6_gram15_checked box30251_6_gram28_checked

private def box30251_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram13_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_6_gram39_run0 : Option (Grid 12) := box30251_6_gram39_run0Rows.map Grid.ofRows
private theorem box30251_6_gram39_run0_eq : (box30251_6_gram13_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_6_gram39_run0 := by decide +kernel

private theorem box30251_6_gram39_run : box30251_6_gram13_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_6_gram39_run0 :=
  box30251_6_gram39_run0_eq

private def box30251_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram39_run0 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box30251_6_gram39_left : Option (Grid 12) := box30251_6_gram39_leftRows.map Grid.ofRows
private theorem box30251_6_gram39_left_eq : splitChild? row30251Orientation.signs box30251_6_gram39_run0 0 0 3 5 (-66641564686245) false = box30251_6_gram39_left := by decide +kernel

private def box30251_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram39_run0 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box30251_6_gram39_right : Option (Grid 12) := box30251_6_gram39_rightRows.map Grid.ofRows
private theorem box30251_6_gram39_right_eq : splitChild? row30251Orientation.signs box30251_6_gram39_run0 0 0 3 5 (-66641564686245) true = box30251_6_gram39_right := by decide +kernel

private def box30251_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram39_left.bind (run row30251Orientation.signs 4 0x53a7753053a77530))).map Grid.toRows)
private def box30251_6_gram40_run0 : Option (Grid 12) := box30251_6_gram40_run0Rows.map Grid.ofRows
private theorem box30251_6_gram40_run0_eq : (box30251_6_gram39_left.bind (run row30251Orientation.signs 4 0x53a7753053a77530)) = box30251_6_gram40_run0 := by decide +kernel

private theorem box30251_6_gram40_run : box30251_6_gram39_left.bind (run row30251Orientation.signs 4 0x53a7753053a77530) = box30251_6_gram40_run0 :=
  box30251_6_gram40_run0_eq

def box30251_6_gram40 : Tree 12 := .close 4 0x53a7753053a77530
private theorem box30251_6_gram40_checked : box30251_6_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram40_run (by decide +kernel)

private def box30251_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram39_right.bind (run row30251Orientation.signs 2 0x80536053))).map Grid.toRows)
private def box30251_6_gram41_run0 : Option (Grid 12) := box30251_6_gram41_run0Rows.map Grid.ofRows
private theorem box30251_6_gram41_run0_eq : (box30251_6_gram39_right.bind (run row30251Orientation.signs 2 0x80536053)) = box30251_6_gram41_run0 := by decide +kernel

private theorem box30251_6_gram41_run : box30251_6_gram39_right.bind (run row30251Orientation.signs 2 0x80536053) = box30251_6_gram41_run0 :=
  box30251_6_gram41_run0_eq

private def box30251_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram41_run0 0 0 3 10 (-159796477886777) false).map Grid.toRows)
private def box30251_6_gram41_left : Option (Grid 12) := box30251_6_gram41_leftRows.map Grid.ofRows
private theorem box30251_6_gram41_left_eq : splitChild? row30251Orientation.signs box30251_6_gram41_run0 0 0 3 10 (-159796477886777) false = box30251_6_gram41_left := by decide +kernel

private def box30251_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram41_run0 0 0 3 10 (-159796477886777) true).map Grid.toRows)
private def box30251_6_gram41_right : Option (Grid 12) := box30251_6_gram41_rightRows.map Grid.ofRows
private theorem box30251_6_gram41_right_eq : splitChild? row30251Orientation.signs box30251_6_gram41_run0 0 0 3 10 (-159796477886777) true = box30251_6_gram41_right := by decide +kernel

private def box30251_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram41_left.bind (run row30251Orientation.signs 32 0x815080a660a2a620a086a67360a2a062a05176806087a186a673768061306153605265736053768060526573a8538753805350817680318053a77583807387a3a853))).map Grid.toRows)
private def box30251_6_gram42_run0 : Option (Grid 12) := box30251_6_gram42_run0Rows.map Grid.ofRows
private theorem box30251_6_gram42_run0_eq : (box30251_6_gram41_left.bind (run row30251Orientation.signs 32 0x815080a660a2a620a086a67360a2a062a05176806087a186a673768061306153605265736053768060526573a8538753805350817680318053a77583807387a3a853)) = box30251_6_gram42_run0 := by decide +kernel

private def box30251_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram42_run0.bind (run row30251Orientation.signs 1 0x8150))).map Grid.toRows)
private def box30251_6_gram42_run32 : Option (Grid 12) := box30251_6_gram42_run32Rows.map Grid.ofRows
private theorem box30251_6_gram42_run32_eq : (box30251_6_gram42_run0.bind (run row30251Orientation.signs 1 0x8150)) = box30251_6_gram42_run32 := by decide +kernel

private theorem box30251_6_gram42_run : box30251_6_gram41_left.bind (run row30251Orientation.signs 33 0x815080a660a2a620a086a67360a2a062a05176806087a186a673768061306153605265736053768060526573a8538753805350817680318053a77583807387a3a853) = box30251_6_gram42_run32 :=
  run_from_eq row30251Orientation.signs 32 1 0x815080a660a2a620a086a67360a2a062a05176806087a186a673768061306153605265736053768060526573a8538753805350817680318053a77583807387a3a853 box30251_6_gram42_run0_eq (box30251_6_gram42_run32_eq)

def box30251_6_gram42 : Tree 12 := .close 33 0x815080a660a2a620a086a67360a2a062a05176806087a186a673768061306153605265736053768060526573a8538753805350817680318053a77583807387a3a853
private theorem box30251_6_gram42_checked : box30251_6_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram42_run (by decide +kernel)

private def box30251_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram41_right.bind (run row30251Orientation.signs 23 0xa083a8738063a06260528760a6736573a063806360a27680a083a063806360536052a6736573768087a375a3a853))).map Grid.toRows)
private def box30251_6_gram43_run0 : Option (Grid 12) := box30251_6_gram43_run0Rows.map Grid.ofRows
private theorem box30251_6_gram43_run0_eq : (box30251_6_gram41_right.bind (run row30251Orientation.signs 23 0xa083a8738063a06260528760a6736573a063806360a27680a083a063806360536052a6736573768087a375a3a853)) = box30251_6_gram43_run0 := by decide +kernel

private theorem box30251_6_gram43_run : box30251_6_gram41_right.bind (run row30251Orientation.signs 23 0xa083a8738063a06260528760a6736573a063806360a27680a083a063806360536052a6736573768087a375a3a853) = box30251_6_gram43_run0 :=
  box30251_6_gram43_run0_eq

def box30251_6_gram43 : Tree 12 := .close 23 0xa083a8738063a06260528760a6736573a063806360a27680a083a063806360536052a6736573768087a375a3a853
private theorem box30251_6_gram43_checked : box30251_6_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram43_run (by decide +kernel)

def box30251_6_gram41 : Tree 12 := .split 2 0x80536053 3 10 (-159796477886777) box30251_6_gram42 box30251_6_gram43
private theorem box30251_6_gram41_checked : box30251_6_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram41_run box30251_6_gram41_left_eq box30251_6_gram41_right_eq box30251_6_gram42_checked box30251_6_gram43_checked

def box30251_6_gram39 : Tree 12 := .split 1 0x6052 3 5 (-66641564686245) box30251_6_gram40 box30251_6_gram41
private theorem box30251_6_gram39_checked : box30251_6_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram39_run box30251_6_gram39_left_eq box30251_6_gram39_right_eq box30251_6_gram40_checked box30251_6_gram41_checked

def box30251_6_gram13 : Tree 12 := .split 0 0x0 0 5 (113065928756824) box30251_6_gram14 box30251_6_gram39
private theorem box30251_6_gram13_checked : box30251_6_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram13_run box30251_6_gram13_left_eq box30251_6_gram13_right_eq box30251_6_gram14_checked box30251_6_gram39_checked

private def box30251_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram12_right.bind (run row30251Orientation.signs 2 0xa673a073))).map Grid.toRows)
private def box30251_6_gram44_run0 : Option (Grid 12) := box30251_6_gram44_run0Rows.map Grid.ofRows
private theorem box30251_6_gram44_run0_eq : (box30251_6_gram12_right.bind (run row30251Orientation.signs 2 0xa673a073)) = box30251_6_gram44_run0 := by decide +kernel

private theorem box30251_6_gram44_run : box30251_6_gram12_right.bind (run row30251Orientation.signs 2 0xa673a073) = box30251_6_gram44_run0 :=
  box30251_6_gram44_run0_eq

private def box30251_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram44_run0 0 0 0 5 (113065928756824) false).map Grid.toRows)
private def box30251_6_gram44_left : Option (Grid 12) := box30251_6_gram44_leftRows.map Grid.ofRows
private theorem box30251_6_gram44_left_eq : splitChild? row30251Orientation.signs box30251_6_gram44_run0 0 0 0 5 (113065928756824) false = box30251_6_gram44_left := by decide +kernel

private def box30251_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram44_run0 0 0 0 5 (113065928756824) true).map Grid.toRows)
private def box30251_6_gram44_right : Option (Grid 12) := box30251_6_gram44_rightRows.map Grid.ofRows
private theorem box30251_6_gram44_right_eq : splitChild? row30251Orientation.signs box30251_6_gram44_run0 0 0 0 5 (113065928756824) true = box30251_6_gram44_right := by decide +kernel

private def box30251_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram44_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_6_gram45_run0 : Option (Grid 12) := box30251_6_gram45_run0Rows.map Grid.ofRows
private theorem box30251_6_gram45_run0_eq : (box30251_6_gram44_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_6_gram45_run0 := by decide +kernel

private theorem box30251_6_gram45_run : box30251_6_gram44_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_6_gram45_run0 :=
  box30251_6_gram45_run0_eq

private def box30251_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram45_run0 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box30251_6_gram45_left : Option (Grid 12) := box30251_6_gram45_leftRows.map Grid.ofRows
private theorem box30251_6_gram45_left_eq : splitChild? row30251Orientation.signs box30251_6_gram45_run0 0 0 3 5 (-66641564686245) false = box30251_6_gram45_left := by decide +kernel

private def box30251_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram45_run0 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box30251_6_gram45_right : Option (Grid 12) := box30251_6_gram45_rightRows.map Grid.ofRows
private theorem box30251_6_gram45_right_eq : splitChild? row30251Orientation.signs box30251_6_gram45_run0 0 0 3 5 (-66641564686245) true = box30251_6_gram45_right := by decide +kernel

private def box30251_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram45_left.bind (run row30251Orientation.signs 2 0x82656153))).map Grid.toRows)
private def box30251_6_gram46_run0 : Option (Grid 12) := box30251_6_gram46_run0Rows.map Grid.ofRows
private theorem box30251_6_gram46_run0_eq : (box30251_6_gram45_left.bind (run row30251Orientation.signs 2 0x82656153)) = box30251_6_gram46_run0 := by decide +kernel

private theorem box30251_6_gram46_run : box30251_6_gram45_left.bind (run row30251Orientation.signs 2 0x82656153) = box30251_6_gram46_run0 :=
  box30251_6_gram46_run0_eq

private def box30251_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram46_run0 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box30251_6_gram46_left : Option (Grid 12) := box30251_6_gram46_leftRows.map Grid.ofRows
private theorem box30251_6_gram46_left_eq : splitChild? row30251Orientation.signs box30251_6_gram46_run0 0 0 3 10 (-66641564686245) false = box30251_6_gram46_left := by decide +kernel

private def box30251_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram46_run0 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box30251_6_gram46_right : Option (Grid 12) := box30251_6_gram46_rightRows.map Grid.ofRows
private theorem box30251_6_gram46_right_eq : splitChild? row30251Orientation.signs box30251_6_gram46_run0 0 0 3 10 (-66641564686245) true = box30251_6_gram46_right := by decide +kernel

private def box30251_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram46_left.bind (run row30251Orientation.signs 8 0xa6528265658282a587a375a3a673a853))).map Grid.toRows)
private def box30251_6_gram47_run0 : Option (Grid 12) := box30251_6_gram47_run0Rows.map Grid.ofRows
private theorem box30251_6_gram47_run0_eq : (box30251_6_gram46_left.bind (run row30251Orientation.signs 8 0xa6528265658282a587a375a3a673a853)) = box30251_6_gram47_run0 := by decide +kernel

private theorem box30251_6_gram47_run : box30251_6_gram46_left.bind (run row30251Orientation.signs 8 0xa6528265658282a587a375a3a673a853) = box30251_6_gram47_run0 :=
  box30251_6_gram47_run0_eq

private def box30251_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram47_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box30251_6_gram47_left : Option (Grid 12) := box30251_6_gram47_leftRows.map Grid.ofRows
private theorem box30251_6_gram47_left_eq : splitChild? row30251Orientation.signs box30251_6_gram47_run0 0 0 0 5 (66565018421401) false = box30251_6_gram47_left := by decide +kernel

private def box30251_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram47_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box30251_6_gram47_right : Option (Grid 12) := box30251_6_gram47_rightRows.map Grid.ofRows
private theorem box30251_6_gram47_right_eq : splitChild? row30251Orientation.signs box30251_6_gram47_run0 0 0 0 5 (66565018421401) true = box30251_6_gram47_right := by decide +kernel

private def box30251_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram47_left.bind (run row30251Orientation.signs 13 0xa083a8738073875387a075a0873080a3a053a052802150212150))).map Grid.toRows)
private def box30251_6_gram48_run0 : Option (Grid 12) := box30251_6_gram48_run0Rows.map Grid.ofRows
private theorem box30251_6_gram48_run0_eq : (box30251_6_gram47_left.bind (run row30251Orientation.signs 13 0xa083a8738073875387a075a0873080a3a053a052802150212150)) = box30251_6_gram48_run0 := by decide +kernel

private theorem box30251_6_gram48_run : box30251_6_gram47_left.bind (run row30251Orientation.signs 13 0xa083a8738073875387a075a0873080a3a053a052802150212150) = box30251_6_gram48_run0 :=
  box30251_6_gram48_run0_eq

def box30251_6_gram48 : Tree 12 := .close 13 0xa083a8738073875387a075a0873080a3a053a052802150212150
private theorem box30251_6_gram48_checked : box30251_6_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram48_run (by decide +kernel)

private def box30251_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram47_right.bind (run row30251Orientation.signs 20 0x70a57583a083a87387a0a850873080a3a062a673768080a3a051a18680a5a05161206053a1822150))).map Grid.toRows)
private def box30251_6_gram49_run0 : Option (Grid 12) := box30251_6_gram49_run0Rows.map Grid.ofRows
private theorem box30251_6_gram49_run0_eq : (box30251_6_gram47_right.bind (run row30251Orientation.signs 20 0x70a57583a083a87387a0a850873080a3a062a673768080a3a051a18680a5a05161206053a1822150)) = box30251_6_gram49_run0 := by decide +kernel

private theorem box30251_6_gram49_run : box30251_6_gram47_right.bind (run row30251Orientation.signs 20 0x70a57583a083a87387a0a850873080a3a062a673768080a3a051a18680a5a05161206053a1822150) = box30251_6_gram49_run0 :=
  box30251_6_gram49_run0_eq

def box30251_6_gram49 : Tree 12 := .close 20 0x70a57583a083a87387a0a850873080a3a062a673768080a3a051a18680a5a05161206053a1822150
private theorem box30251_6_gram49_checked : box30251_6_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram49_run (by decide +kernel)

def box30251_6_gram47 : Tree 12 := .split 8 0xa6528265658282a587a375a3a673a853 0 5 (66565018421401) box30251_6_gram48 box30251_6_gram49
private theorem box30251_6_gram47_checked : box30251_6_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram47_run box30251_6_gram47_left_eq box30251_6_gram47_right_eq box30251_6_gram48_checked box30251_6_gram49_checked

private def box30251_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram46_right.bind (run row30251Orientation.signs 32 0x502121a0a250215050a770a550a250a1a051a120a285826565a3a06350a2a681a620a2858265a063a6526531613031a53180a186a852a65280313180613031a5a285826580a265826032a12082a532a5a28575a3a673a073a853))).map Grid.toRows)
private def box30251_6_gram50_run0 : Option (Grid 12) := box30251_6_gram50_run0Rows.map Grid.ofRows
private theorem box30251_6_gram50_run0_eq : (box30251_6_gram46_right.bind (run row30251Orientation.signs 32 0x502121a0a250215050a770a550a250a1a051a120a285826565a3a06350a2a681a620a2858265a063a6526531613031a53180a186a852a65280313180613031a5a285826580a265826032a12082a532a5a28575a3a673a073a853)) = box30251_6_gram50_run0 := by decide +kernel

private def box30251_6_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram50_run0.bind (run row30251Orientation.signs 13 0x502121a0a250215050a770a550a250a1a051a120a285826565a3))).map Grid.toRows)
private def box30251_6_gram50_run32 : Option (Grid 12) := box30251_6_gram50_run32Rows.map Grid.ofRows
private theorem box30251_6_gram50_run32_eq : (box30251_6_gram50_run0.bind (run row30251Orientation.signs 13 0x502121a0a250215050a770a550a250a1a051a120a285826565a3)) = box30251_6_gram50_run32 := by decide +kernel

private theorem box30251_6_gram50_run : box30251_6_gram46_right.bind (run row30251Orientation.signs 45 0x502121a0a250215050a770a550a250a1a051a120a285826565a3a06350a2a681a620a2858265a063a6526531613031a53180a186a852a65280313180613031a5a285826580a265826032a12082a532a5a28575a3a673a073a853) = box30251_6_gram50_run32 :=
  run_from_eq row30251Orientation.signs 32 13 0x502121a0a250215050a770a550a250a1a051a120a285826565a3a06350a2a681a620a2858265a063a6526531613031a53180a186a852a65280313180613031a5a285826580a265826032a12082a532a5a28575a3a673a073a853 box30251_6_gram50_run0_eq (box30251_6_gram50_run32_eq)

def box30251_6_gram50 : Tree 12 := .close 45 0x502121a0a250215050a770a550a250a1a051a120a285826565a3a06350a2a681a620a2858265a063a6526531613031a53180a186a852a65280313180613031a5a285826580a265826032a12082a532a5a28575a3a673a073a853
private theorem box30251_6_gram50_checked : box30251_6_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram50_run (by decide +kernel)

def box30251_6_gram46 : Tree 12 := .split 2 0x82656153 3 10 (-66641564686245) box30251_6_gram47 box30251_6_gram50
private theorem box30251_6_gram46_checked : box30251_6_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram46_run box30251_6_gram46_left_eq box30251_6_gram46_right_eq box30251_6_gram47_checked box30251_6_gram50_checked

private theorem box30251_6_gram51_run : box30251_6_gram45_right.bind (run row30251Orientation.signs 0 0x0) = box30251_6_gram45_right :=
  run_from_zero row30251Orientation.signs 0 box30251_6_gram45_right

private def box30251_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram45_right 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box30251_6_gram51_left : Option (Grid 12) := box30251_6_gram51_leftRows.map Grid.ofRows
private theorem box30251_6_gram51_left_eq : splitChild? row30251Orientation.signs box30251_6_gram45_right 0 0 3 10 (-66641564686245) false = box30251_6_gram51_left := by decide +kernel

private def box30251_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram45_right 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box30251_6_gram51_right : Option (Grid 12) := box30251_6_gram51_rightRows.map Grid.ofRows
private theorem box30251_6_gram51_right_eq : splitChild? row30251Orientation.signs box30251_6_gram45_right 0 0 3 10 (-66641564686245) true = box30251_6_gram51_right := by decide +kernel

private theorem box30251_6_gram52_run : box30251_6_gram51_left.bind (run row30251Orientation.signs 0 0x0) = box30251_6_gram51_left :=
  run_from_zero row30251Orientation.signs 0 box30251_6_gram51_left

private def box30251_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram51_left 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box30251_6_gram52_left : Option (Grid 12) := box30251_6_gram52_leftRows.map Grid.ofRows
private theorem box30251_6_gram52_left_eq : splitChild? row30251Orientation.signs box30251_6_gram51_left 0 0 0 5 (66565018421401) false = box30251_6_gram52_left := by decide +kernel

private def box30251_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram51_left 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box30251_6_gram52_right : Option (Grid 12) := box30251_6_gram52_rightRows.map Grid.ofRows
private theorem box30251_6_gram52_right_eq : splitChild? row30251Orientation.signs box30251_6_gram51_left 0 0 0 5 (66565018421401) true = box30251_6_gram52_right := by decide +kernel

private def box30251_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram52_left.bind (run row30251Orientation.signs 11 0x653065206032502132a021503210a053a05250212150))).map Grid.toRows)
private def box30251_6_gram53_run0 : Option (Grid 12) := box30251_6_gram53_run0Rows.map Grid.ofRows
private theorem box30251_6_gram53_run0_eq : (box30251_6_gram52_left.bind (run row30251Orientation.signs 11 0x653065206032502132a021503210a053a05250212150)) = box30251_6_gram53_run0 := by decide +kernel

private theorem box30251_6_gram53_run : box30251_6_gram52_left.bind (run row30251Orientation.signs 11 0x653065206032502132a021503210a053a05250212150) = box30251_6_gram53_run0 :=
  box30251_6_gram53_run0_eq

def box30251_6_gram53 : Tree 12 := .close 11 0x653065206032502132a021503210a053a05250212150
private theorem box30251_6_gram53_checked : box30251_6_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram53_run (by decide +kernel)

private theorem box30251_6_gram54_run : box30251_6_gram52_right.bind (run row30251Orientation.signs 0 0x0) = box30251_6_gram52_right :=
  run_from_zero row30251Orientation.signs 0 box30251_6_gram52_right

private def box30251_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram52_right 0 0 3 5 (-43352836386112) false).map Grid.toRows)
private def box30251_6_gram54_left : Option (Grid 12) := box30251_6_gram54_leftRows.map Grid.ofRows
private theorem box30251_6_gram54_left_eq : splitChild? row30251Orientation.signs box30251_6_gram52_right 0 0 3 5 (-43352836386112) false = box30251_6_gram54_left := by decide +kernel

private def box30251_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram52_right 0 0 3 5 (-43352836386112) true).map Grid.toRows)
private def box30251_6_gram54_right : Option (Grid 12) := box30251_6_gram54_rightRows.map Grid.ofRows
private theorem box30251_6_gram54_right_eq : splitChild? row30251Orientation.signs box30251_6_gram52_right 0 0 3 5 (-43352836386112) true = box30251_6_gram54_right := by decide +kernel

private def box30251_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram54_left.bind (run row30251Orientation.signs 20 0x80a780a3a0626032a051a120321031a5a083a67380738753a051a12076b875a3a083a85387538053))).map Grid.toRows)
private def box30251_6_gram55_run0 : Option (Grid 12) := box30251_6_gram55_run0Rows.map Grid.ofRows
private theorem box30251_6_gram55_run0_eq : (box30251_6_gram54_left.bind (run row30251Orientation.signs 20 0x80a780a3a0626032a051a120321031a5a083a67380738753a051a12076b875a3a083a85387538053)) = box30251_6_gram55_run0 := by decide +kernel

private theorem box30251_6_gram55_run : box30251_6_gram54_left.bind (run row30251Orientation.signs 20 0x80a780a3a0626032a051a120321031a5a083a67380738753a051a12076b875a3a083a85387538053) = box30251_6_gram55_run0 :=
  box30251_6_gram55_run0_eq

def box30251_6_gram55 : Tree 12 := .close 20 0x80a780a3a0626032a051a120321031a5a083a67380738753a051a12076b875a3a083a85387538053
private theorem box30251_6_gram55_checked : box30251_6_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram55_run (by decide +kernel)

private def box30251_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram54_right.bind (run row30251Orientation.signs 16 0xa620a062a65260526032321031a5a6736573a12076b875a3a083a85387538053))).map Grid.toRows)
private def box30251_6_gram56_run0 : Option (Grid 12) := box30251_6_gram56_run0Rows.map Grid.ofRows
private theorem box30251_6_gram56_run0_eq : (box30251_6_gram54_right.bind (run row30251Orientation.signs 16 0xa620a062a65260526032321031a5a6736573a12076b875a3a083a85387538053)) = box30251_6_gram56_run0 := by decide +kernel

private theorem box30251_6_gram56_run : box30251_6_gram54_right.bind (run row30251Orientation.signs 16 0xa620a062a65260526032321031a5a6736573a12076b875a3a083a85387538053) = box30251_6_gram56_run0 :=
  box30251_6_gram56_run0_eq

def box30251_6_gram56 : Tree 12 := .close 16 0xa620a062a65260526032321031a5a6736573a12076b875a3a083a85387538053
private theorem box30251_6_gram56_checked : box30251_6_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram56_run (by decide +kernel)

def box30251_6_gram54 : Tree 12 := .split 0 0x0 3 5 (-43352836386112) box30251_6_gram55 box30251_6_gram56
private theorem box30251_6_gram54_checked : box30251_6_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram52_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram54_run box30251_6_gram54_left_eq box30251_6_gram54_right_eq box30251_6_gram55_checked box30251_6_gram56_checked

def box30251_6_gram52 : Tree 12 := .split 0 0x0 0 5 (66565018421401) box30251_6_gram53 box30251_6_gram54
private theorem box30251_6_gram52_checked : box30251_6_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram51_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram52_run box30251_6_gram52_left_eq box30251_6_gram52_right_eq box30251_6_gram53_checked box30251_6_gram54_checked

private def box30251_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram51_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073))).map Grid.toRows)
private def box30251_6_gram57_run0 : Option (Grid 12) := box30251_6_gram57_run0Rows.map Grid.ofRows
private theorem box30251_6_gram57_run0_eq : (box30251_6_gram51_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073)) = box30251_6_gram57_run0 := by decide +kernel

private theorem box30251_6_gram57_run : box30251_6_gram51_right.bind (run row30251Orientation.signs 6 0x63206032321031a5a120a073) = box30251_6_gram57_run0 :=
  box30251_6_gram57_run0_eq

def box30251_6_gram57 : Tree 12 := .close 6 0x63206032321031a5a120a073
private theorem box30251_6_gram57_checked : box30251_6_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram57_run (by decide +kernel)

def box30251_6_gram51 : Tree 12 := .split 0 0x0 3 10 (-66641564686245) box30251_6_gram52 box30251_6_gram57
private theorem box30251_6_gram51_checked : box30251_6_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram51_run box30251_6_gram51_left_eq box30251_6_gram51_right_eq box30251_6_gram52_checked box30251_6_gram57_checked

def box30251_6_gram45 : Tree 12 := .split 2 0xa0522150 3 5 (-66641564686245) box30251_6_gram46 box30251_6_gram51
private theorem box30251_6_gram45_checked : box30251_6_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram45_run box30251_6_gram45_left_eq box30251_6_gram45_right_eq box30251_6_gram46_checked box30251_6_gram51_checked

private def box30251_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram44_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_6_gram58_run0 : Option (Grid 12) := box30251_6_gram58_run0Rows.map Grid.ofRows
private theorem box30251_6_gram58_run0_eq : (box30251_6_gram44_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_6_gram58_run0 := by decide +kernel

private theorem box30251_6_gram58_run : box30251_6_gram44_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_6_gram58_run0 :=
  box30251_6_gram58_run0_eq

private def box30251_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram58_run0 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box30251_6_gram58_left : Option (Grid 12) := box30251_6_gram58_leftRows.map Grid.ofRows
private theorem box30251_6_gram58_left_eq : splitChild? row30251Orientation.signs box30251_6_gram58_run0 0 0 3 5 (-66641564686245) false = box30251_6_gram58_left := by decide +kernel

private def box30251_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram58_run0 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box30251_6_gram58_right : Option (Grid 12) := box30251_6_gram58_rightRows.map Grid.ofRows
private theorem box30251_6_gram58_right_eq : splitChild? row30251Orientation.signs box30251_6_gram58_run0 0 0 3 5 (-66641564686245) true = box30251_6_gram58_right := by decide +kernel

private def box30251_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram58_left.bind (run row30251Orientation.signs 17 0xa0517680a18680a5a852612021858265a652a05121506520a1825062a85361536053))).map Grid.toRows)
private def box30251_6_gram59_run0 : Option (Grid 12) := box30251_6_gram59_run0Rows.map Grid.ofRows
private theorem box30251_6_gram59_run0_eq : (box30251_6_gram58_left.bind (run row30251Orientation.signs 17 0xa0517680a18680a5a852612021858265a652a05121506520a1825062a85361536053)) = box30251_6_gram59_run0 := by decide +kernel

private theorem box30251_6_gram59_run : box30251_6_gram58_left.bind (run row30251Orientation.signs 17 0xa0517680a18680a5a852612021858265a652a05121506520a1825062a85361536053) = box30251_6_gram59_run0 :=
  box30251_6_gram59_run0_eq

private def box30251_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram59_run0 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box30251_6_gram59_left : Option (Grid 12) := box30251_6_gram59_leftRows.map Grid.ofRows
private theorem box30251_6_gram59_left_eq : splitChild? row30251Orientation.signs box30251_6_gram59_run0 0 0 3 10 (-66641564686245) false = box30251_6_gram59_left := by decide +kernel

private def box30251_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram59_run0 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box30251_6_gram59_right : Option (Grid 12) := box30251_6_gram59_rightRows.map Grid.ofRows
private theorem box30251_6_gram59_right_eq : splitChild? row30251Orientation.signs box30251_6_gram59_run0 0 0 3 10 (-66641564686245) true = box30251_6_gram59_right := by decide +kernel

private def box30251_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram59_left.bind (run row30251Orientation.signs 5 0xa062a051a186a673a853))).map Grid.toRows)
private def box30251_6_gram60_run0 : Option (Grid 12) := box30251_6_gram60_run0Rows.map Grid.ofRows
private theorem box30251_6_gram60_run0_eq : (box30251_6_gram59_left.bind (run row30251Orientation.signs 5 0xa062a051a186a673a853)) = box30251_6_gram60_run0 := by decide +kernel

private theorem box30251_6_gram60_run : box30251_6_gram59_left.bind (run row30251Orientation.signs 5 0xa062a051a186a673a853) = box30251_6_gram60_run0 :=
  box30251_6_gram60_run0_eq

def box30251_6_gram60 : Tree 12 := .close 5 0xa062a051a186a673a853
private theorem box30251_6_gram60_checked : box30251_6_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram59_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram60_run (by decide +kernel)

private def box30251_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram59_right.bind (run row30251Orientation.signs 12 0x6052603250a132a0a12021a882a5a285a063a853a653a053))).map Grid.toRows)
private def box30251_6_gram61_run0 : Option (Grid 12) := box30251_6_gram61_run0Rows.map Grid.ofRows
private theorem box30251_6_gram61_run0_eq : (box30251_6_gram59_right.bind (run row30251Orientation.signs 12 0x6052603250a132a0a12021a882a5a285a063a853a653a053)) = box30251_6_gram61_run0 := by decide +kernel

private theorem box30251_6_gram61_run : box30251_6_gram59_right.bind (run row30251Orientation.signs 12 0x6052603250a132a0a12021a882a5a285a063a853a653a053) = box30251_6_gram61_run0 :=
  box30251_6_gram61_run0_eq

def box30251_6_gram61 : Tree 12 := .close 12 0x6052603250a132a0a12021a882a5a285a063a853a653a053
private theorem box30251_6_gram61_checked : box30251_6_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram61_run (by decide +kernel)

def box30251_6_gram59 : Tree 12 := .split 17 0xa0517680a18680a5a852612021858265a652a05121506520a1825062a85361536053 3 10 (-66641564686245) box30251_6_gram60 box30251_6_gram61
private theorem box30251_6_gram59_checked : box30251_6_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram59_run box30251_6_gram59_left_eq box30251_6_gram59_right_eq box30251_6_gram60_checked box30251_6_gram61_checked

private def box30251_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram58_right.bind (run row30251Orientation.signs 3 0x768080536053))).map Grid.toRows)
private def box30251_6_gram62_run0 : Option (Grid 12) := box30251_6_gram62_run0Rows.map Grid.ofRows
private theorem box30251_6_gram62_run0_eq : (box30251_6_gram58_right.bind (run row30251Orientation.signs 3 0x768080536053)) = box30251_6_gram62_run0 := by decide +kernel

private theorem box30251_6_gram62_run : box30251_6_gram58_right.bind (run row30251Orientation.signs 3 0x768080536053) = box30251_6_gram62_run0 :=
  box30251_6_gram62_run0_eq

private def box30251_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram62_run0 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box30251_6_gram62_left : Option (Grid 12) := box30251_6_gram62_leftRows.map Grid.ofRows
private theorem box30251_6_gram62_left_eq : splitChild? row30251Orientation.signs box30251_6_gram62_run0 0 0 3 10 (-66641564686245) false = box30251_6_gram62_left := by decide +kernel

private def box30251_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram62_run0 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box30251_6_gram62_right : Option (Grid 12) := box30251_6_gram62_rightRows.map Grid.ofRows
private theorem box30251_6_gram62_right_eq : splitChild? row30251Orientation.signs box30251_6_gram62_run0 0 0 3 10 (-66641564686245) true = box30251_6_gram62_right := by decide +kernel

private def box30251_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram62_left.bind (run row30251Orientation.signs 1 0xa673))).map Grid.toRows)
private def box30251_6_gram63_run0 : Option (Grid 12) := box30251_6_gram63_run0Rows.map Grid.ofRows
private theorem box30251_6_gram63_run0_eq : (box30251_6_gram62_left.bind (run row30251Orientation.signs 1 0xa673)) = box30251_6_gram63_run0 := by decide +kernel

private theorem box30251_6_gram63_run : box30251_6_gram62_left.bind (run row30251Orientation.signs 1 0xa673) = box30251_6_gram63_run0 :=
  box30251_6_gram63_run0_eq

private def box30251_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram63_run0 0 0 0 5 (159566839092247) false).map Grid.toRows)
private def box30251_6_gram63_left : Option (Grid 12) := box30251_6_gram63_leftRows.map Grid.ofRows
private theorem box30251_6_gram63_left_eq : splitChild? row30251Orientation.signs box30251_6_gram63_run0 0 0 0 5 (159566839092247) false = box30251_6_gram63_left := by decide +kernel

private def box30251_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram63_run0 0 0 0 5 (159566839092247) true).map Grid.toRows)
private def box30251_6_gram63_right : Option (Grid 12) := box30251_6_gram63_rightRows.map Grid.ofRows
private theorem box30251_6_gram63_right_eq : splitChild? row30251Orientation.signs box30251_6_gram63_run0 0 0 0 5 (159566839092247) true = box30251_6_gram63_right := by decide +kernel

private def box30251_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram63_left.bind (run row30251Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30251_6_gram64_run0 : Option (Grid 12) := box30251_6_gram64_run0Rows.map Grid.ofRows
private theorem box30251_6_gram64_run0_eq : (box30251_6_gram63_left.bind (run row30251Orientation.signs 2 0x61202150)) = box30251_6_gram64_run0 := by decide +kernel

private theorem box30251_6_gram64_run : box30251_6_gram63_left.bind (run row30251Orientation.signs 2 0x61202150) = box30251_6_gram64_run0 :=
  box30251_6_gram64_run0_eq

private def box30251_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram64_run0 0 0 3 5 (-43352836386112) false).map Grid.toRows)
private def box30251_6_gram64_left : Option (Grid 12) := box30251_6_gram64_leftRows.map Grid.ofRows
private theorem box30251_6_gram64_left_eq : splitChild? row30251Orientation.signs box30251_6_gram64_run0 0 0 3 5 (-43352836386112) false = box30251_6_gram64_left := by decide +kernel

private def box30251_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram64_run0 0 0 3 5 (-43352836386112) true).map Grid.toRows)
private def box30251_6_gram64_right : Option (Grid 12) := box30251_6_gram64_rightRows.map Grid.ofRows
private theorem box30251_6_gram64_right_eq : splitChild? row30251Orientation.signs box30251_6_gram64_run0 0 0 3 5 (-43352836386112) true = box30251_6_gram64_right := by decide +kernel

private def box30251_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram64_left.bind (run row30251Orientation.signs 14 0x813080a731a58753a182a062a652a0516520a18675a3a85361536053))).map Grid.toRows)
private def box30251_6_gram65_run0 : Option (Grid 12) := box30251_6_gram65_run0Rows.map Grid.ofRows
private theorem box30251_6_gram65_run0_eq : (box30251_6_gram64_left.bind (run row30251Orientation.signs 14 0x813080a731a58753a182a062a652a0516520a18675a3a85361536053)) = box30251_6_gram65_run0 := by decide +kernel

private theorem box30251_6_gram65_run : box30251_6_gram64_left.bind (run row30251Orientation.signs 14 0x813080a731a58753a182a062a652a0516520a18675a3a85361536053) = box30251_6_gram65_run0 :=
  box30251_6_gram65_run0_eq

def box30251_6_gram65 : Tree 12 := .close 14 0x813080a731a58753a182a062a652a0516520a18675a3a85361536053
private theorem box30251_6_gram65_checked : box30251_6_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram65_run (by decide +kernel)

private def box30251_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram64_right.bind (run row30251Orientation.signs 9 0x3085806360526573768075a3608387538053))).map Grid.toRows)
private def box30251_6_gram66_run0 : Option (Grid 12) := box30251_6_gram66_run0Rows.map Grid.ofRows
private theorem box30251_6_gram66_run0_eq : (box30251_6_gram64_right.bind (run row30251Orientation.signs 9 0x3085806360526573768075a3608387538053)) = box30251_6_gram66_run0 := by decide +kernel

private theorem box30251_6_gram66_run : box30251_6_gram64_right.bind (run row30251Orientation.signs 9 0x3085806360526573768075a3608387538053) = box30251_6_gram66_run0 :=
  box30251_6_gram66_run0_eq

def box30251_6_gram66 : Tree 12 := .close 9 0x3085806360526573768075a3608387538053
private theorem box30251_6_gram66_checked : box30251_6_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram66_run (by decide +kernel)

def box30251_6_gram64 : Tree 12 := .split 2 0x61202150 3 5 (-43352836386112) box30251_6_gram65 box30251_6_gram66
private theorem box30251_6_gram64_checked : box30251_6_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram63_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram64_run box30251_6_gram64_left_eq box30251_6_gram64_right_eq box30251_6_gram65_checked box30251_6_gram66_checked

private def box30251_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_6_gram67_run0 : Option (Grid 12) := box30251_6_gram67_run0Rows.map Grid.ofRows
private theorem box30251_6_gram67_run0_eq : (box30251_6_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_6_gram67_run0 := by decide +kernel

private theorem box30251_6_gram67_run : box30251_6_gram63_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_6_gram67_run0 :=
  box30251_6_gram67_run0_eq

def box30251_6_gram67 : Tree 12 := .close 3 0x108580636052
private theorem box30251_6_gram67_checked : box30251_6_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram63_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram67_run (by decide +kernel)

def box30251_6_gram63 : Tree 12 := .split 1 0xa673 0 5 (159566839092247) box30251_6_gram64 box30251_6_gram67
private theorem box30251_6_gram63_checked : box30251_6_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram62_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram63_run box30251_6_gram63_left_eq box30251_6_gram63_right_eq box30251_6_gram64_checked box30251_6_gram67_checked

private def box30251_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram62_right.bind (run row30251Orientation.signs 3 0xa673a073a853))).map Grid.toRows)
private def box30251_6_gram68_run0 : Option (Grid 12) := box30251_6_gram68_run0Rows.map Grid.ofRows
private theorem box30251_6_gram68_run0_eq : (box30251_6_gram62_right.bind (run row30251Orientation.signs 3 0xa673a073a853)) = box30251_6_gram68_run0 := by decide +kernel

private theorem box30251_6_gram68_run : box30251_6_gram62_right.bind (run row30251Orientation.signs 3 0xa673a073a853) = box30251_6_gram68_run0 :=
  box30251_6_gram68_run0_eq

private def box30251_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram68_run0 0 0 0 5 (159566839092247) false).map Grid.toRows)
private def box30251_6_gram68_left : Option (Grid 12) := box30251_6_gram68_leftRows.map Grid.ofRows
private theorem box30251_6_gram68_left_eq : splitChild? row30251Orientation.signs box30251_6_gram68_run0 0 0 0 5 (159566839092247) false = box30251_6_gram68_left := by decide +kernel

private def box30251_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram68_run0 0 0 0 5 (159566839092247) true).map Grid.toRows)
private def box30251_6_gram68_right : Option (Grid 12) := box30251_6_gram68_rightRows.map Grid.ofRows
private theorem box30251_6_gram68_right_eq : splitChild? row30251Orientation.signs box30251_6_gram68_run0 0 0 0 5 (159566839092247) true = box30251_6_gram68_right := by decide +kernel

private def box30251_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram68_left.bind (run row30251Orientation.signs 12 0xa063a652a0516520a132603232a0a051321031a5a1822150))).map Grid.toRows)
private def box30251_6_gram69_run0 : Option (Grid 12) := box30251_6_gram69_run0Rows.map Grid.ofRows
private theorem box30251_6_gram69_run0_eq : (box30251_6_gram68_left.bind (run row30251Orientation.signs 12 0xa063a652a0516520a132603232a0a051321031a5a1822150)) = box30251_6_gram69_run0 := by decide +kernel

private theorem box30251_6_gram69_run : box30251_6_gram68_left.bind (run row30251Orientation.signs 12 0xa063a652a0516520a132603232a0a051321031a5a1822150) = box30251_6_gram69_run0 :=
  box30251_6_gram69_run0_eq

def box30251_6_gram69 : Tree 12 := .close 12 0xa063a652a0516520a132603232a0a051321031a5a1822150
private theorem box30251_6_gram69_checked : box30251_6_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram68_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram69_run (by decide +kernel)

private def box30251_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram68_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_6_gram70_run0 : Option (Grid 12) := box30251_6_gram70_run0Rows.map Grid.ofRows
private theorem box30251_6_gram70_run0_eq : (box30251_6_gram68_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_6_gram70_run0 := by decide +kernel

private theorem box30251_6_gram70_run : box30251_6_gram68_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_6_gram70_run0 :=
  box30251_6_gram70_run0_eq

def box30251_6_gram70 : Tree 12 := .close 3 0x108580636052
private theorem box30251_6_gram70_checked : box30251_6_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram70_run (by decide +kernel)

def box30251_6_gram68 : Tree 12 := .split 3 0xa673a073a853 0 5 (159566839092247) box30251_6_gram69 box30251_6_gram70
private theorem box30251_6_gram68_checked : box30251_6_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram62_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram68_run box30251_6_gram68_left_eq box30251_6_gram68_right_eq box30251_6_gram69_checked box30251_6_gram70_checked

def box30251_6_gram62 : Tree 12 := .split 3 0x768080536053 3 10 (-66641564686245) box30251_6_gram63 box30251_6_gram68
private theorem box30251_6_gram62_checked : box30251_6_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram58_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram62_run box30251_6_gram62_left_eq box30251_6_gram62_right_eq box30251_6_gram63_checked box30251_6_gram68_checked

def box30251_6_gram58 : Tree 12 := .split 1 0x6052 3 5 (-66641564686245) box30251_6_gram59 box30251_6_gram62
private theorem box30251_6_gram58_checked : box30251_6_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram58_run box30251_6_gram58_left_eq box30251_6_gram58_right_eq box30251_6_gram59_checked box30251_6_gram62_checked

def box30251_6_gram44 : Tree 12 := .split 2 0xa673a073 0 5 (113065928756824) box30251_6_gram45 box30251_6_gram58
private theorem box30251_6_gram44_checked : box30251_6_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram44_run box30251_6_gram44_left_eq box30251_6_gram44_right_eq box30251_6_gram45_checked box30251_6_gram58_checked

def box30251_6_gram12 : Tree 12 := .split 0 0x0 3 10 (-113219021286511) box30251_6_gram13 box30251_6_gram44
theorem box30251_6_gram12_checked : box30251_6_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram12_run box30251_6_gram12_left_eq box30251_6_gram12_right_eq box30251_6_gram13_checked box30251_6_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
