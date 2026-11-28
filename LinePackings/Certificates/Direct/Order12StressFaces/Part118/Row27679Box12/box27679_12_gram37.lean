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
private theorem box27679_12_gram37_run : box27679_12_gram15_right.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram15_right :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram15_right

private def box27679_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram15_right 0 0 3 4 (94623143959797) false).map Grid.toRows)
private def box27679_12_gram37_left : Option (Grid 12) := box27679_12_gram37_leftRows.map Grid.ofRows
private theorem box27679_12_gram37_left_eq : splitChild? row27679Orientation.signs box27679_12_gram15_right 0 0 3 4 (94623143959797) false = box27679_12_gram37_left := by decide +kernel

private def box27679_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram15_right 0 0 3 4 (94623143959797) true).map Grid.toRows)
private def box27679_12_gram37_right : Option (Grid 12) := box27679_12_gram37_rightRows.map Grid.ofRows
private theorem box27679_12_gram37_right_eq : splitChild? row27679Orientation.signs box27679_12_gram15_right 0 0 3 4 (94623143959797) true = box27679_12_gram37_right := by decide +kernel

private def box27679_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram37_left.bind (run row27679Orientation.signs 2 0x10959143))).map Grid.toRows)
private def box27679_12_gram38_run0 : Option (Grid 12) := box27679_12_gram38_run0Rows.map Grid.ofRows
private theorem box27679_12_gram38_run0_eq : (box27679_12_gram37_left.bind (run row27679Orientation.signs 2 0x10959143)) = box27679_12_gram38_run0 := by decide +kernel

private theorem box27679_12_gram38_run : box27679_12_gram37_left.bind (run row27679Orientation.signs 2 0x10959143) = box27679_12_gram38_run0 :=
  box27679_12_gram38_run0_eq

def box27679_12_gram38 : Tree 12 := .close 2 0x10959143
private theorem box27679_12_gram38_checked : box27679_12_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram38_run (by decide +kernel)

private def box27679_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram37_right.bind (run row27679Orientation.signs 5 0xb184b193b36491435043))).map Grid.toRows)
private def box27679_12_gram39_run0 : Option (Grid 12) := box27679_12_gram39_run0Rows.map Grid.ofRows
private theorem box27679_12_gram39_run0_eq : (box27679_12_gram37_right.bind (run row27679Orientation.signs 5 0xb184b193b36491435043)) = box27679_12_gram39_run0 := by decide +kernel

private theorem box27679_12_gram39_run : box27679_12_gram37_right.bind (run row27679Orientation.signs 5 0xb184b193b36491435043) = box27679_12_gram39_run0 :=
  box27679_12_gram39_run0_eq

private def box27679_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram39_run0 0 0 1 7 (-44341538886162) false).map Grid.toRows)
private def box27679_12_gram39_left : Option (Grid 12) := box27679_12_gram39_leftRows.map Grid.ofRows
private theorem box27679_12_gram39_left_eq : splitChild? row27679Orientation.signs box27679_12_gram39_run0 0 0 1 7 (-44341538886162) false = box27679_12_gram39_left := by decide +kernel

private def box27679_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram39_run0 0 0 1 7 (-44341538886162) true).map Grid.toRows)
private def box27679_12_gram39_right : Option (Grid 12) := box27679_12_gram39_rightRows.map Grid.ofRows
private theorem box27679_12_gram39_right_eq : splitChild? row27679Orientation.signs box27679_12_gram39_run0 0 0 1 7 (-44341538886162) true = box27679_12_gram39_right := by decide +kernel

private theorem box27679_12_gram40_run : box27679_12_gram39_left.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram39_left :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram39_left

private def box27679_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram39_left 0 0 3 4 (110692205714918) false).map Grid.toRows)
private def box27679_12_gram40_left : Option (Grid 12) := box27679_12_gram40_leftRows.map Grid.ofRows
private theorem box27679_12_gram40_left_eq : splitChild? row27679Orientation.signs box27679_12_gram39_left 0 0 3 4 (110692205714918) false = box27679_12_gram40_left := by decide +kernel

private def box27679_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram39_left 0 0 3 4 (110692205714918) true).map Grid.toRows)
private def box27679_12_gram40_right : Option (Grid 12) := box27679_12_gram40_rightRows.map Grid.ofRows
private theorem box27679_12_gram40_right_eq : splitChild? row27679Orientation.signs box27679_12_gram39_left 0 0 3 4 (110692205714918) true = box27679_12_gram40_right := by decide +kernel

private def box27679_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram40_left.bind (run row27679Orientation.signs 32 0x706276816081705186b981939853b6437581508185baa8b7b596b593819398438543b781957185719741754153419840b7408510b1966094b384b084b364649354936193b0839143804364314031))).map Grid.toRows)
private def box27679_12_gram41_run0 : Option (Grid 12) := box27679_12_gram41_run0Rows.map Grid.ofRows
private theorem box27679_12_gram41_run0_eq : (box27679_12_gram40_left.bind (run row27679Orientation.signs 32 0x706276816081705186b981939853b6437581508185baa8b7b596b593819398438543b781957185719741754153419840b7408510b1966094b384b084b364649354936193b0839143804364314031)) = box27679_12_gram41_run0 := by decide +kernel

private def box27679_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram41_run0.bind (run row27679Orientation.signs 7 0x706276816081705186b981939853))).map Grid.toRows)
private def box27679_12_gram41_run32 : Option (Grid 12) := box27679_12_gram41_run32Rows.map Grid.ofRows
private theorem box27679_12_gram41_run32_eq : (box27679_12_gram41_run0.bind (run row27679Orientation.signs 7 0x706276816081705186b981939853)) = box27679_12_gram41_run32 := by decide +kernel

private theorem box27679_12_gram41_run : box27679_12_gram40_left.bind (run row27679Orientation.signs 39 0x706276816081705186b981939853b6437581508185baa8b7b596b593819398438543b781957185719741754153419840b7408510b1966094b384b084b364649354936193b0839143804364314031) = box27679_12_gram41_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x706276816081705186b981939853b6437581508185baa8b7b596b593819398438543b781957185719741754153419840b7408510b1966094b384b084b364649354936193b0839143804364314031 box27679_12_gram41_run0_eq (box27679_12_gram41_run32_eq)

def box27679_12_gram41 : Tree 12 := .close 39 0x706276816081705186b981939853b6437581508185baa8b7b596b593819398438543b781957185719741754153419840b7408510b1966094b384b084b364649354936193b0839143804364314031
private theorem box27679_12_gram41_checked : box27679_12_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram41_run (by decide +kernel)

private def box27679_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram40_right.bind (run row27679Orientation.signs 12 0xa187a8b7b193b781b741b384b193b0839143904380434031))).map Grid.toRows)
private def box27679_12_gram42_run0 : Option (Grid 12) := box27679_12_gram42_run0Rows.map Grid.ofRows
private theorem box27679_12_gram42_run0_eq : (box27679_12_gram40_right.bind (run row27679Orientation.signs 12 0xa187a8b7b193b781b741b384b193b0839143904380434031)) = box27679_12_gram42_run0 := by decide +kernel

private theorem box27679_12_gram42_run : box27679_12_gram40_right.bind (run row27679Orientation.signs 12 0xa187a8b7b193b781b741b384b193b0839143904380434031) = box27679_12_gram42_run0 :=
  box27679_12_gram42_run0_eq

private def box27679_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram42_run0 0 0 1 7 (-53218227587014) false).map Grid.toRows)
private def box27679_12_gram42_left : Option (Grid 12) := box27679_12_gram42_leftRows.map Grid.ofRows
private theorem box27679_12_gram42_left_eq : splitChild? row27679Orientation.signs box27679_12_gram42_run0 0 0 1 7 (-53218227587014) false = box27679_12_gram42_left := by decide +kernel

private def box27679_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram42_run0 0 0 1 7 (-53218227587014) true).map Grid.toRows)
private def box27679_12_gram42_right : Option (Grid 12) := box27679_12_gram42_rightRows.map Grid.ofRows
private theorem box27679_12_gram42_right_eq : splitChild? row27679Orientation.signs box27679_12_gram42_run0 0 0 1 7 (-53218227587014) true = box27679_12_gram42_right := by decide +kernel

private def box27679_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram42_left.bind (run row27679Orientation.signs 32 0x85bab5a984a7b1a7a187a087819398438043a871b571a0517051a490a94084a7b1a7a174b781758150818571a471a051a49085bab5a9a187a087b184819398438043a971a871b5718471a051705184a7a187b18475a381939843a4909840a087a17580437051503184a75341a490a087a395a09580435043a971547184a775a3a490a091a387a187a395a095a971a871a187a175a8b475a3a471a0517031a397a387a187a695a175807395719741754173417041))).map Grid.toRows)
private def box27679_12_gram43_run0 : Option (Grid 12) := box27679_12_gram43_run0Rows.map Grid.ofRows
private theorem box27679_12_gram43_run0_eq : (box27679_12_gram42_left.bind (run row27679Orientation.signs 32 0x85bab5a984a7b1a7a187a087819398438043a871b571a0517051a490a94084a7b1a7a174b781758150818571a471a051a49085bab5a9a187a087b184819398438043a971a871b5718471a051705184a7a187b18475a381939843a4909840a087a17580437051503184a75341a490a087a395a09580435043a971547184a775a3a490a091a387a187a395a095a971a871a187a175a8b475a3a471a0517031a397a387a187a695a175807395719741754173417041)) = box27679_12_gram43_run0 := by decide +kernel

private def box27679_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram43_run0.bind (run row27679Orientation.signs 32 0x85bab5a984a7b1a7a187a087819398438043a871b571a0517051a490a94084a7b1a7a174b781758150818571a471a051a49085bab5a9a187a087b184819398438043a971a871b5718471a051705184a7a187b18475a381939843a4909840a087a17580437051503184a75341a490a087a395a095))).map Grid.toRows)
private def box27679_12_gram43_run32 : Option (Grid 12) := box27679_12_gram43_run32Rows.map Grid.ofRows
private theorem box27679_12_gram43_run32_eq : (box27679_12_gram43_run0.bind (run row27679Orientation.signs 32 0x85bab5a984a7b1a7a187a087819398438043a871b571a0517051a490a94084a7b1a7a174b781758150818571a471a051a49085bab5a9a187a087b184819398438043a971a871b5718471a051705184a7a187b18475a381939843a4909840a087a17580437051503184a75341a490a087a395a095)) = box27679_12_gram43_run32 := by decide +kernel

private def box27679_12_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram43_run32.bind (run row27679Orientation.signs 26 0x85bab5a984a7b1a7a187a087819398438043a871b571a0517051a490a94084a7b1a7a174b781758150818571a471a051a49085ba))).map Grid.toRows)
private def box27679_12_gram43_run64 : Option (Grid 12) := box27679_12_gram43_run64Rows.map Grid.ofRows
private theorem box27679_12_gram43_run64_eq : (box27679_12_gram43_run32.bind (run row27679Orientation.signs 26 0x85bab5a984a7b1a7a187a087819398438043a871b571a0517051a490a94084a7b1a7a174b781758150818571a471a051a49085ba)) = box27679_12_gram43_run64 := by decide +kernel

private theorem box27679_12_gram43_run : box27679_12_gram42_left.bind (run row27679Orientation.signs 90 0x85bab5a984a7b1a7a187a087819398438043a871b571a0517051a490a94084a7b1a7a174b781758150818571a471a051a49085bab5a9a187a087b184819398438043a971a871b5718471a051705184a7a187b18475a381939843a4909840a087a17580437051503184a75341a490a087a395a09580435043a971547184a775a3a490a091a387a187a395a095a971a871a187a175a8b475a3a471a0517031a397a387a187a695a175807395719741754173417041) = box27679_12_gram43_run64 :=
  run_from_eq row27679Orientation.signs 32 58 0x85bab5a984a7b1a7a187a087819398438043a871b571a0517051a490a94084a7b1a7a174b781758150818571a471a051a49085bab5a9a187a087b184819398438043a971a871b5718471a051705184a7a187b18475a381939843a4909840a087a17580437051503184a75341a490a087a395a09580435043a971547184a775a3a490a091a387a187a395a095a971a871a187a175a8b475a3a471a0517031a397a387a187a695a175807395719741754173417041 box27679_12_gram43_run0_eq (run_from_eq row27679Orientation.signs 32 26 0x85bab5a984a7b1a7a187a087819398438043a871b571a0517051a490a94084a7b1a7a174b781758150818571a471a051a49085bab5a9a187a087b184819398438043a971a871b5718471a051705184a7a187b18475a381939843a4909840a087a17580437051503184a75341a490a087a395a095 box27679_12_gram43_run32_eq (box27679_12_gram43_run64_eq))

private def box27679_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram43_run64 0 0 3 4 (118726736592479) false).map Grid.toRows)
private def box27679_12_gram43_left : Option (Grid 12) := box27679_12_gram43_leftRows.map Grid.ofRows
private theorem box27679_12_gram43_left_eq : splitChild? row27679Orientation.signs box27679_12_gram43_run64 0 0 3 4 (118726736592479) false = box27679_12_gram43_left := by decide +kernel

private def box27679_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram43_run64 0 0 3 4 (118726736592479) true).map Grid.toRows)
private def box27679_12_gram43_right : Option (Grid 12) := box27679_12_gram43_rightRows.map Grid.ofRows
private theorem box27679_12_gram43_right_eq : splitChild? row27679Orientation.signs box27679_12_gram43_run64 0 0 3 4 (118726736592479) true = box27679_12_gram43_right := by decide +kernel

private def box27679_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram43_left.bind (run row27679Orientation.signs 13 0x706276816081705186b98193619398539843b643914380437581))).map Grid.toRows)
private def box27679_12_gram44_run0 : Option (Grid 12) := box27679_12_gram44_run0Rows.map Grid.ofRows
private theorem box27679_12_gram44_run0_eq : (box27679_12_gram43_left.bind (run row27679Orientation.signs 13 0x706276816081705186b98193619398539843b643914380437581)) = box27679_12_gram44_run0 := by decide +kernel

private theorem box27679_12_gram44_run : box27679_12_gram43_left.bind (run row27679Orientation.signs 13 0x706276816081705186b98193619398539843b643914380437581) = box27679_12_gram44_run0 :=
  box27679_12_gram44_run0_eq

def box27679_12_gram44 : Tree 12 := .close 13 0x706276816081705186b98193619398539843b643914380437581
private theorem box27679_12_gram44_checked : box27679_12_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram44_run (by decide +kernel)

private def box27679_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram43_right.bind (run row27679Orientation.signs 32 0x706276817051618086b980b960b9b064819398539843b64380436043607276817581957170519741903185ba86b9b5a984a761a58695b384b084a1746493819398539843b643914380437581a871b57184714031a490a940))).map Grid.toRows)
private def box27679_12_gram45_run0 : Option (Grid 12) := box27679_12_gram45_run0Rows.map Grid.ofRows
private theorem box27679_12_gram45_run0_eq : (box27679_12_gram43_right.bind (run row27679Orientation.signs 32 0x706276817051618086b980b960b9b064819398539843b64380436043607276817581957170519741903185ba86b9b5a984a761a58695b384b084a1746493819398539843b643914380437581a871b57184714031a490a940)) = box27679_12_gram45_run0 := by decide +kernel

private def box27679_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram45_run0.bind (run row27679Orientation.signs 12 0x706276817051618086b980b960b9b064819398539843b643))).map Grid.toRows)
private def box27679_12_gram45_run32 : Option (Grid 12) := box27679_12_gram45_run32Rows.map Grid.ofRows
private theorem box27679_12_gram45_run32_eq : (box27679_12_gram45_run0.bind (run row27679Orientation.signs 12 0x706276817051618086b980b960b9b064819398539843b643)) = box27679_12_gram45_run32 := by decide +kernel

private theorem box27679_12_gram45_run : box27679_12_gram43_right.bind (run row27679Orientation.signs 44 0x706276817051618086b980b960b9b064819398539843b64380436043607276817581957170519741903185ba86b9b5a984a761a58695b384b084a1746493819398539843b643914380437581a871b57184714031a490a940) = box27679_12_gram45_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x706276817051618086b980b960b9b064819398539843b64380436043607276817581957170519741903185ba86b9b5a984a761a58695b384b084a1746493819398539843b643914380437581a871b57184714031a490a940 box27679_12_gram45_run0_eq (box27679_12_gram45_run32_eq)

def box27679_12_gram45 : Tree 12 := .close 44 0x706276817051618086b980b960b9b064819398539843b64380436043607276817581957170519741903185ba86b9b5a984a761a58695b384b084a1746493819398539843b643914380437581a871b57184714031a490a940
private theorem box27679_12_gram45_checked : box27679_12_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram45_run (by decide +kernel)

def box27679_12_gram43 : Tree 12 := .split 90 0x85bab5a984a7b1a7a187a087819398438043a871b571a0517051a490a94084a7b1a7a174b781758150818571a471a051a49085bab5a9a187a087b184819398438043a971a871b5718471a051705184a7a187b18475a381939843a4909840a087a17580437051503184a75341a490a087a395a09580435043a971547184a775a3a490a091a387a187a395a095a971a871a187a175a8b475a3a471a0517031a397a387a187a695a175807395719741754173417041 3 4 (118726736592479) box27679_12_gram44 box27679_12_gram45
private theorem box27679_12_gram43_checked : box27679_12_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram43_run box27679_12_gram43_left_eq box27679_12_gram43_right_eq box27679_12_gram44_checked box27679_12_gram45_checked

private def box27679_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram42_right.bind (run row27679Orientation.signs 26 0xa0515043b571b5a984a7a17475a3a490a395a095a091b781a971a0517031a397a387a187a8b4b174a1749571a471547197417341))).map Grid.toRows)
private def box27679_12_gram46_run0 : Option (Grid 12) := box27679_12_gram46_run0Rows.map Grid.ofRows
private theorem box27679_12_gram46_run0_eq : (box27679_12_gram42_right.bind (run row27679Orientation.signs 26 0xa0515043b571b5a984a7a17475a3a490a395a095a091b781a971a0517031a397a387a187a8b4b174a1749571a471547197417341)) = box27679_12_gram46_run0 := by decide +kernel

private theorem box27679_12_gram46_run : box27679_12_gram42_right.bind (run row27679Orientation.signs 26 0xa0515043b571b5a984a7a17475a3a490a395a095a091b781a971a0517031a397a387a187a8b4b174a1749571a471547197417341) = box27679_12_gram46_run0 :=
  box27679_12_gram46_run0_eq

private def box27679_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram46_run0 0 0 3 4 (118726736592479) false).map Grid.toRows)
private def box27679_12_gram46_left : Option (Grid 12) := box27679_12_gram46_leftRows.map Grid.ofRows
private theorem box27679_12_gram46_left_eq : splitChild? row27679Orientation.signs box27679_12_gram46_run0 0 0 3 4 (118726736592479) false = box27679_12_gram46_left := by decide +kernel

private def box27679_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram46_run0 0 0 3 4 (118726736592479) true).map Grid.toRows)
private def box27679_12_gram46_right : Option (Grid 12) := box27679_12_gram46_rightRows.map Grid.ofRows
private theorem box27679_12_gram46_right_eq : splitChild? row27679Orientation.signs box27679_12_gram46_run0 0 0 3 4 (118726736592479) true = box27679_12_gram46_right := by decide +kernel

private def box27679_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram46_left.bind (run row27679Orientation.signs 18 0x706276816081867186b961a5a69581939843b64380436043987195718471974191438143))).map Grid.toRows)
private def box27679_12_gram47_run0 : Option (Grid 12) := box27679_12_gram47_run0Rows.map Grid.ofRows
private theorem box27679_12_gram47_run0_eq : (box27679_12_gram46_left.bind (run row27679Orientation.signs 18 0x706276816081867186b961a5a69581939843b64380436043987195718471974191438143)) = box27679_12_gram47_run0 := by decide +kernel

private theorem box27679_12_gram47_run : box27679_12_gram46_left.bind (run row27679Orientation.signs 18 0x706276816081867186b961a5a69581939843b64380436043987195718471974191438143) = box27679_12_gram47_run0 :=
  box27679_12_gram47_run0_eq

def box27679_12_gram47 : Tree 12 := .close 18 0x706276816081867186b961a5a69581939843b64380436043987195718471974191438143
private theorem box27679_12_gram47_checked : box27679_12_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram47_run (by decide +kernel)

private def box27679_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram46_right.bind (run row27679Orientation.signs 32 0x80baa0b8b096a096b695a685867580b4b584b084b064804360727632768175815481857184713270762085ba86b9b5a984a761a5a695869575a3a19381939853a6539843b6436043a971a871b57195718571974190317031a490984085ba84a7a387a187a087a395a0956094b08475a36493b1939143814390438043a8717341534170414031a490))).map Grid.toRows)
private def box27679_12_gram48_run0 : Option (Grid 12) := box27679_12_gram48_run0Rows.map Grid.ofRows
private theorem box27679_12_gram48_run0_eq : (box27679_12_gram46_right.bind (run row27679Orientation.signs 32 0x80baa0b8b096a096b695a685867580b4b584b084b064804360727632768175815481857184713270762085ba86b9b5a984a761a5a695869575a3a19381939853a6539843b6436043a971a871b57195718571974190317031a490984085ba84a7a387a187a087a395a0956094b08475a36493b1939143814390438043a8717341534170414031a490)) = box27679_12_gram48_run0 := by decide +kernel

private def box27679_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram48_run0.bind (run row27679Orientation.signs 32 0x80baa0b8b096a096b695a685867580b4b584b084b064804360727632768175815481857184713270762085ba86b9b5a984a761a5a695869575a3a19381939853a6539843b6436043))).map Grid.toRows)
private def box27679_12_gram48_run32 : Option (Grid 12) := box27679_12_gram48_run32Rows.map Grid.ofRows
private theorem box27679_12_gram48_run32_eq : (box27679_12_gram48_run0.bind (run row27679Orientation.signs 32 0x80baa0b8b096a096b695a685867580b4b584b084b064804360727632768175815481857184713270762085ba86b9b5a984a761a5a695869575a3a19381939853a6539843b6436043)) = box27679_12_gram48_run32 := by decide +kernel

private def box27679_12_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram48_run32.bind (run row27679Orientation.signs 4 0x80baa0b8b096a096))).map Grid.toRows)
private def box27679_12_gram48_run64 : Option (Grid 12) := box27679_12_gram48_run64Rows.map Grid.ofRows
private theorem box27679_12_gram48_run64_eq : (box27679_12_gram48_run32.bind (run row27679Orientation.signs 4 0x80baa0b8b096a096)) = box27679_12_gram48_run64 := by decide +kernel

private theorem box27679_12_gram48_run : box27679_12_gram46_right.bind (run row27679Orientation.signs 68 0x80baa0b8b096a096b695a685867580b4b584b084b064804360727632768175815481857184713270762085ba86b9b5a984a761a5a695869575a3a19381939853a6539843b6436043a971a871b57195718571974190317031a490984085ba84a7a387a187a087a395a0956094b08475a36493b1939143814390438043a8717341534170414031a490) = box27679_12_gram48_run64 :=
  run_from_eq row27679Orientation.signs 32 36 0x80baa0b8b096a096b695a685867580b4b584b084b064804360727632768175815481857184713270762085ba86b9b5a984a761a5a695869575a3a19381939853a6539843b6436043a971a871b57195718571974190317031a490984085ba84a7a387a187a087a395a0956094b08475a36493b1939143814390438043a8717341534170414031a490 box27679_12_gram48_run0_eq (run_from_eq row27679Orientation.signs 32 4 0x80baa0b8b096a096b695a685867580b4b584b084b064804360727632768175815481857184713270762085ba86b9b5a984a761a5a695869575a3a19381939853a6539843b6436043 box27679_12_gram48_run32_eq (box27679_12_gram48_run64_eq))

def box27679_12_gram48 : Tree 12 := .close 68 0x80baa0b8b096a096b695a685867580b4b584b084b064804360727632768175815481857184713270762085ba86b9b5a984a761a5a695869575a3a19381939853a6539843b6436043a971a871b57195718571974190317031a490984085ba84a7a387a187a087a395a0956094b08475a36493b1939143814390438043a8717341534170414031a490
private theorem box27679_12_gram48_checked : box27679_12_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram48_run (by decide +kernel)

def box27679_12_gram46 : Tree 12 := .split 26 0xa0515043b571b5a984a7a17475a3a490a395a095a091b781a971a0517031a397a387a187a8b4b174a1749571a471547197417341 3 4 (118726736592479) box27679_12_gram47 box27679_12_gram48
private theorem box27679_12_gram46_checked : box27679_12_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram46_run box27679_12_gram46_left_eq box27679_12_gram46_right_eq box27679_12_gram47_checked box27679_12_gram48_checked

def box27679_12_gram42 : Tree 12 := .split 12 0xa187a8b7b193b781b741b384b193b0839143904380434031 1 7 (-53218227587014) box27679_12_gram43 box27679_12_gram46
private theorem box27679_12_gram42_checked : box27679_12_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram42_run box27679_12_gram42_left_eq box27679_12_gram42_right_eq box27679_12_gram43_checked box27679_12_gram46_checked

def box27679_12_gram40 : Tree 12 := .split 0 0x0 3 4 (110692205714918) box27679_12_gram41 box27679_12_gram42
private theorem box27679_12_gram40_checked : box27679_12_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram40_run box27679_12_gram40_left_eq box27679_12_gram40_right_eq box27679_12_gram41_checked box27679_12_gram42_checked

private def box27679_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram39_right.bind (run row27679Orientation.signs 19 0xa94085ba97a1b571a471a051a8b7b2a7b1a7a187b781a8b7b174a174b78184715471b7417541))).map Grid.toRows)
private def box27679_12_gram49_run0 : Option (Grid 12) := box27679_12_gram49_run0Rows.map Grid.ofRows
private theorem box27679_12_gram49_run0_eq : (box27679_12_gram39_right.bind (run row27679Orientation.signs 19 0xa94085ba97a1b571a471a051a8b7b2a7b1a7a187b781a8b7b174a174b78184715471b7417541)) = box27679_12_gram49_run0 := by decide +kernel

private theorem box27679_12_gram49_run : box27679_12_gram39_right.bind (run row27679Orientation.signs 19 0xa94085ba97a1b571a471a051a8b7b2a7b1a7a187b781a8b7b174a174b78184715471b7417541) = box27679_12_gram49_run0 :=
  box27679_12_gram49_run0_eq

private def box27679_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram49_run0 0 0 3 4 (110692205714918) false).map Grid.toRows)
private def box27679_12_gram49_left : Option (Grid 12) := box27679_12_gram49_leftRows.map Grid.ofRows
private theorem box27679_12_gram49_left_eq : splitChild? row27679Orientation.signs box27679_12_gram49_run0 0 0 3 4 (110692205714918) false = box27679_12_gram49_left := by decide +kernel

private def box27679_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram49_run0 0 0 3 4 (110692205714918) true).map Grid.toRows)
private def box27679_12_gram49_right : Option (Grid 12) := box27679_12_gram49_rightRows.map Grid.ofRows
private theorem box27679_12_gram49_right_eq : splitChild? row27679Orientation.signs box27679_12_gram49_run0 0 0 3 4 (110692205714918) true = box27679_12_gram49_right := by decide +kernel

private def box27679_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram49_left.bind (run row27679Orientation.signs 32 0x854185baa8b784a7b596b593819398539843b7819571975197415341a4909840a098a087b384b364649354939853984395439143814390438043704164314031))).map Grid.toRows)
private def box27679_12_gram50_run0 : Option (Grid 12) := box27679_12_gram50_run0Rows.map Grid.ofRows
private theorem box27679_12_gram50_run0_eq : (box27679_12_gram49_left.bind (run row27679Orientation.signs 32 0x854185baa8b784a7b596b593819398539843b7819571975197415341a4909840a098a087b384b364649354939853984395439143814390438043704164314031)) = box27679_12_gram50_run0 := by decide +kernel

private theorem box27679_12_gram50_run : box27679_12_gram49_left.bind (run row27679Orientation.signs 32 0x854185baa8b784a7b596b593819398539843b7819571975197415341a4909840a098a087b384b364649354939853984395439143814390438043704164314031) = box27679_12_gram50_run0 :=
  box27679_12_gram50_run0_eq

def box27679_12_gram50 : Tree 12 := .close 32 0x854185baa8b784a7b596b593819398539843b7819571975197415341a4909840a098a087b384b364649354939853984395439143814390438043704164314031
private theorem box27679_12_gram50_checked : box27679_12_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram50_run (by decide +kernel)

private def box27679_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram49_right.bind (run row27679Orientation.signs 32 0x106361726072706276817081608186718031762121b0813086b9b1a7a187b29661a5a695b084817481939843b643804398318031b4a092a0a9409840a09884a7b084817498538043a471a0518051a490984085bab5a984a7a1748174504354819571a051a490a94085bab5a984a7a095a174504397a1a091a971b5719571974175415031a4905493914390435341b0414031))).map Grid.toRows)
private def box27679_12_gram51_run0 : Option (Grid 12) := box27679_12_gram51_run0Rows.map Grid.ofRows
private theorem box27679_12_gram51_run0_eq : (box27679_12_gram49_right.bind (run row27679Orientation.signs 32 0x106361726072706276817081608186718031762121b0813086b9b1a7a187b29661a5a695b084817481939843b643804398318031b4a092a0a9409840a09884a7b084817498538043a471a0518051a490984085bab5a984a7a1748174504354819571a051a490a94085bab5a984a7a095a174504397a1a091a971b5719571974175415031a4905493914390435341b0414031)) = box27679_12_gram51_run0 := by decide +kernel

private def box27679_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram51_run0.bind (run row27679Orientation.signs 32 0x106361726072706276817081608186718031762121b0813086b9b1a7a187b29661a5a695b084817481939843b643804398318031b4a092a0a9409840a09884a7b084817498538043a471a0518051a4909840))).map Grid.toRows)
private def box27679_12_gram51_run32 : Option (Grid 12) := box27679_12_gram51_run32Rows.map Grid.ofRows
private theorem box27679_12_gram51_run32_eq : (box27679_12_gram51_run0.bind (run row27679Orientation.signs 32 0x106361726072706276817081608186718031762121b0813086b9b1a7a187b29661a5a695b084817481939843b643804398318031b4a092a0a9409840a09884a7b084817498538043a471a0518051a4909840)) = box27679_12_gram51_run32 := by decide +kernel

private def box27679_12_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram51_run32.bind (run row27679Orientation.signs 9 0x106361726072706276817081608186718031))).map Grid.toRows)
private def box27679_12_gram51_run64 : Option (Grid 12) := box27679_12_gram51_run64Rows.map Grid.ofRows
private theorem box27679_12_gram51_run64_eq : (box27679_12_gram51_run32.bind (run row27679Orientation.signs 9 0x106361726072706276817081608186718031)) = box27679_12_gram51_run64 := by decide +kernel

private theorem box27679_12_gram51_run : box27679_12_gram49_right.bind (run row27679Orientation.signs 73 0x106361726072706276817081608186718031762121b0813086b9b1a7a187b29661a5a695b084817481939843b643804398318031b4a092a0a9409840a09884a7b084817498538043a471a0518051a490984085bab5a984a7a1748174504354819571a051a490a94085bab5a984a7a095a174504397a1a091a971b5719571974175415031a4905493914390435341b0414031) = box27679_12_gram51_run64 :=
  run_from_eq row27679Orientation.signs 32 41 0x106361726072706276817081608186718031762121b0813086b9b1a7a187b29661a5a695b084817481939843b643804398318031b4a092a0a9409840a09884a7b084817498538043a471a0518051a490984085bab5a984a7a1748174504354819571a051a490a94085bab5a984a7a095a174504397a1a091a971b5719571974175415031a4905493914390435341b0414031 box27679_12_gram51_run0_eq (run_from_eq row27679Orientation.signs 32 9 0x106361726072706276817081608186718031762121b0813086b9b1a7a187b29661a5a695b084817481939843b643804398318031b4a092a0a9409840a09884a7b084817498538043a471a0518051a4909840 box27679_12_gram51_run32_eq (box27679_12_gram51_run64_eq))

def box27679_12_gram51 : Tree 12 := .close 73 0x106361726072706276817081608186718031762121b0813086b9b1a7a187b29661a5a695b084817481939843b643804398318031b4a092a0a9409840a09884a7b084817498538043a471a0518051a490984085bab5a984a7a1748174504354819571a051a490a94085bab5a984a7a095a174504397a1a091a971b5719571974175415031a4905493914390435341b0414031
private theorem box27679_12_gram51_checked : box27679_12_gram51.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram51_run (by decide +kernel)

def box27679_12_gram49 : Tree 12 := .split 19 0xa94085ba97a1b571a471a051a8b7b2a7b1a7a187b781a8b7b174a174b78184715471b7417541 3 4 (110692205714918) box27679_12_gram50 box27679_12_gram51
private theorem box27679_12_gram49_checked : box27679_12_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram49_run box27679_12_gram49_left_eq box27679_12_gram49_right_eq box27679_12_gram50_checked box27679_12_gram51_checked

def box27679_12_gram39 : Tree 12 := .split 5 0xb184b193b36491435043 1 7 (-44341538886162) box27679_12_gram40 box27679_12_gram49
private theorem box27679_12_gram39_checked : box27679_12_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram39_run box27679_12_gram39_left_eq box27679_12_gram39_right_eq box27679_12_gram40_checked box27679_12_gram49_checked

def box27679_12_gram37 : Tree 12 := .split 0 0x0 3 4 (94623143959797) box27679_12_gram38 box27679_12_gram39
theorem box27679_12_gram37_checked : box27679_12_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram37_run box27679_12_gram37_left_eq box27679_12_gram37_right_eq box27679_12_gram38_checked box27679_12_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
