module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram1345_run : box27686_15_gram1344_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1344_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1344_left

private def box27686_15_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1344_left 0 0 1 7 (-53570885773292) false).map Grid.toRows)
private def box27686_15_gram1345_left : Option (Grid 12) := box27686_15_gram1345_leftRows.map Grid.ofRows
private theorem box27686_15_gram1345_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1344_left 0 0 1 7 (-53570885773292) false = box27686_15_gram1345_left := by decide +kernel

private def box27686_15_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1344_left 0 0 1 7 (-53570885773292) true).map Grid.toRows)
private def box27686_15_gram1345_right : Option (Grid 12) := box27686_15_gram1345_rightRows.map Grid.ofRows
private theorem box27686_15_gram1345_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1344_left 0 0 1 7 (-53570885773292) true = box27686_15_gram1345_right := by decide +kernel

private def box27686_15_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1345_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_15_gram1346_run0 : Option (Grid 12) := box27686_15_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1346_run0_eq : (box27686_15_gram1345_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_15_gram1346_run0 := by decide +kernel

private theorem box27686_15_gram1346_run : box27686_15_gram1345_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_15_gram1346_run0 :=
  box27686_15_gram1346_run0_eq

def box27686_15_gram1346 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_15_gram1346_checked : box27686_15_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1345_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1346_run (by decide +kernel)

private def box27686_15_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1345_right.bind (run row27686Orientation.signs 5 0xa38771837083807387a1))).map Grid.toRows)
private def box27686_15_gram1347_run0 : Option (Grid 12) := box27686_15_gram1347_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1347_run0_eq : (box27686_15_gram1345_right.bind (run row27686Orientation.signs 5 0xa38771837083807387a1)) = box27686_15_gram1347_run0 := by decide +kernel

private theorem box27686_15_gram1347_run : box27686_15_gram1345_right.bind (run row27686Orientation.signs 5 0xa38771837083807387a1) = box27686_15_gram1347_run0 :=
  box27686_15_gram1347_run0_eq

private def box27686_15_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1347_run0 0 0 3 7 (134391686680598) false).map Grid.toRows)
private def box27686_15_gram1347_left : Option (Grid 12) := box27686_15_gram1347_leftRows.map Grid.ofRows
private theorem box27686_15_gram1347_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1347_run0 0 0 3 7 (134391686680598) false = box27686_15_gram1347_left := by decide +kernel

private def box27686_15_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1347_run0 0 0 3 7 (134391686680598) true).map Grid.toRows)
private def box27686_15_gram1347_right : Option (Grid 12) := box27686_15_gram1347_rightRows.map Grid.ofRows
private theorem box27686_15_gram1347_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1347_run0 0 0 3 7 (134391686680598) true = box27686_15_gram1347_right := by decide +kernel

private def box27686_15_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1347_left.bind (run row27686Orientation.signs 28 0xb18371838173217387a13270b398b083708198318031a287b783918392738273817397809830b3a8a387a0738073914387a1437187317031))).map Grid.toRows)
private def box27686_15_gram1348_run0 : Option (Grid 12) := box27686_15_gram1348_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1348_run0_eq : (box27686_15_gram1347_left.bind (run row27686Orientation.signs 28 0xb18371838173217387a13270b398b083708198318031a287b783918392738273817397809830b3a8a387a0738073914387a1437187317031)) = box27686_15_gram1348_run0 := by decide +kernel

private theorem box27686_15_gram1348_run : box27686_15_gram1347_left.bind (run row27686Orientation.signs 28 0xb18371838173217387a13270b398b083708198318031a287b783918392738273817397809830b3a8a387a0738073914387a1437187317031) = box27686_15_gram1348_run0 :=
  box27686_15_gram1348_run0_eq

private def box27686_15_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1348_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram1348_left : Option (Grid 12) := box27686_15_gram1348_leftRows.map Grid.ofRows
private theorem box27686_15_gram1348_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1348_run0 0 0 1 10 (44820424855727) false = box27686_15_gram1348_left := by decide +kernel

private def box27686_15_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1348_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram1348_right : Option (Grid 12) := box27686_15_gram1348_rightRows.map Grid.ofRows
private theorem box27686_15_gram1348_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1348_run0 0 0 1 10 (44820424855727) true = box27686_15_gram1348_right := by decide +kernel

private def box27686_15_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1348_left.bind (run row27686Orientation.signs 32 0x90b8b072b2a1ba81b7817081ba71a27198318731803121a0b180b098b197a087b08491837183817387a1b7817381a08170814081a2719831973187319031803184909780b1939183718370838473817387a184a1))).map Grid.toRows)
private def box27686_15_gram1349_run0 : Option (Grid 12) := box27686_15_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1349_run0_eq : (box27686_15_gram1348_left.bind (run row27686Orientation.signs 32 0x90b8b072b2a1ba81b7817081ba71a27198318731803121a0b180b098b197a087b08491837183817387a1b7817381a08170814081a2719831973187319031803184909780b1939183718370838473817387a184a1)) = box27686_15_gram1349_run0 := by decide +kernel

private def box27686_15_gram1349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1349_run0.bind (run row27686Orientation.signs 10 0x90b8b072b2a1ba81b7817081ba71a27198318731))).map Grid.toRows)
private def box27686_15_gram1349_run32 : Option (Grid 12) := box27686_15_gram1349_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1349_run32_eq : (box27686_15_gram1349_run0.bind (run row27686Orientation.signs 10 0x90b8b072b2a1ba81b7817081ba71a27198318731)) = box27686_15_gram1349_run32 := by decide +kernel

private theorem box27686_15_gram1349_run : box27686_15_gram1348_left.bind (run row27686Orientation.signs 42 0x90b8b072b2a1ba81b7817081ba71a27198318731803121a0b180b098b197a087b08491837183817387a1b7817381a08170814081a2719831973187319031803184909780b1939183718370838473817387a184a1) = box27686_15_gram1349_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x90b8b072b2a1ba81b7817081ba71a27198318731803121a0b180b098b197a087b08491837183817387a1b7817381a08170814081a2719831973187319031803184909780b1939183718370838473817387a184a1 box27686_15_gram1349_run0_eq (box27686_15_gram1349_run32_eq)

def box27686_15_gram1349 : Tree 12 := .close 42 0x90b8b072b2a1ba81b7817081ba71a27198318731803121a0b180b098b197a087b08491837183817387a1b7817381a08170814081a2719831973187319031803184909780b1939183718370838473817387a184a1
private theorem box27686_15_gram1349_checked : box27686_15_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1348_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1349_run (by decide +kernel)

private def box27686_15_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1348_right.bind (run row27686Orientation.signs 14 0xb18398319031b398918371838473817387a19831a9839183817387a1))).map Grid.toRows)
private def box27686_15_gram1350_run0 : Option (Grid 12) := box27686_15_gram1350_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1350_run0_eq : (box27686_15_gram1348_right.bind (run row27686Orientation.signs 14 0xb18398319031b398918371838473817387a19831a9839183817387a1)) = box27686_15_gram1350_run0 := by decide +kernel

private theorem box27686_15_gram1350_run : box27686_15_gram1348_right.bind (run row27686Orientation.signs 14 0xb18398319031b398918371838473817387a19831a9839183817387a1) = box27686_15_gram1350_run0 :=
  box27686_15_gram1350_run0_eq

private def box27686_15_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1350_run0 0 0 1 7 (-33861946711518) false).map Grid.toRows)
private def box27686_15_gram1350_left : Option (Grid 12) := box27686_15_gram1350_leftRows.map Grid.ofRows
private theorem box27686_15_gram1350_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1350_run0 0 0 1 7 (-33861946711518) false = box27686_15_gram1350_left := by decide +kernel

private def box27686_15_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1350_run0 0 0 1 7 (-33861946711518) true).map Grid.toRows)
private def box27686_15_gram1350_right : Option (Grid 12) := box27686_15_gram1350_rightRows.map Grid.ofRows
private theorem box27686_15_gram1350_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1350_run0 0 0 1 7 (-33861946711518) true = box27686_15_gram1350_right := by decide +kernel

private def box27686_15_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1350_left.bind (run row27686Orientation.signs 10 0x8410409884a7a487807387a184a1a47187318490))).map Grid.toRows)
private def box27686_15_gram1351_run0 : Option (Grid 12) := box27686_15_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1351_run0_eq : (box27686_15_gram1350_left.bind (run row27686Orientation.signs 10 0x8410409884a7a487807387a184a1a47187318490)) = box27686_15_gram1351_run0 := by decide +kernel

private theorem box27686_15_gram1351_run : box27686_15_gram1350_left.bind (run row27686Orientation.signs 10 0x8410409884a7a487807387a184a1a47187318490) = box27686_15_gram1351_run0 :=
  box27686_15_gram1351_run0_eq

def box27686_15_gram1351 : Tree 12 := .close 10 0x8410409884a7a487807387a184a1a47187318490
private theorem box27686_15_gram1351_checked : box27686_15_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1350_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1351_run (by decide +kernel)

private def box27686_15_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1350_right.bind (run row27686Orientation.signs 32 0x4390b7814081b1978473b7814390b197b7814081a2716320b19784732173b78143903270b1976072b781a081708140819780b19784738073b7817081439080737081408154717651849075a1a97163714371973187317031))).map Grid.toRows)
private def box27686_15_gram1352_run0 : Option (Grid 12) := box27686_15_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1352_run0_eq : (box27686_15_gram1350_right.bind (run row27686Orientation.signs 32 0x4390b7814081b1978473b7814390b197b7814081a2716320b19784732173b78143903270b1976072b781a081708140819780b19784738073b7817081439080737081408154717651849075a1a97163714371973187317031)) = box27686_15_gram1352_run0 := by decide +kernel

private def box27686_15_gram1352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1352_run0.bind (run row27686Orientation.signs 12 0x4390b7814081b1978473b7814390b197b7814081a2716320))).map Grid.toRows)
private def box27686_15_gram1352_run32 : Option (Grid 12) := box27686_15_gram1352_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1352_run32_eq : (box27686_15_gram1352_run0.bind (run row27686Orientation.signs 12 0x4390b7814081b1978473b7814390b197b7814081a2716320)) = box27686_15_gram1352_run32 := by decide +kernel

private theorem box27686_15_gram1352_run : box27686_15_gram1350_right.bind (run row27686Orientation.signs 44 0x4390b7814081b1978473b7814390b197b7814081a2716320b19784732173b78143903270b1976072b781a081708140819780b19784738073b7817081439080737081408154717651849075a1a97163714371973187317031) = box27686_15_gram1352_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x4390b7814081b1978473b7814390b197b7814081a2716320b19784732173b78143903270b1976072b781a081708140819780b19784738073b7817081439080737081408154717651849075a1a97163714371973187317031 box27686_15_gram1352_run0_eq (box27686_15_gram1352_run32_eq)

private def box27686_15_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1352_run32 0 0 3 7 (122760867441401) false).map Grid.toRows)
private def box27686_15_gram1352_left : Option (Grid 12) := box27686_15_gram1352_leftRows.map Grid.ofRows
private theorem box27686_15_gram1352_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1352_run32 0 0 3 7 (122760867441401) false = box27686_15_gram1352_left := by decide +kernel

private def box27686_15_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1352_run32 0 0 3 7 (122760867441401) true).map Grid.toRows)
private def box27686_15_gram1352_right : Option (Grid 12) := box27686_15_gram1352_rightRows.map Grid.ofRows
private theorem box27686_15_gram1352_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1352_run32 0 0 3 7 (122760867441401) true = box27686_15_gram1352_right := by decide +kernel

private def box27686_15_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1352_left.bind (run row27686Orientation.signs 32 0x91739781983198b081738073b07287a1b781b281b19782b69783918382738173217387a1b781708198319731b18032708640b098b297b197978391838473817380736453647263726072b06287a1b78170814081983197319231903192a084903270b197a983978391838473427381732173a07380737653a371537170313270))).map Grid.toRows)
private def box27686_15_gram1353_run0 : Option (Grid 12) := box27686_15_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1353_run0_eq : (box27686_15_gram1352_left.bind (run row27686Orientation.signs 32 0x91739781983198b081738073b07287a1b781b281b19782b69783918382738173217387a1b781708198319731b18032708640b098b297b197978391838473817380736453647263726072b06287a1b78170814081983197319231903192a084903270b197a983978391838473427381732173a07380737653a371537170313270)) = box27686_15_gram1353_run0 := by decide +kernel

private def box27686_15_gram1353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1353_run0.bind (run row27686Orientation.signs 32 0x91739781983198b081738073b07287a1b781b281b19782b69783918382738173217387a1b781708198319731b18032708640b098b297b1979783918384738173))).map Grid.toRows)
private def box27686_15_gram1353_run32 : Option (Grid 12) := box27686_15_gram1353_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1353_run32_eq : (box27686_15_gram1353_run0.bind (run row27686Orientation.signs 32 0x91739781983198b081738073b07287a1b781b281b19782b69783918382738173217387a1b781708198319731b18032708640b098b297b1979783918384738173)) = box27686_15_gram1353_run32 := by decide +kernel

private theorem box27686_15_gram1353_run : box27686_15_gram1352_left.bind (run row27686Orientation.signs 64 0x91739781983198b081738073b07287a1b781b281b19782b69783918382738173217387a1b781708198319731b18032708640b098b297b197978391838473817380736453647263726072b06287a1b78170814081983197319231903192a084903270b197a983978391838473427381732173a07380737653a371537170313270) = box27686_15_gram1353_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x91739781983198b081738073b07287a1b781b281b19782b69783918382738173217387a1b781708198319731b18032708640b098b297b197978391838473817380736453647263726072b06287a1b78170814081983197319231903192a084903270b197a983978391838473427381732173a07380737653a371537170313270 box27686_15_gram1353_run0_eq (box27686_15_gram1353_run32_eq)

def box27686_15_gram1353 : Tree 12 := .close 64 0x91739781983198b081738073b07287a1b781b281b19782b69783918382738173217387a1b781708198319731b18032708640b098b297b197978391838473817380736453647263726072b06287a1b78170814081983197319231903192a084903270b197a983978391838473427381732173a07380737653a371537170313270
private theorem box27686_15_gram1353_checked : box27686_15_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1352_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1353_run (by decide +kernel)

private def box27686_15_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1352_right.bind (run row27686Orientation.signs 28 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a0879783918371838273817380739043b78198714371973187317031))).map Grid.toRows)
private def box27686_15_gram1354_run0 : Option (Grid 12) := box27686_15_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1354_run0_eq : (box27686_15_gram1352_right.bind (run row27686Orientation.signs 28 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a0879783918371838273817380739043b78198714371973187317031)) = box27686_15_gram1354_run0 := by decide +kernel

private theorem box27686_15_gram1354_run : box27686_15_gram1352_right.bind (run row27686Orientation.signs 28 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a0879783918371838273817380739043b78198714371973187317031) = box27686_15_gram1354_run0 :=
  box27686_15_gram1354_run0_eq

def box27686_15_gram1354 : Tree 12 := .close 28 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a0879783918371838273817380739043b78198714371973187317031
private theorem box27686_15_gram1354_checked : box27686_15_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1352_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1354_run (by decide +kernel)

def box27686_15_gram1352 : Tree 12 := .split 44 0x4390b7814081b1978473b7814390b197b7814081a2716320b19784732173b78143903270b1976072b781a081708140819780b19784738073b7817081439080737081408154717651849075a1a97163714371973187317031 3 7 (122760867441401) box27686_15_gram1353 box27686_15_gram1354
private theorem box27686_15_gram1352_checked : box27686_15_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1350_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1352_run box27686_15_gram1352_left_eq box27686_15_gram1352_right_eq box27686_15_gram1353_checked box27686_15_gram1354_checked

def box27686_15_gram1350 : Tree 12 := .split 14 0xb18398319031b398918371838473817387a19831a9839183817387a1 1 7 (-33861946711518) box27686_15_gram1351 box27686_15_gram1352
private theorem box27686_15_gram1350_checked : box27686_15_gram1350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1348_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1350_run box27686_15_gram1350_left_eq box27686_15_gram1350_right_eq box27686_15_gram1351_checked box27686_15_gram1352_checked

def box27686_15_gram1348 : Tree 12 := .split 28 0xb18371838173217387a13270b398b083708198318031a287b783918392738273817397809830b3a8a387a0738073914387a1437187317031 1 10 (44820424855727) box27686_15_gram1349 box27686_15_gram1350
private theorem box27686_15_gram1348_checked : box27686_15_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1347_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1348_run box27686_15_gram1348_left_eq box27686_15_gram1348_right_eq box27686_15_gram1349_checked box27686_15_gram1350_checked

private def box27686_15_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1347_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_15_gram1355_run0 : Option (Grid 12) := box27686_15_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1355_run0_eq : (box27686_15_gram1347_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_15_gram1355_run0 := by decide +kernel

private theorem box27686_15_gram1355_run : box27686_15_gram1347_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_15_gram1355_run0 :=
  box27686_15_gram1355_run0_eq

def box27686_15_gram1355 : Tree 12 := .close 1 0x8731
private theorem box27686_15_gram1355_checked : box27686_15_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1347_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1355_run (by decide +kernel)

def box27686_15_gram1347 : Tree 12 := .split 5 0xa38771837083807387a1 3 7 (134391686680598) box27686_15_gram1348 box27686_15_gram1355
private theorem box27686_15_gram1347_checked : box27686_15_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1345_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1347_run box27686_15_gram1347_left_eq box27686_15_gram1347_right_eq box27686_15_gram1348_checked box27686_15_gram1355_checked

def box27686_15_gram1345 : Tree 12 := .split 0 0x0 1 7 (-53570885773292) box27686_15_gram1346 box27686_15_gram1347
theorem box27686_15_gram1345_checked : box27686_15_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1344_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1345_run box27686_15_gram1345_left_eq box27686_15_gram1345_right_eq box27686_15_gram1346_checked box27686_15_gram1347_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
