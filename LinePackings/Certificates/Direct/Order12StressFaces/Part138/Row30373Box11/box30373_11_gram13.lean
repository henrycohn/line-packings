module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.Bounds

/-! # Gram checks for row 30373 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30373_11_gram13_run : box30373_11_gram12_left.bind (run row30373Orientation.signs 0 0x0) = box30373_11_gram12_left :=
  run_from_zero row30373Orientation.signs 0 box30373_11_gram12_left

private def box30373_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram12_left 0 0 0 9 (167172241751508) false).map Grid.toRows)
private def box30373_11_gram13_left : Option (Grid 12) := box30373_11_gram13_leftRows.map Grid.ofRows
private theorem box30373_11_gram13_left_eq : splitChild? row30373Orientation.signs box30373_11_gram12_left 0 0 0 9 (167172241751508) false = box30373_11_gram13_left := by decide +kernel

private def box30373_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram12_left 0 0 0 9 (167172241751508) true).map Grid.toRows)
private def box30373_11_gram13_right : Option (Grid 12) := box30373_11_gram13_rightRows.map Grid.ofRows
private theorem box30373_11_gram13_right_eq : splitChild? row30373Orientation.signs box30373_11_gram12_left 0 0 0 9 (167172241751508) true = box30373_11_gram13_right := by decide +kernel

private theorem box30373_11_gram14_run : box30373_11_gram13_left.bind (run row30373Orientation.signs 0 0x0) = box30373_11_gram13_left :=
  run_from_zero row30373Orientation.signs 0 box30373_11_gram13_left

private def box30373_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram13_left 0 0 0 5 (64366608615592) false).map Grid.toRows)
private def box30373_11_gram14_left : Option (Grid 12) := box30373_11_gram14_leftRows.map Grid.ofRows
private theorem box30373_11_gram14_left_eq : splitChild? row30373Orientation.signs box30373_11_gram13_left 0 0 0 5 (64366608615592) false = box30373_11_gram14_left := by decide +kernel

private def box30373_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram13_left 0 0 0 5 (64366608615592) true).map Grid.toRows)
private def box30373_11_gram14_right : Option (Grid 12) := box30373_11_gram14_rightRows.map Grid.ofRows
private theorem box30373_11_gram14_right_eq : splitChild? row30373Orientation.signs box30373_11_gram13_left 0 0 0 5 (64366608615592) true = box30373_11_gram14_right := by decide +kernel

private def box30373_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram14_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_11_gram15_run0 : Option (Grid 12) := box30373_11_gram15_run0Rows.map Grid.ofRows
private theorem box30373_11_gram15_run0_eq : (box30373_11_gram14_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_11_gram15_run0 := by decide +kernel

private theorem box30373_11_gram15_run : box30373_11_gram14_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_11_gram15_run0 :=
  box30373_11_gram15_run0_eq

def box30373_11_gram15 : Tree 12 := .close 1 0x2150
private theorem box30373_11_gram15_checked : box30373_11_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram15_run (by decide +kernel)

private def box30373_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram14_right.bind (run row30373Orientation.signs 8 0x32857180807370538210708580532150))).map Grid.toRows)
private def box30373_11_gram16_run0 : Option (Grid 12) := box30373_11_gram16_run0Rows.map Grid.ofRows
private theorem box30373_11_gram16_run0_eq : (box30373_11_gram14_right.bind (run row30373Orientation.signs 8 0x32857180807370538210708580532150)) = box30373_11_gram16_run0 := by decide +kernel

private theorem box30373_11_gram16_run : box30373_11_gram14_right.bind (run row30373Orientation.signs 8 0x32857180807370538210708580532150) = box30373_11_gram16_run0 :=
  box30373_11_gram16_run0_eq

private def box30373_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram16_run0 0 0 0 9 (146647805616409) false).map Grid.toRows)
private def box30373_11_gram16_left : Option (Grid 12) := box30373_11_gram16_leftRows.map Grid.ofRows
private theorem box30373_11_gram16_left_eq : splitChild? row30373Orientation.signs box30373_11_gram16_run0 0 0 0 9 (146647805616409) false = box30373_11_gram16_left := by decide +kernel

private def box30373_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram16_run0 0 0 0 9 (146647805616409) true).map Grid.toRows)
private def box30373_11_gram16_right : Option (Grid 12) := box30373_11_gram16_rightRows.map Grid.ofRows
private theorem box30373_11_gram16_right_eq : splitChild? row30373Orientation.signs box30373_11_gram16_run0 0 0 0 9 (146647805616409) true = box30373_11_gram16_right := by decide +kernel

private def box30373_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram16_left.bind (run row30373Orientation.signs 2 0x91809870))).map Grid.toRows)
private def box30373_11_gram17_run0 : Option (Grid 12) := box30373_11_gram17_run0Rows.map Grid.ofRows
private theorem box30373_11_gram17_run0_eq : (box30373_11_gram16_left.bind (run row30373Orientation.signs 2 0x91809870)) = box30373_11_gram17_run0 := by decide +kernel

private theorem box30373_11_gram17_run : box30373_11_gram16_left.bind (run row30373Orientation.signs 2 0x91809870) = box30373_11_gram17_run0 :=
  box30373_11_gram17_run0_eq

private def box30373_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram17_run0 0 0 0 5 (83801927720839) false).map Grid.toRows)
private def box30373_11_gram17_left : Option (Grid 12) := box30373_11_gram17_leftRows.map Grid.ofRows
private theorem box30373_11_gram17_left_eq : splitChild? row30373Orientation.signs box30373_11_gram17_run0 0 0 0 5 (83801927720839) false = box30373_11_gram17_left := by decide +kernel

private def box30373_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram17_run0 0 0 0 5 (83801927720839) true).map Grid.toRows)
private def box30373_11_gram17_right : Option (Grid 12) := box30373_11_gram17_rightRows.map Grid.ofRows
private theorem box30373_11_gram17_right_eq : splitChild? row30373Orientation.signs box30373_11_gram17_run0 0 0 0 5 (83801927720839) true = box30373_11_gram17_right := by decide +kernel

private def box30373_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram17_left.bind (run row30373Orientation.signs 10 0x3210327531507230312070533190915021509530))).map Grid.toRows)
private def box30373_11_gram18_run0 : Option (Grid 12) := box30373_11_gram18_run0Rows.map Grid.ofRows
private theorem box30373_11_gram18_run0_eq : (box30373_11_gram17_left.bind (run row30373Orientation.signs 10 0x3210327531507230312070533190915021509530)) = box30373_11_gram18_run0 := by decide +kernel

private theorem box30373_11_gram18_run : box30373_11_gram17_left.bind (run row30373Orientation.signs 10 0x3210327531507230312070533190915021509530) = box30373_11_gram18_run0 :=
  box30373_11_gram18_run0_eq

def box30373_11_gram18 : Tree 12 := .close 10 0x3210327531507230312070533190915021509530
private theorem box30373_11_gram18_checked : box30373_11_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram18_run (by decide +kernel)

private def box30373_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram17_right.bind (run row30373Orientation.signs 32 0xa2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072ba80a2b6a081ba80a194a983a972a372a072a2b6ba80a072a2b6ba8092b7b297b0977285a0849783985382539532849084509230913032107153a081405184905490718081503150807398537053405154903190915021509530))).map Grid.toRows)
private def box30373_11_gram19_run0 : Option (Grid 12) := box30373_11_gram19_run0Rows.map Grid.ofRows
private theorem box30373_11_gram19_run0_eq : (box30373_11_gram17_right.bind (run row30373Orientation.signs 32 0xa2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072ba80a2b6a081ba80a194a983a972a372a072a2b6ba80a072a2b6ba8092b7b297b0977285a0849783985382539532849084509230913032107153a081405184905490718081503150807398537053405154903190915021509530)) = box30373_11_gram19_run0 := by decide +kernel

private def box30373_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram19_run0.bind (run row30373Orientation.signs 32 0xa2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072ba80a2b6a081ba80a194a983a972a372a072a2b6ba80a072a2b6))).map Grid.toRows)
private def box30373_11_gram19_run32 : Option (Grid 12) := box30373_11_gram19_run32Rows.map Grid.ofRows
private theorem box30373_11_gram19_run32_eq : (box30373_11_gram19_run0.bind (run row30373Orientation.signs 32 0xa2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072ba80a2b6a081ba80a194a983a972a372a072a2b6ba80a072a2b6)) = box30373_11_gram19_run32 := by decide +kernel

private def box30373_11_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram19_run32.bind (run row30373Orientation.signs 7 0xa2b6a194a983a972a372a072a081))).map Grid.toRows)
private def box30373_11_gram19_run64 : Option (Grid 12) := box30373_11_gram19_run64Rows.map Grid.ofRows
private theorem box30373_11_gram19_run64_eq : (box30373_11_gram19_run32.bind (run row30373Orientation.signs 7 0xa2b6a194a983a972a372a072a081)) = box30373_11_gram19_run64 := by decide +kernel

private theorem box30373_11_gram19_run : box30373_11_gram17_right.bind (run row30373Orientation.signs 71 0xa2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072ba80a2b6a081ba80a194a983a972a372a072a2b6ba80a072a2b6ba8092b7b297b0977285a0849783985382539532849084509230913032107153a081405184905490718081503150807398537053405154903190915021509530) = box30373_11_gram19_run64 :=
  run_from_eq row30373Orientation.signs 32 39 0xa2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072ba80a2b6a081ba80a194a983a972a372a072a2b6ba80a072a2b6ba8092b7b297b0977285a0849783985382539532849084509230913032107153a081405184905490718081503150807398537053405154903190915021509530 box30373_11_gram19_run0_eq (run_from_eq row30373Orientation.signs 32 7 0xa2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072ba80a2b6a081ba80a194a983a972a372a072a2b6ba80a072a2b6 box30373_11_gram19_run32_eq (box30373_11_gram19_run64_eq))

private def box30373_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram19_run64 0 0 0 9 (136385587548859) false).map Grid.toRows)
private def box30373_11_gram19_left : Option (Grid 12) := box30373_11_gram19_leftRows.map Grid.ofRows
private theorem box30373_11_gram19_left_eq : splitChild? row30373Orientation.signs box30373_11_gram19_run64 0 0 0 9 (136385587548859) false = box30373_11_gram19_left := by decide +kernel

private def box30373_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram19_run64 0 0 0 9 (136385587548859) true).map Grid.toRows)
private def box30373_11_gram19_right : Option (Grid 12) := box30373_11_gram19_rightRows.map Grid.ofRows
private theorem box30373_11_gram19_right_eq : splitChild? row30373Orientation.signs box30373_11_gram19_run64 0 0 0 9 (136385587548859) true = box30373_11_gram19_right := by decide +kernel

private def box30373_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram19_left.bind (run row30373Orientation.signs 32 0x9074409374a243a2a37242514051542042a721a7a2b6b2a6a19471a2a972ba62a271ba80a970a870b297b097a2b6a194a972a072ba62a081ba80b780a97092b7b297b097a2b6a194a972a072a0817490ba80b780a97092b7b297b097a2b6a194a98397839853a972a372a0729532a081425140515490ba809230))).map Grid.toRows)
private def box30373_11_gram20_run0 : Option (Grid 12) := box30373_11_gram20_run0Rows.map Grid.ofRows
private theorem box30373_11_gram20_run0_eq : (box30373_11_gram19_left.bind (run row30373Orientation.signs 32 0x9074409374a243a2a37242514051542042a721a7a2b6b2a6a19471a2a972ba62a271ba80a970a870b297b097a2b6a194a972a072ba62a081ba80b780a97092b7b297b097a2b6a194a972a072a0817490ba80b780a97092b7b297b097a2b6a194a98397839853a972a372a0729532a081425140515490ba809230)) = box30373_11_gram20_run0 := by decide +kernel

private def box30373_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram20_run0.bind (run row30373Orientation.signs 29 0x9074409374a243a2a37242514051542042a721a7a2b6b2a6a19471a2a972ba62a271ba80a970a870b297b097a2b6a194a972a072ba62a081ba80))).map Grid.toRows)
private def box30373_11_gram20_run32 : Option (Grid 12) := box30373_11_gram20_run32Rows.map Grid.ofRows
private theorem box30373_11_gram20_run32_eq : (box30373_11_gram20_run0.bind (run row30373Orientation.signs 29 0x9074409374a243a2a37242514051542042a721a7a2b6b2a6a19471a2a972ba62a271ba80a970a870b297b097a2b6a194a972a072ba62a081ba80)) = box30373_11_gram20_run32 := by decide +kernel

private theorem box30373_11_gram20_run : box30373_11_gram19_left.bind (run row30373Orientation.signs 61 0x9074409374a243a2a37242514051542042a721a7a2b6b2a6a19471a2a972ba62a271ba80a970a870b297b097a2b6a194a972a072ba62a081ba80b780a97092b7b297b097a2b6a194a972a072a0817490ba80b780a97092b7b297b097a2b6a194a98397839853a972a372a0729532a081425140515490ba809230) = box30373_11_gram20_run32 :=
  run_from_eq row30373Orientation.signs 32 29 0x9074409374a243a2a37242514051542042a721a7a2b6b2a6a19471a2a972ba62a271ba80a970a870b297b097a2b6a194a972a072ba62a081ba80b780a97092b7b297b097a2b6a194a972a072a0817490ba80b780a97092b7b297b097a2b6a194a98397839853a972a372a0729532a081425140515490ba809230 box30373_11_gram20_run0_eq (box30373_11_gram20_run32_eq)

def box30373_11_gram20 : Tree 12 := .close 61 0x9074409374a243a2a37242514051542042a721a7a2b6b2a6a19471a2a972ba62a271ba80a970a870b297b097a2b6a194a972a072ba62a081ba80b780a97092b7b297b097a2b6a194a972a072a0817490ba80b780a97092b7b297b097a2b6a194a98397839853a972a372a0729532a081425140515490ba809230
private theorem box30373_11_gram20_checked : box30373_11_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram20_run (by decide +kernel)

private def box30373_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram19_right.bind (run row30373Orientation.signs 32 0xb2a6a271ba80a180a870b297b097a19471a2a972a072a942a081a2b6a194a972ba80b7807180a9708150b097a2b68093978398539253a072a08142515490ba809530))).map Grid.toRows)
private def box30373_11_gram21_run0 : Option (Grid 12) := box30373_11_gram21_run0Rows.map Grid.ofRows
private theorem box30373_11_gram21_run0_eq : (box30373_11_gram19_right.bind (run row30373Orientation.signs 32 0xb2a6a271ba80a180a870b297b097a19471a2a972a072a942a081a2b6a194a972ba80b7807180a9708150b097a2b68093978398539253a072a08142515490ba809530)) = box30373_11_gram21_run0 := by decide +kernel

private def box30373_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram21_run0.bind (run row30373Orientation.signs 1 0xb2a6))).map Grid.toRows)
private def box30373_11_gram21_run32 : Option (Grid 12) := box30373_11_gram21_run32Rows.map Grid.ofRows
private theorem box30373_11_gram21_run32_eq : (box30373_11_gram21_run0.bind (run row30373Orientation.signs 1 0xb2a6)) = box30373_11_gram21_run32 := by decide +kernel

private theorem box30373_11_gram21_run : box30373_11_gram19_right.bind (run row30373Orientation.signs 33 0xb2a6a271ba80a180a870b297b097a19471a2a972a072a942a081a2b6a194a972ba80b7807180a9708150b097a2b68093978398539253a072a08142515490ba809530) = box30373_11_gram21_run32 :=
  run_from_eq row30373Orientation.signs 32 1 0xb2a6a271ba80a180a870b297b097a19471a2a972a072a942a081a2b6a194a972ba80b7807180a9708150b097a2b68093978398539253a072a08142515490ba809530 box30373_11_gram21_run0_eq (box30373_11_gram21_run32_eq)

def box30373_11_gram21 : Tree 12 := .close 33 0xb2a6a271ba80a180a870b297b097a19471a2a972a072a942a081a2b6a194a972ba80b7807180a9708150b097a2b68093978398539253a072a08142515490ba809530
private theorem box30373_11_gram21_checked : box30373_11_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram21_run (by decide +kernel)

def box30373_11_gram19 : Tree 12 := .split 71 0xa2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072ba80a2b6a081ba80a194a983a972a372a072a2b6ba80a072a2b6ba8092b7b297b0977285a0849783985382539532849084509230913032107153a081405184905490718081503150807398537053405154903190915021509530 0 9 (136385587548859) box30373_11_gram20 box30373_11_gram21
private theorem box30373_11_gram19_checked : box30373_11_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram19_run box30373_11_gram19_left_eq box30373_11_gram19_right_eq box30373_11_gram20_checked box30373_11_gram21_checked

def box30373_11_gram17 : Tree 12 := .split 2 0x91809870 0 5 (83801927720839) box30373_11_gram18 box30373_11_gram19
private theorem box30373_11_gram17_checked : box30373_11_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram17_run box30373_11_gram17_left_eq box30373_11_gram17_right_eq box30373_11_gram18_checked box30373_11_gram19_checked

private def box30373_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram16_right.bind (run row30373Orientation.signs 6 0x918098539172925095309210))).map Grid.toRows)
private def box30373_11_gram22_run0 : Option (Grid 12) := box30373_11_gram22_run0Rows.map Grid.ofRows
private theorem box30373_11_gram22_run0_eq : (box30373_11_gram16_right.bind (run row30373Orientation.signs 6 0x918098539172925095309210)) = box30373_11_gram22_run0 := by decide +kernel

private theorem box30373_11_gram22_run : box30373_11_gram16_right.bind (run row30373Orientation.signs 6 0x918098539172925095309210) = box30373_11_gram22_run0 :=
  box30373_11_gram22_run0_eq

private def box30373_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram22_run0 0 0 0 5 (83801927720839) false).map Grid.toRows)
private def box30373_11_gram22_left : Option (Grid 12) := box30373_11_gram22_leftRows.map Grid.ofRows
private theorem box30373_11_gram22_left_eq : splitChild? row30373Orientation.signs box30373_11_gram22_run0 0 0 0 5 (83801927720839) false = box30373_11_gram22_left := by decide +kernel

private def box30373_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram22_run0 0 0 0 5 (83801927720839) true).map Grid.toRows)
private def box30373_11_gram22_right : Option (Grid 12) := box30373_11_gram22_rightRows.map Grid.ofRows
private theorem box30373_11_gram22_right_eq : splitChild? row30373Orientation.signs box30373_11_gram22_run0 0 0 0 5 (83801927720839) true = box30373_11_gram22_right := by decide +kernel

private def box30373_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram22_left.bind (run row30373Orientation.signs 9 0x321032753150723070533190915021509530))).map Grid.toRows)
private def box30373_11_gram23_run0 : Option (Grid 12) := box30373_11_gram23_run0Rows.map Grid.ofRows
private theorem box30373_11_gram23_run0_eq : (box30373_11_gram22_left.bind (run row30373Orientation.signs 9 0x321032753150723070533190915021509530)) = box30373_11_gram23_run0 := by decide +kernel

private theorem box30373_11_gram23_run : box30373_11_gram22_left.bind (run row30373Orientation.signs 9 0x321032753150723070533190915021509530) = box30373_11_gram23_run0 :=
  box30373_11_gram23_run0_eq

def box30373_11_gram23 : Tree 12 := .close 9 0x321032753150723070533190915021509530
private theorem box30373_11_gram23_checked : box30373_11_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram23_run (by decide +kernel)

private def box30373_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram22_right.bind (run row30373Orientation.signs 32 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b78042a7a2b6a194a9837492a972a372a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a084a983a972a372a072ba80b780718084508150b097a2b6a084809397839853a0728490ba80b780845095109210b097a2b67285a08482534091a0818490ba80b7808450815091303210b297b09772858093978398538253a072a081423184904390b78032508150315095109210b0978093978398539253705342514051549031903280985082509150215095309510))).map Grid.toRows)
private def box30373_11_gram24_run0 : Option (Grid 12) := box30373_11_gram24_run0Rows.map Grid.ofRows
private theorem box30373_11_gram24_run0_eq : (box30373_11_gram22_right.bind (run row30373Orientation.signs 32 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b78042a7a2b6a194a9837492a972a372a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a084a983a972a372a072ba80b780718084508150b097a2b6a084809397839853a0728490ba80b780845095109210b097a2b67285a08482534091a0818490ba80b7808450815091303210b297b09772858093978398538253a072a081423184904390b78032508150315095109210b0978093978398539253705342514051549031903280985082509150215095309510)) = box30373_11_gram24_run0 := by decide +kernel

private def box30373_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram24_run0.bind (run row30373Orientation.signs 32 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b78042a7a2b6a194a9837492a972a372a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a084a983a972a372a072ba80b780718084508150b097a2b6a084809397839853a0728490ba80b780845095109210b097a2b67285a08482534091a0818490ba80b7808450815091303210b297b0977285))).map Grid.toRows)
private def box30373_11_gram24_run32 : Option (Grid 12) := box30373_11_gram24_run32Rows.map Grid.ofRows
private theorem box30373_11_gram24_run32_eq : (box30373_11_gram24_run0.bind (run row30373Orientation.signs 32 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b78042a7a2b6a194a9837492a972a372a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a084a983a972a372a072ba80b780718084508150b097a2b6a084809397839853a0728490ba80b780845095109210b097a2b67285a08482534091a0818490ba80b7808450815091303210b297b0977285)) = box30373_11_gram24_run32 := by decide +kernel

private def box30373_11_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram24_run32.bind (run row30373Orientation.signs 32 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b78042a7a2b6a194a9837492a972a372a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a084a983a972a372a072ba80b7807180))).map Grid.toRows)
private def box30373_11_gram24_run64 : Option (Grid 12) := box30373_11_gram24_run64Rows.map Grid.ofRows
private theorem box30373_11_gram24_run64_eq : (box30373_11_gram24_run32.bind (run row30373Orientation.signs 32 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b78042a7a2b6a194a9837492a972a372a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a084a983a972a372a072ba80b7807180)) = box30373_11_gram24_run64 := by decide +kernel

private def box30373_11_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram24_run64.bind (run row30373Orientation.signs 32 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942))).map Grid.toRows)
private def box30373_11_gram24_run96 : Option (Grid 12) := box30373_11_gram24_run96Rows.map Grid.ofRows
private theorem box30373_11_gram24_run96_eq : (box30373_11_gram24_run64.bind (run row30373Orientation.signs 32 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942)) = box30373_11_gram24_run96 := by decide +kernel

private def box30373_11_gram24_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram24_run96.bind (run row30373Orientation.signs 14 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6))).map Grid.toRows)
private def box30373_11_gram24_run128 : Option (Grid 12) := box30373_11_gram24_run128Rows.map Grid.ofRows
private theorem box30373_11_gram24_run128_eq : (box30373_11_gram24_run96.bind (run row30373Orientation.signs 14 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6)) = box30373_11_gram24_run128 := by decide +kernel

private theorem box30373_11_gram24_run : box30373_11_gram22_right.bind (run row30373Orientation.signs 142 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b78042a7a2b6a194a9837492a972a372a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a084a983a972a372a072ba80b780718084508150b097a2b6a084809397839853a0728490ba80b780845095109210b097a2b67285a08482534091a0818490ba80b7808450815091303210b297b09772858093978398538253a072a081423184904390b78032508150315095109210b0978093978398539253705342514051549031903280985082509150215095309510) = box30373_11_gram24_run128 :=
  run_from_eq row30373Orientation.signs 32 110 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b78042a7a2b6a194a9837492a972a372a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a084a983a972a372a072ba80b780718084508150b097a2b6a084809397839853a0728490ba80b780845095109210b097a2b67285a08482534091a0818490ba80b7808450815091303210b297b09772858093978398538253a072a081423184904390b78032508150315095109210b0978093978398539253705342514051549031903280985082509150215095309510 box30373_11_gram24_run0_eq (run_from_eq row30373Orientation.signs 32 78 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b78042a7a2b6a194a9837492a972a372a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a084a983a972a372a072ba80b780718084508150b097a2b6a084809397839853a0728490ba80b780845095109210b097a2b67285a08482534091a0818490ba80b7808450815091303210b297b0977285 box30373_11_gram24_run32_eq (run_from_eq row30373Orientation.signs 32 46 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b78042a7a2b6a194a9837492a972a372a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a084a983a972a372a072ba80b7807180 box30373_11_gram24_run64_eq (run_from_eq row30373Orientation.signs 32 14 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942 box30373_11_gram24_run96_eq (box30373_11_gram24_run128_eq))))

def box30373_11_gram24 : Tree 12 := .close 142 0xa43232a1a27142314321a180a870a3203120321042a721a7a2b6b2a6a194a98371a27492a372a072ba62a081a271a941ba80a180a87042a7b297a2b6a194a9837492a372a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b78042a7a2b6a194a9837492a972a372a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a084a983a972a372a072ba80b780718084508150b097a2b6a084809397839853a0728490ba80b780845095109210b097a2b67285a08482534091a0818490ba80b7808450815091303210b297b09772858093978398538253a072a081423184904390b78032508150315095109210b0978093978398539253705342514051549031903280985082509150215095309510
private theorem box30373_11_gram24_checked : box30373_11_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram24_run (by decide +kernel)

def box30373_11_gram22 : Tree 12 := .split 6 0x918098539172925095309210 0 5 (83801927720839) box30373_11_gram23 box30373_11_gram24
private theorem box30373_11_gram22_checked : box30373_11_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram22_run box30373_11_gram22_left_eq box30373_11_gram22_right_eq box30373_11_gram23_checked box30373_11_gram24_checked

def box30373_11_gram16 : Tree 12 := .split 8 0x32857180807370538210708580532150 0 9 (146647805616409) box30373_11_gram17 box30373_11_gram22
private theorem box30373_11_gram16_checked : box30373_11_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram16_run box30373_11_gram16_left_eq box30373_11_gram16_right_eq box30373_11_gram17_checked box30373_11_gram22_checked

def box30373_11_gram14 : Tree 12 := .split 0 0x0 0 5 (64366608615592) box30373_11_gram15 box30373_11_gram16
private theorem box30373_11_gram14_checked : box30373_11_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram14_run box30373_11_gram14_left_eq box30373_11_gram14_right_eq box30373_11_gram15_checked box30373_11_gram16_checked

private theorem box30373_11_gram25_run : box30373_11_gram13_right.bind (run row30373Orientation.signs 0 0x0) = box30373_11_gram13_right :=
  run_from_zero row30373Orientation.signs 0 box30373_11_gram13_right

private def box30373_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram13_right 0 0 0 5 (64366608615592) false).map Grid.toRows)
private def box30373_11_gram25_left : Option (Grid 12) := box30373_11_gram25_leftRows.map Grid.ofRows
private theorem box30373_11_gram25_left_eq : splitChild? row30373Orientation.signs box30373_11_gram13_right 0 0 0 5 (64366608615592) false = box30373_11_gram25_left := by decide +kernel

private def box30373_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram13_right 0 0 0 5 (64366608615592) true).map Grid.toRows)
private def box30373_11_gram25_right : Option (Grid 12) := box30373_11_gram25_rightRows.map Grid.ofRows
private theorem box30373_11_gram25_right_eq : splitChild? row30373Orientation.signs box30373_11_gram13_right 0 0 0 5 (64366608615592) true = box30373_11_gram25_right := by decide +kernel

private def box30373_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram25_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_11_gram26_run0 : Option (Grid 12) := box30373_11_gram26_run0Rows.map Grid.ofRows
private theorem box30373_11_gram26_run0_eq : (box30373_11_gram25_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_11_gram26_run0 := by decide +kernel

private theorem box30373_11_gram26_run : box30373_11_gram25_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_11_gram26_run0 :=
  box30373_11_gram26_run0_eq

def box30373_11_gram26 : Tree 12 := .close 1 0x2150
private theorem box30373_11_gram26_checked : box30373_11_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram26_run (by decide +kernel)

private def box30373_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram25_right.bind (run row30373Orientation.signs 7 0x3180807370537085985380539530))).map Grid.toRows)
private def box30373_11_gram27_run0 : Option (Grid 12) := box30373_11_gram27_run0Rows.map Grid.ofRows
private theorem box30373_11_gram27_run0_eq : (box30373_11_gram25_right.bind (run row30373Orientation.signs 7 0x3180807370537085985380539530)) = box30373_11_gram27_run0 := by decide +kernel

private theorem box30373_11_gram27_run : box30373_11_gram25_right.bind (run row30373Orientation.signs 7 0x3180807370537085985380539530) = box30373_11_gram27_run0 :=
  box30373_11_gram27_run0_eq

private def box30373_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram27_run0 0 0 0 9 (187696677886607) false).map Grid.toRows)
private def box30373_11_gram27_left : Option (Grid 12) := box30373_11_gram27_leftRows.map Grid.ofRows
private theorem box30373_11_gram27_left_eq : splitChild? row30373Orientation.signs box30373_11_gram27_run0 0 0 0 9 (187696677886607) false = box30373_11_gram27_left := by decide +kernel

private def box30373_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram27_run0 0 0 0 9 (187696677886607) true).map Grid.toRows)
private def box30373_11_gram27_right : Option (Grid 12) := box30373_11_gram27_rightRows.map Grid.ofRows
private theorem box30373_11_gram27_right_eq : splitChild? row30373Orientation.signs box30373_11_gram27_run0 0 0 0 9 (187696677886607) true = box30373_11_gram27_right := by decide +kernel

private def box30373_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram27_left.bind (run row30373Orientation.signs 2 0x91809130))).map Grid.toRows)
private def box30373_11_gram28_run0 : Option (Grid 12) := box30373_11_gram28_run0Rows.map Grid.ofRows
private theorem box30373_11_gram28_run0_eq : (box30373_11_gram27_left.bind (run row30373Orientation.signs 2 0x91809130)) = box30373_11_gram28_run0 := by decide +kernel

private theorem box30373_11_gram28_run : box30373_11_gram27_left.bind (run row30373Orientation.signs 2 0x91809130) = box30373_11_gram28_run0 :=
  box30373_11_gram28_run0_eq

private def box30373_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram28_run0 0 0 0 5 (83801927720839) false).map Grid.toRows)
private def box30373_11_gram28_left : Option (Grid 12) := box30373_11_gram28_leftRows.map Grid.ofRows
private theorem box30373_11_gram28_left_eq : splitChild? row30373Orientation.signs box30373_11_gram28_run0 0 0 0 5 (83801927720839) false = box30373_11_gram28_left := by decide +kernel

private def box30373_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram28_run0 0 0 0 5 (83801927720839) true).map Grid.toRows)
private def box30373_11_gram28_right : Option (Grid 12) := box30373_11_gram28_rightRows.map Grid.ofRows
private theorem box30373_11_gram28_right_eq : splitChild? row30373Orientation.signs box30373_11_gram28_run0 0 0 0 5 (83801927720839) true = box30373_11_gram28_right := by decide +kernel

private def box30373_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram28_left.bind (run row30373Orientation.signs 4 0x9051915095309510))).map Grid.toRows)
private def box30373_11_gram29_run0 : Option (Grid 12) := box30373_11_gram29_run0Rows.map Grid.ofRows
private theorem box30373_11_gram29_run0_eq : (box30373_11_gram28_left.bind (run row30373Orientation.signs 4 0x9051915095309510)) = box30373_11_gram29_run0 := by decide +kernel

private theorem box30373_11_gram29_run : box30373_11_gram28_left.bind (run row30373Orientation.signs 4 0x9051915095309510) = box30373_11_gram29_run0 :=
  box30373_11_gram29_run0_eq

def box30373_11_gram29 : Tree 12 := .close 4 0x9051915095309510
private theorem box30373_11_gram29_checked : box30373_11_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram29_run (by decide +kernel)

private def box30373_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram28_right.bind (run row30373Orientation.signs 4 0x9051915095309510))).map Grid.toRows)
private def box30373_11_gram30_run0 : Option (Grid 12) := box30373_11_gram30_run0Rows.map Grid.ofRows
private theorem box30373_11_gram30_run0_eq : (box30373_11_gram28_right.bind (run row30373Orientation.signs 4 0x9051915095309510)) = box30373_11_gram30_run0 := by decide +kernel

private theorem box30373_11_gram30_run : box30373_11_gram28_right.bind (run row30373Orientation.signs 4 0x9051915095309510) = box30373_11_gram30_run0 :=
  box30373_11_gram30_run0_eq

def box30373_11_gram30 : Tree 12 := .close 4 0x9051915095309510
private theorem box30373_11_gram30_checked : box30373_11_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram30_run (by decide +kernel)

def box30373_11_gram28 : Tree 12 := .split 2 0x91809130 0 5 (83801927720839) box30373_11_gram29 box30373_11_gram30
private theorem box30373_11_gram28_checked : box30373_11_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram28_run box30373_11_gram28_left_eq box30373_11_gram28_right_eq box30373_11_gram29_checked box30373_11_gram30_checked

private def box30373_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram27_right.bind (run row30373Orientation.signs 7 0x9530951050939053951095309130))).map Grid.toRows)
private def box30373_11_gram31_run0 : Option (Grid 12) := box30373_11_gram31_run0Rows.map Grid.ofRows
private theorem box30373_11_gram31_run0_eq : (box30373_11_gram27_right.bind (run row30373Orientation.signs 7 0x9530951050939053951095309130)) = box30373_11_gram31_run0 := by decide +kernel

private theorem box30373_11_gram31_run : box30373_11_gram27_right.bind (run row30373Orientation.signs 7 0x9530951050939053951095309130) = box30373_11_gram31_run0 :=
  box30373_11_gram31_run0_eq

def box30373_11_gram31 : Tree 12 := .close 7 0x9530951050939053951095309130
private theorem box30373_11_gram31_checked : box30373_11_gram31.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram31_run (by decide +kernel)

def box30373_11_gram27 : Tree 12 := .split 7 0x3180807370537085985380539530 0 9 (187696677886607) box30373_11_gram28 box30373_11_gram31
private theorem box30373_11_gram27_checked : box30373_11_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram27_run box30373_11_gram27_left_eq box30373_11_gram27_right_eq box30373_11_gram28_checked box30373_11_gram31_checked

def box30373_11_gram25 : Tree 12 := .split 0 0x0 0 5 (64366608615592) box30373_11_gram26 box30373_11_gram27
private theorem box30373_11_gram25_checked : box30373_11_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram25_run box30373_11_gram25_left_eq box30373_11_gram25_right_eq box30373_11_gram26_checked box30373_11_gram27_checked

def box30373_11_gram13 : Tree 12 := .split 0 0x0 0 9 (167172241751508) box30373_11_gram14 box30373_11_gram25
theorem box30373_11_gram13_checked : box30373_11_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram13_run box30373_11_gram13_left_eq box30373_11_gram13_right_eq box30373_11_gram14_checked box30373_11_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
