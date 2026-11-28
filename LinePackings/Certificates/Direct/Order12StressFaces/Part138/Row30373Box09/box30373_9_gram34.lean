module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box09.Bounds

/-! # Gram checks for row 30373 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram24_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_9_gram34_run0 : Option (Grid 12) := box30373_9_gram34_run0Rows.map Grid.ofRows
private theorem box30373_9_gram34_run0_eq : (box30373_9_gram24_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_9_gram34_run0 := by decide +kernel

private theorem box30373_9_gram34_run : box30373_9_gram24_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_9_gram34_run0 :=
  box30373_9_gram34_run0_eq

private def box30373_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram34_run0 0 0 0 5 (138957876023300) false).map Grid.toRows)
private def box30373_9_gram34_left : Option (Grid 12) := box30373_9_gram34_leftRows.map Grid.ofRows
private theorem box30373_9_gram34_left_eq : splitChild? row30373Orientation.signs box30373_9_gram34_run0 0 0 0 5 (138957876023300) false = box30373_9_gram34_left := by decide +kernel

private def box30373_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram34_run0 0 0 0 5 (138957876023300) true).map Grid.toRows)
private def box30373_9_gram34_right : Option (Grid 12) := box30373_9_gram34_rightRows.map Grid.ofRows
private theorem box30373_9_gram34_right_eq : splitChild? row30373Orientation.signs box30373_9_gram34_run0 0 0 0 5 (138957876023300) true = box30373_9_gram34_right := by decide +kernel

private def box30373_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram34_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_9_gram35_run0 : Option (Grid 12) := box30373_9_gram35_run0Rows.map Grid.ofRows
private theorem box30373_9_gram35_run0_eq : (box30373_9_gram34_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_9_gram35_run0 := by decide +kernel

private theorem box30373_9_gram35_run : box30373_9_gram34_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_9_gram35_run0 :=
  box30373_9_gram35_run0_eq

private def box30373_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram35_run0 0 0 0 9 (186600462667589) false).map Grid.toRows)
private def box30373_9_gram35_left : Option (Grid 12) := box30373_9_gram35_leftRows.map Grid.ofRows
private theorem box30373_9_gram35_left_eq : splitChild? row30373Orientation.signs box30373_9_gram35_run0 0 0 0 9 (186600462667589) false = box30373_9_gram35_left := by decide +kernel

private def box30373_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram35_run0 0 0 0 9 (186600462667589) true).map Grid.toRows)
private def box30373_9_gram35_right : Option (Grid 12) := box30373_9_gram35_rightRows.map Grid.ofRows
private theorem box30373_9_gram35_right_eq : splitChild? row30373Orientation.signs box30373_9_gram35_run0 0 0 0 9 (186600462667589) true = box30373_9_gram35_right := by decide +kernel

private def box30373_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram35_left.bind (run row30373Orientation.signs 3 0x809398709210))).map Grid.toRows)
private def box30373_9_gram36_run0 : Option (Grid 12) := box30373_9_gram36_run0Rows.map Grid.ofRows
private theorem box30373_9_gram36_run0_eq : (box30373_9_gram35_left.bind (run row30373Orientation.signs 3 0x809398709210)) = box30373_9_gram36_run0 := by decide +kernel

private theorem box30373_9_gram36_run : box30373_9_gram35_left.bind (run row30373Orientation.signs 3 0x809398709210) = box30373_9_gram36_run0 :=
  box30373_9_gram36_run0_eq

private def box30373_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram36_run0 0 0 0 5 (121287025409118) false).map Grid.toRows)
private def box30373_9_gram36_left : Option (Grid 12) := box30373_9_gram36_leftRows.map Grid.ofRows
private theorem box30373_9_gram36_left_eq : splitChild? row30373Orientation.signs box30373_9_gram36_run0 0 0 0 5 (121287025409118) false = box30373_9_gram36_left := by decide +kernel

private def box30373_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram36_run0 0 0 0 5 (121287025409118) true).map Grid.toRows)
private def box30373_9_gram36_right : Option (Grid 12) := box30373_9_gram36_rightRows.map Grid.ofRows
private theorem box30373_9_gram36_right_eq : splitChild? row30373Orientation.signs box30373_9_gram36_run0 0 0 0 5 (121287025409118) true = box30373_9_gram36_right := by decide +kernel

private def box30373_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram36_left.bind (run row30373Orientation.signs 32 0x74a27492921042a7a2b64231ba80913074b9b097a0724391a081b431b780b1803150b197b097a2b67285a194a9838253a37231524390ba80b7803250b398b297b0979783985370534091a0813190b7803280825091508150951092108210b397b0977085a19497839853805391529250215095309510))).map Grid.toRows)
private def box30373_9_gram37_run0 : Option (Grid 12) := box30373_9_gram37_run0Rows.map Grid.ofRows
private theorem box30373_9_gram37_run0_eq : (box30373_9_gram36_left.bind (run row30373Orientation.signs 32 0x74a27492921042a7a2b64231ba80913074b9b097a0724391a081b431b780b1803150b197b097a2b67285a194a9838253a37231524390ba80b7803250b398b297b0979783985370534091a0813190b7803280825091508150951092108210b397b0977085a19497839853805391529250215095309510)) = box30373_9_gram37_run0 := by decide +kernel

private def box30373_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram37_run0.bind (run row30373Orientation.signs 27 0x74a27492921042a7a2b64231ba80913074b9b097a0724391a081b431b780b1803150b197b097a2b67285a194a9838253a37231524390))).map Grid.toRows)
private def box30373_9_gram37_run32 : Option (Grid 12) := box30373_9_gram37_run32Rows.map Grid.ofRows
private theorem box30373_9_gram37_run32_eq : (box30373_9_gram37_run0.bind (run row30373Orientation.signs 27 0x74a27492921042a7a2b64231ba80913074b9b097a0724391a081b431b780b1803150b197b097a2b67285a194a9838253a37231524390)) = box30373_9_gram37_run32 := by decide +kernel

private theorem box30373_9_gram37_run : box30373_9_gram36_left.bind (run row30373Orientation.signs 59 0x74a27492921042a7a2b64231ba80913074b9b097a0724391a081b431b780b1803150b197b097a2b67285a194a9838253a37231524390ba80b7803250b398b297b0979783985370534091a0813190b7803280825091508150951092108210b397b0977085a19497839853805391529250215095309510) = box30373_9_gram37_run32 :=
  run_from_eq row30373Orientation.signs 32 27 0x74a27492921042a7a2b64231ba80913074b9b097a0724391a081b431b780b1803150b197b097a2b67285a194a9838253a37231524390ba80b7803250b398b297b0979783985370534091a0813190b7803280825091508150951092108210b397b0977085a19497839853805391529250215095309510 box30373_9_gram37_run0_eq (box30373_9_gram37_run32_eq)

def box30373_9_gram37 : Tree 12 := .close 59 0x74a27492921042a7a2b64231ba80913074b9b097a0724391a081b431b780b1803150b197b097a2b67285a194a9838253a37231524390ba80b7803250b398b297b0979783985370534091a0813190b7803280825091508150951092108210b397b0977085a19497839853805391529250215095309510
private theorem box30373_9_gram37_checked : box30373_9_gram37.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram37_run (by decide +kernel)

private def box30373_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram36_right.bind (run row30373Orientation.signs 15 0xa081b780b097a19497839853915095109172927071209210821070532150))).map Grid.toRows)
private def box30373_9_gram38_run0 : Option (Grid 12) := box30373_9_gram38_run0Rows.map Grid.ofRows
private theorem box30373_9_gram38_run0_eq : (box30373_9_gram36_right.bind (run row30373Orientation.signs 15 0xa081b780b097a19497839853915095109172927071209210821070532150)) = box30373_9_gram38_run0 := by decide +kernel

private theorem box30373_9_gram38_run : box30373_9_gram36_right.bind (run row30373Orientation.signs 15 0xa081b780b097a19497839853915095109172927071209210821070532150) = box30373_9_gram38_run0 :=
  box30373_9_gram38_run0_eq

private def box30373_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram38_run0 0 0 0 9 (176159572897463) false).map Grid.toRows)
private def box30373_9_gram38_left : Option (Grid 12) := box30373_9_gram38_leftRows.map Grid.ofRows
private theorem box30373_9_gram38_left_eq : splitChild? row30373Orientation.signs box30373_9_gram38_run0 0 0 0 9 (176159572897463) false = box30373_9_gram38_left := by decide +kernel

private def box30373_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram38_run0 0 0 0 9 (176159572897463) true).map Grid.toRows)
private def box30373_9_gram38_right : Option (Grid 12) := box30373_9_gram38_rightRows.map Grid.ofRows
private theorem box30373_9_gram38_right_eq : splitChild? row30373Orientation.signs box30373_9_gram38_run0 0 0 0 9 (176159572897463) true = box30373_9_gram38_right := by decide +kernel

private def box30373_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram38_left.bind (run row30373Orientation.signs 32 0x521021a7a2b6b2a67285a194a972a172ba6282a1a281a180ba70a970b097a2b6a194a972a072a081ba80b780a97092b7b297b097a2b6a194a972a072a081ba80b780b097a2b67285a194a081ba80b7807180a970825071208210b297b097a097a1948093709397839853a970915095109210))).map Grid.toRows)
private def box30373_9_gram39_run0 : Option (Grid 12) := box30373_9_gram39_run0Rows.map Grid.ofRows
private theorem box30373_9_gram39_run0_eq : (box30373_9_gram38_left.bind (run row30373Orientation.signs 32 0x521021a7a2b6b2a67285a194a972a172ba6282a1a281a180ba70a970b097a2b6a194a972a072a081ba80b780a97092b7b297b097a2b6a194a972a072a081ba80b780b097a2b67285a194a081ba80b7807180a970825071208210b297b097a097a1948093709397839853a970915095109210)) = box30373_9_gram39_run0 := by decide +kernel

private def box30373_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram39_run0.bind (run row30373Orientation.signs 25 0x521021a7a2b6b2a67285a194a972a172ba6282a1a281a180ba70a970b097a2b6a194a972a072a081ba80b780a97092b7b297))).map Grid.toRows)
private def box30373_9_gram39_run32 : Option (Grid 12) := box30373_9_gram39_run32Rows.map Grid.ofRows
private theorem box30373_9_gram39_run32_eq : (box30373_9_gram39_run0.bind (run row30373Orientation.signs 25 0x521021a7a2b6b2a67285a194a972a172ba6282a1a281a180ba70a970b097a2b6a194a972a072a081ba80b780a97092b7b297)) = box30373_9_gram39_run32 := by decide +kernel

private theorem box30373_9_gram39_run : box30373_9_gram38_left.bind (run row30373Orientation.signs 57 0x521021a7a2b6b2a67285a194a972a172ba6282a1a281a180ba70a970b097a2b6a194a972a072a081ba80b780a97092b7b297b097a2b6a194a972a072a081ba80b780b097a2b67285a194a081ba80b7807180a970825071208210b297b097a097a1948093709397839853a970915095109210) = box30373_9_gram39_run32 :=
  run_from_eq row30373Orientation.signs 32 25 0x521021a7a2b6b2a67285a194a972a172ba6282a1a281a180ba70a970b097a2b6a194a972a072a081ba80b780a97092b7b297b097a2b6a194a972a072a081ba80b780b097a2b67285a194a081ba80b7807180a970825071208210b297b097a097a1948093709397839853a970915095109210 box30373_9_gram39_run0_eq (box30373_9_gram39_run32_eq)

def box30373_9_gram39 : Tree 12 := .close 57 0x521021a7a2b6b2a67285a194a972a172ba6282a1a281a180ba70a970b097a2b6a194a972a072a081ba80b780a97092b7b297b097a2b6a194a972a072a081ba80b780b097a2b67285a194a081ba80b7807180a970825071208210b297b097a097a1948093709397839853a970915095109210
private theorem box30373_9_gram39_checked : box30373_9_gram39.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram39_run (by decide +kernel)

private def box30373_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram38_right.bind (run row30373Orientation.signs 32 0x71a2a172a281a120712021a8a2b6b2a67285a194a972a072ba6282a1a281a081ba80a180b297b097a2b67285a194a972a072a081ba80b7808270a2b67285a194a972a072ba808270a2b6a072ba80b097a2b67285a072a081ba80b7808270b097a2b67285a194a072a081ba80b780a9708270b097a2b67285a194a081ba80b7807180a970827092108210b297b097a0977285a194809397839853a9708270915095109210))).map Grid.toRows)
private def box30373_9_gram40_run0 : Option (Grid 12) := box30373_9_gram40_run0Rows.map Grid.ofRows
private theorem box30373_9_gram40_run0_eq : (box30373_9_gram38_right.bind (run row30373Orientation.signs 32 0x71a2a172a281a120712021a8a2b6b2a67285a194a972a072ba6282a1a281a081ba80a180b297b097a2b67285a194a972a072a081ba80b7808270a2b67285a194a972a072ba808270a2b6a072ba80b097a2b67285a072a081ba80b7808270b097a2b67285a194a072a081ba80b780a9708270b097a2b67285a194a081ba80b7807180a970827092108210b297b097a0977285a194809397839853a9708270915095109210)) = box30373_9_gram40_run0 := by decide +kernel

private def box30373_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram40_run0.bind (run row30373Orientation.signs 32 0x71a2a172a281a120712021a8a2b6b2a67285a194a972a072ba6282a1a281a081ba80a180b297b097a2b67285a194a972a072a081ba80b7808270a2b67285a194a972a072ba808270a2b6a072ba80b097a2b67285a072a081ba80b7808270b097a2b67285))).map Grid.toRows)
private def box30373_9_gram40_run32 : Option (Grid 12) := box30373_9_gram40_run32Rows.map Grid.ofRows
private theorem box30373_9_gram40_run32_eq : (box30373_9_gram40_run0.bind (run row30373Orientation.signs 32 0x71a2a172a281a120712021a8a2b6b2a67285a194a972a072ba6282a1a281a081ba80a180b297b097a2b67285a194a972a072a081ba80b7808270a2b67285a194a972a072ba808270a2b6a072ba80b097a2b67285a072a081ba80b7808270b097a2b67285)) = box30373_9_gram40_run32 := by decide +kernel

private def box30373_9_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram40_run32.bind (run row30373Orientation.signs 18 0x71a2a172a281a120712021a8a2b6b2a67285a194a972a072ba6282a1a281a081ba80a180))).map Grid.toRows)
private def box30373_9_gram40_run64 : Option (Grid 12) := box30373_9_gram40_run64Rows.map Grid.ofRows
private theorem box30373_9_gram40_run64_eq : (box30373_9_gram40_run32.bind (run row30373Orientation.signs 18 0x71a2a172a281a120712021a8a2b6b2a67285a194a972a072ba6282a1a281a081ba80a180)) = box30373_9_gram40_run64 := by decide +kernel

private theorem box30373_9_gram40_run : box30373_9_gram38_right.bind (run row30373Orientation.signs 82 0x71a2a172a281a120712021a8a2b6b2a67285a194a972a072ba6282a1a281a081ba80a180b297b097a2b67285a194a972a072a081ba80b7808270a2b67285a194a972a072ba808270a2b6a072ba80b097a2b67285a072a081ba80b7808270b097a2b67285a194a072a081ba80b780a9708270b097a2b67285a194a081ba80b7807180a970827092108210b297b097a0977285a194809397839853a9708270915095109210) = box30373_9_gram40_run64 :=
  run_from_eq row30373Orientation.signs 32 50 0x71a2a172a281a120712021a8a2b6b2a67285a194a972a072ba6282a1a281a081ba80a180b297b097a2b67285a194a972a072a081ba80b7808270a2b67285a194a972a072ba808270a2b6a072ba80b097a2b67285a072a081ba80b7808270b097a2b67285a194a072a081ba80b780a9708270b097a2b67285a194a081ba80b7807180a970827092108210b297b097a0977285a194809397839853a9708270915095109210 box30373_9_gram40_run0_eq (run_from_eq row30373Orientation.signs 32 18 0x71a2a172a281a120712021a8a2b6b2a67285a194a972a072ba6282a1a281a081ba80a180b297b097a2b67285a194a972a072a081ba80b7808270a2b67285a194a972a072ba808270a2b6a072ba80b097a2b67285a072a081ba80b7808270b097a2b67285 box30373_9_gram40_run32_eq (box30373_9_gram40_run64_eq))

def box30373_9_gram40 : Tree 12 := .close 82 0x71a2a172a281a120712021a8a2b6b2a67285a194a972a072ba6282a1a281a081ba80a180b297b097a2b67285a194a972a072a081ba80b7808270a2b67285a194a972a072ba808270a2b6a072ba80b097a2b67285a072a081ba80b7808270b097a2b67285a194a072a081ba80b780a9708270b097a2b67285a194a081ba80b7807180a970827092108210b297b097a0977285a194809397839853a9708270915095109210
private theorem box30373_9_gram40_checked : box30373_9_gram40.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box30373_9_gram40_run (by decide +kernel)

def box30373_9_gram38 : Tree 12 := .split 15 0xa081b780b097a19497839853915095109172927071209210821070532150 0 9 (176159572897463) box30373_9_gram39 box30373_9_gram40
private theorem box30373_9_gram38_checked : box30373_9_gram38.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram38_run box30373_9_gram38_left_eq box30373_9_gram38_right_eq box30373_9_gram39_checked box30373_9_gram40_checked

def box30373_9_gram36 : Tree 12 := .split 3 0x809398709210 0 5 (121287025409118) box30373_9_gram37 box30373_9_gram38
private theorem box30373_9_gram36_checked : box30373_9_gram36.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box30373_9_gram36_run box30373_9_gram36_left_eq box30373_9_gram36_right_eq box30373_9_gram37_checked box30373_9_gram38_checked

private theorem box30373_9_gram41_run : box30373_9_gram35_right.bind (run row30373Orientation.signs 0 0x0) = box30373_9_gram35_right :=
  run_from_zero row30373Orientation.signs 0 box30373_9_gram35_right

private def box30373_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram35_right 0 0 0 5 (121287025409118) false).map Grid.toRows)
private def box30373_9_gram41_left : Option (Grid 12) := box30373_9_gram41_leftRows.map Grid.ofRows
private theorem box30373_9_gram41_left_eq : splitChild? row30373Orientation.signs box30373_9_gram35_right 0 0 0 5 (121287025409118) false = box30373_9_gram41_left := by decide +kernel

private def box30373_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram35_right 0 0 0 5 (121287025409118) true).map Grid.toRows)
private def box30373_9_gram41_right : Option (Grid 12) := box30373_9_gram41_rightRows.map Grid.ofRows
private theorem box30373_9_gram41_right_eq : splitChild? row30373Orientation.signs box30373_9_gram35_right 0 0 0 5 (121287025409118) true = box30373_9_gram41_right := by decide +kernel

private def box30373_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram41_left.bind (run row30373Orientation.signs 16 0x5091905191509530913095109583917271803180987098309210708580532150))).map Grid.toRows)
private def box30373_9_gram42_run0 : Option (Grid 12) := box30373_9_gram42_run0Rows.map Grid.ofRows
private theorem box30373_9_gram42_run0_eq : (box30373_9_gram41_left.bind (run row30373Orientation.signs 16 0x5091905191509530913095109583917271803180987098309210708580532150)) = box30373_9_gram42_run0 := by decide +kernel

private theorem box30373_9_gram42_run : box30373_9_gram41_left.bind (run row30373Orientation.signs 16 0x5091905191509530913095109583917271803180987098309210708580532150) = box30373_9_gram42_run0 :=
  box30373_9_gram42_run0_eq

def box30373_9_gram42 : Tree 12 := .close 16 0x5091905191509530913095109583917271803180987098309210708580532150
private theorem box30373_9_gram42_checked : box30373_9_gram42.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram42_run (by decide +kernel)

private def box30373_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram41_right.bind (run row30373Orientation.signs 11 0x91729210958391729870927071209210705340512150))).map Grid.toRows)
private def box30373_9_gram43_run0 : Option (Grid 12) := box30373_9_gram43_run0Rows.map Grid.ofRows
private theorem box30373_9_gram43_run0_eq : (box30373_9_gram41_right.bind (run row30373Orientation.signs 11 0x91729210958391729870927071209210705340512150)) = box30373_9_gram43_run0 := by decide +kernel

private theorem box30373_9_gram43_run : box30373_9_gram41_right.bind (run row30373Orientation.signs 11 0x91729210958391729870927071209210705340512150) = box30373_9_gram43_run0 :=
  box30373_9_gram43_run0_eq

private def box30373_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram43_run0 0 0 0 9 (197041352437715) false).map Grid.toRows)
private def box30373_9_gram43_left : Option (Grid 12) := box30373_9_gram43_leftRows.map Grid.ofRows
private theorem box30373_9_gram43_left_eq : splitChild? row30373Orientation.signs box30373_9_gram43_run0 0 0 0 9 (197041352437715) false = box30373_9_gram43_left := by decide +kernel

private def box30373_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram43_run0 0 0 0 9 (197041352437715) true).map Grid.toRows)
private def box30373_9_gram43_right : Option (Grid 12) := box30373_9_gram43_rightRows.map Grid.ofRows
private theorem box30373_9_gram43_right_eq : splitChild? row30373Orientation.signs box30373_9_gram43_run0 0 0 0 9 (197041352437715) true = box30373_9_gram43_right := by decide +kernel

private def box30373_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram43_left.bind (run row30373Orientation.signs 24 0xa972b780b097b780b097a2b6ba80b780b297b097b780b097b780a0819210b097a097a194809397839853a97291509510))).map Grid.toRows)
private def box30373_9_gram44_run0 : Option (Grid 12) := box30373_9_gram44_run0Rows.map Grid.ofRows
private theorem box30373_9_gram44_run0_eq : (box30373_9_gram43_left.bind (run row30373Orientation.signs 24 0xa972b780b097b780b097a2b6ba80b780b297b097b780b097b780a0819210b097a097a194809397839853a97291509510)) = box30373_9_gram44_run0 := by decide +kernel

private theorem box30373_9_gram44_run : box30373_9_gram43_left.bind (run row30373Orientation.signs 24 0xa972b780b097b780b097a2b6ba80b780b297b097b780b097b780a0819210b097a097a194809397839853a97291509510) = box30373_9_gram44_run0 :=
  box30373_9_gram44_run0_eq

private def box30373_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram44_run0 0 0 0 5 (130122450716209) false).map Grid.toRows)
private def box30373_9_gram44_left : Option (Grid 12) := box30373_9_gram44_leftRows.map Grid.ofRows
private theorem box30373_9_gram44_left_eq : splitChild? row30373Orientation.signs box30373_9_gram44_run0 0 0 0 5 (130122450716209) false = box30373_9_gram44_left := by decide +kernel

private def box30373_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram44_run0 0 0 0 5 (130122450716209) true).map Grid.toRows)
private def box30373_9_gram44_right : Option (Grid 12) := box30373_9_gram44_rightRows.map Grid.ofRows
private theorem box30373_9_gram44_right_eq : splitChild? row30373Orientation.signs box30373_9_gram44_run0 0 0 0 5 (130122450716209) true = box30373_9_gram44_right := by decide +kernel

private def box30373_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram44_left.bind (run row30373Orientation.signs 32 0xa87282a172a1a281a821a120712021a8a2b6b2a67285a194a182a972a07282a1a281a081ba70a120b297a2b6a194a972a072a081ba80ba70b097a2b6a194a182a972a072a081ba80b780a2b6a194a972a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a972a072a081ba80b780b097a2b67285a194a972a081ba80b78092108210b097a097a194809397839853915021509510))).map Grid.toRows)
private def box30373_9_gram45_run0 : Option (Grid 12) := box30373_9_gram45_run0Rows.map Grid.ofRows
private theorem box30373_9_gram45_run0_eq : (box30373_9_gram44_left.bind (run row30373Orientation.signs 32 0xa87282a172a1a281a821a120712021a8a2b6b2a67285a194a182a972a07282a1a281a081ba70a120b297a2b6a194a972a072a081ba80ba70b097a2b6a194a182a972a072a081ba80b780a2b6a194a972a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a972a072a081ba80b780b097a2b67285a194a972a081ba80b78092108210b097a097a194809397839853915021509510)) = box30373_9_gram45_run0 := by decide +kernel

private def box30373_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram45_run0.bind (run row30373Orientation.signs 32 0xa87282a172a1a281a821a120712021a8a2b6b2a67285a194a182a972a07282a1a281a081ba70a120b297a2b6a194a972a072a081ba80ba70b097a2b6a194a182a972a072a081ba80b780a2b6a194a972a072a081ba80b097a2b6a194))).map Grid.toRows)
private def box30373_9_gram45_run32 : Option (Grid 12) := box30373_9_gram45_run32Rows.map Grid.ofRows
private theorem box30373_9_gram45_run32_eq : (box30373_9_gram45_run0.bind (run row30373Orientation.signs 32 0xa87282a172a1a281a821a120712021a8a2b6b2a67285a194a182a972a07282a1a281a081ba70a120b297a2b6a194a972a072a081ba80ba70b097a2b6a194a182a972a072a081ba80b780a2b6a194a972a072a081ba80b097a2b6a194)) = box30373_9_gram45_run32 := by decide +kernel

private def box30373_9_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram45_run32.bind (run row30373Orientation.signs 14 0xa87282a172a1a281a821a120712021a8a2b6b2a67285a194a182a972))).map Grid.toRows)
private def box30373_9_gram45_run64 : Option (Grid 12) := box30373_9_gram45_run64Rows.map Grid.ofRows
private theorem box30373_9_gram45_run64_eq : (box30373_9_gram45_run32.bind (run row30373Orientation.signs 14 0xa87282a172a1a281a821a120712021a8a2b6b2a67285a194a182a972)) = box30373_9_gram45_run64 := by decide +kernel

private theorem box30373_9_gram45_run : box30373_9_gram44_left.bind (run row30373Orientation.signs 78 0xa87282a172a1a281a821a120712021a8a2b6b2a67285a194a182a972a07282a1a281a081ba70a120b297a2b6a194a972a072a081ba80ba70b097a2b6a194a182a972a072a081ba80b780a2b6a194a972a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a972a072a081ba80b780b097a2b67285a194a972a081ba80b78092108210b097a097a194809397839853915021509510) = box30373_9_gram45_run64 :=
  run_from_eq row30373Orientation.signs 32 46 0xa87282a172a1a281a821a120712021a8a2b6b2a67285a194a182a972a07282a1a281a081ba70a120b297a2b6a194a972a072a081ba80ba70b097a2b6a194a182a972a072a081ba80b780a2b6a194a972a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a972a072a081ba80b780b097a2b67285a194a972a081ba80b78092108210b097a097a194809397839853915021509510 box30373_9_gram45_run0_eq (run_from_eq row30373Orientation.signs 32 14 0xa87282a172a1a281a821a120712021a8a2b6b2a67285a194a182a972a07282a1a281a081ba70a120b297a2b6a194a972a072a081ba80ba70b097a2b6a194a182a972a072a081ba80b780a2b6a194a972a072a081ba80b097a2b6a194 box30373_9_gram45_run32_eq (box30373_9_gram45_run64_eq))

def box30373_9_gram45 : Tree 12 := .close 78 0xa87282a172a1a281a821a120712021a8a2b6b2a67285a194a182a972a07282a1a281a081ba70a120b297a2b6a194a972a072a081ba80ba70b097a2b6a194a182a972a072a081ba80b780a2b6a194a972a072a081ba80b097a2b6a194a972a072a081ba80b780b097a2b6a194a972a072a081ba80b780b097a2b67285a194a972a081ba80b78092108210b097a097a194809397839853915021509510
private theorem box30373_9_gram45_checked : box30373_9_gram45.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram45_run (by decide +kernel)

private def box30373_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram44_right.bind (run row30373Orientation.signs 32 0x21a7a2b6a194a182a972ba70b097a2b6728582537153a072a081ba80b780ba707120312092108210b097a097a19497839853725381538053705332509150315021509510))).map Grid.toRows)
private def box30373_9_gram46_run0 : Option (Grid 12) := box30373_9_gram46_run0Rows.map Grid.ofRows
private theorem box30373_9_gram46_run0_eq : (box30373_9_gram44_right.bind (run row30373Orientation.signs 32 0x21a7a2b6a194a182a972ba70b097a2b6728582537153a072a081ba80b780ba707120312092108210b097a097a19497839853725381538053705332509150315021509510)) = box30373_9_gram46_run0 := by decide +kernel

private def box30373_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram46_run0.bind (run row30373Orientation.signs 2 0x21a7a2b6))).map Grid.toRows)
private def box30373_9_gram46_run32 : Option (Grid 12) := box30373_9_gram46_run32Rows.map Grid.ofRows
private theorem box30373_9_gram46_run32_eq : (box30373_9_gram46_run0.bind (run row30373Orientation.signs 2 0x21a7a2b6)) = box30373_9_gram46_run32 := by decide +kernel

private theorem box30373_9_gram46_run : box30373_9_gram44_right.bind (run row30373Orientation.signs 34 0x21a7a2b6a194a182a972ba70b097a2b6728582537153a072a081ba80b780ba707120312092108210b097a097a19497839853725381538053705332509150315021509510) = box30373_9_gram46_run32 :=
  run_from_eq row30373Orientation.signs 32 2 0x21a7a2b6a194a182a972ba70b097a2b6728582537153a072a081ba80b780ba707120312092108210b097a097a19497839853725381538053705332509150315021509510 box30373_9_gram46_run0_eq (box30373_9_gram46_run32_eq)

def box30373_9_gram46 : Tree 12 := .close 34 0x21a7a2b6a194a182a972ba70b097a2b6728582537153a072a081ba80b780ba707120312092108210b097a097a19497839853725381538053705332509150315021509510
private theorem box30373_9_gram46_checked : box30373_9_gram46.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box30373_9_gram46_run (by decide +kernel)

def box30373_9_gram44 : Tree 12 := .split 24 0xa972b780b097b780b097a2b6ba80b780b297b097b780b097b780a0819210b097a097a194809397839853a97291509510 0 5 (130122450716209) box30373_9_gram45 box30373_9_gram46
private theorem box30373_9_gram44_checked : box30373_9_gram44.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box30373_9_gram44_run box30373_9_gram44_left_eq box30373_9_gram44_right_eq box30373_9_gram45_checked box30373_9_gram46_checked

private def box30373_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram43_right.bind (run row30373Orientation.signs 12 0xa081b7809210b097a1949150917295109210a97291729210))).map Grid.toRows)
private def box30373_9_gram47_run0 : Option (Grid 12) := box30373_9_gram47_run0Rows.map Grid.ofRows
private theorem box30373_9_gram47_run0_eq : (box30373_9_gram43_right.bind (run row30373Orientation.signs 12 0xa081b7809210b097a1949150917295109210a97291729210)) = box30373_9_gram47_run0 := by decide +kernel

private theorem box30373_9_gram47_run : box30373_9_gram43_right.bind (run row30373Orientation.signs 12 0xa081b7809210b097a1949150917295109210a97291729210) = box30373_9_gram47_run0 :=
  box30373_9_gram47_run0_eq

private def box30373_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram47_run0 0 0 0 5 (130122450716209) false).map Grid.toRows)
private def box30373_9_gram47_left : Option (Grid 12) := box30373_9_gram47_leftRows.map Grid.ofRows
private theorem box30373_9_gram47_left_eq : splitChild? row30373Orientation.signs box30373_9_gram47_run0 0 0 0 5 (130122450716209) false = box30373_9_gram47_left := by decide +kernel

private def box30373_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram47_run0 0 0 0 5 (130122450716209) true).map Grid.toRows)
private def box30373_9_gram47_right : Option (Grid 12) := box30373_9_gram47_rightRows.map Grid.ofRows
private theorem box30373_9_gram47_right_eq : splitChild? row30373Orientation.signs box30373_9_gram47_run0 0 0 0 5 (130122450716209) true = box30373_9_gram47_right := by decide +kernel

private def box30373_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram47_left.bind (run row30373Orientation.signs 26 0xb780b097a972b780b09740934390b780b0974093a081439071203120921082104210a19480934093978398533250915021509510))).map Grid.toRows)
private def box30373_9_gram48_run0 : Option (Grid 12) := box30373_9_gram48_run0Rows.map Grid.ofRows
private theorem box30373_9_gram48_run0_eq : (box30373_9_gram47_left.bind (run row30373Orientation.signs 26 0xb780b097a972b780b09740934390b780b0974093a081439071203120921082104210a19480934093978398533250915021509510)) = box30373_9_gram48_run0 := by decide +kernel

private theorem box30373_9_gram48_run : box30373_9_gram47_left.bind (run row30373Orientation.signs 26 0xb780b097a972b780b09740934390b780b0974093a081439071203120921082104210a19480934093978398533250915021509510) = box30373_9_gram48_run0 :=
  box30373_9_gram48_run0_eq

private def box30373_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram48_run0 0 0 0 9 (202261797322778) false).map Grid.toRows)
private def box30373_9_gram48_left : Option (Grid 12) := box30373_9_gram48_leftRows.map Grid.ofRows
private theorem box30373_9_gram48_left_eq : splitChild? row30373Orientation.signs box30373_9_gram48_run0 0 0 0 9 (202261797322778) false = box30373_9_gram48_left := by decide +kernel

private def box30373_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram48_run0 0 0 0 9 (202261797322778) true).map Grid.toRows)
private def box30373_9_gram48_right : Option (Grid 12) := box30373_9_gram48_rightRows.map Grid.ofRows
private theorem box30373_9_gram48_right_eq : splitChild? row30373Orientation.signs box30373_9_gram48_run0 0 0 0 9 (202261797322778) true = box30373_9_gram48_right := by decide +kernel

private def box30373_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram48_left.bind (run row30373Orientation.signs 32 0xa19595a491a4a194a974a574a954a57374a2a592a972a172a942a28154314231a321a12074b9a2b64395a194a972a072ba80b480ba7084b9b097a2b64095728584534392b472a08154314231ba80b780ba7084105410921082103210b297b097a09772958175a1948093709340939783985371538492749243924231439071903190915095109210))).map Grid.toRows)
private def box30373_9_gram49_run0 : Option (Grid 12) := box30373_9_gram49_run0Rows.map Grid.ofRows
private theorem box30373_9_gram49_run0_eq : (box30373_9_gram48_left.bind (run row30373Orientation.signs 32 0xa19595a491a4a194a974a574a954a57374a2a592a972a172a942a28154314231a321a12074b9a2b64395a194a972a072ba80b480ba7084b9b097a2b64095728584534392b472a08154314231ba80b780ba7084105410921082103210b297b097a09772958175a1948093709340939783985371538492749243924231439071903190915095109210)) = box30373_9_gram49_run0 := by decide +kernel

private def box30373_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram49_run0.bind (run row30373Orientation.signs 32 0xa19595a491a4a194a974a574a954a57374a2a592a972a172a942a28154314231a321a12074b9a2b64395a194a972a072ba80b480ba7084b9b097a2b64095728584534392b472a081))).map Grid.toRows)
private def box30373_9_gram49_run32 : Option (Grid 12) := box30373_9_gram49_run32Rows.map Grid.ofRows
private theorem box30373_9_gram49_run32_eq : (box30373_9_gram49_run0.bind (run row30373Orientation.signs 32 0xa19595a491a4a194a974a574a954a57374a2a592a972a172a942a28154314231a321a12074b9a2b64395a194a972a072ba80b480ba7084b9b097a2b64095728584534392b472a081)) = box30373_9_gram49_run32 := by decide +kernel

private def box30373_9_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram49_run32.bind (run row30373Orientation.signs 4 0xa19595a491a4a194))).map Grid.toRows)
private def box30373_9_gram49_run64 : Option (Grid 12) := box30373_9_gram49_run64Rows.map Grid.ofRows
private theorem box30373_9_gram49_run64_eq : (box30373_9_gram49_run32.bind (run row30373Orientation.signs 4 0xa19595a491a4a194)) = box30373_9_gram49_run64 := by decide +kernel

private theorem box30373_9_gram49_run : box30373_9_gram48_left.bind (run row30373Orientation.signs 68 0xa19595a491a4a194a974a574a954a57374a2a592a972a172a942a28154314231a321a12074b9a2b64395a194a972a072ba80b480ba7084b9b097a2b64095728584534392b472a08154314231ba80b780ba7084105410921082103210b297b097a09772958175a1948093709340939783985371538492749243924231439071903190915095109210) = box30373_9_gram49_run64 :=
  run_from_eq row30373Orientation.signs 32 36 0xa19595a491a4a194a974a574a954a57374a2a592a972a172a942a28154314231a321a12074b9a2b64395a194a972a072ba80b480ba7084b9b097a2b64095728584534392b472a08154314231ba80b780ba7084105410921082103210b297b097a09772958175a1948093709340939783985371538492749243924231439071903190915095109210 box30373_9_gram49_run0_eq (run_from_eq row30373Orientation.signs 32 4 0xa19595a491a4a194a974a574a954a57374a2a592a972a172a942a28154314231a321a12074b9a2b64395a194a972a072ba80b480ba7084b9b097a2b64095728584534392b472a081 box30373_9_gram49_run32_eq (box30373_9_gram49_run64_eq))

def box30373_9_gram49 : Tree 12 := .close 68 0xa19595a491a4a194a974a574a954a57374a2a592a972a172a942a28154314231a321a12074b9a2b64395a194a972a072ba80b480ba7084b9b097a2b64095728584534392b472a08154314231ba80b780ba7084105410921082103210b297b097a09772958175a1948093709340939783985371538492749243924231439071903190915095109210
private theorem box30373_9_gram49_checked : box30373_9_gram49.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram49_run (by decide +kernel)

private def box30373_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram48_right.bind (run row30373Orientation.signs 32 0x97a4a97474a2a972a942a2814271a12074b9a2b6a19474a27492a972a0724231ba80b780b480ba7084b9b297b097a2b6439540957285b45384534392a08154314231ba80b780ba708410541092108210b398b597b397b297b097a09772958175a194809370934093978398537153849243924231439071903190915095109210))).map Grid.toRows)
private def box30373_9_gram50_run0 : Option (Grid 12) := box30373_9_gram50_run0Rows.map Grid.ofRows
private theorem box30373_9_gram50_run0_eq : (box30373_9_gram48_right.bind (run row30373Orientation.signs 32 0x97a4a97474a2a972a942a2814271a12074b9a2b6a19474a27492a972a0724231ba80b780b480ba7084b9b297b097a2b6439540957285b45384534392a08154314231ba80b780ba708410541092108210b398b597b397b297b097a09772958175a194809370934093978398537153849243924231439071903190915095109210)) = box30373_9_gram50_run0 := by decide +kernel

private def box30373_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram50_run0.bind (run row30373Orientation.signs 32 0x97a4a97474a2a972a942a2814271a12074b9a2b6a19474a27492a972a0724231ba80b780b480ba7084b9b297b097a2b6439540957285b45384534392a0815431))).map Grid.toRows)
private def box30373_9_gram50_run32 : Option (Grid 12) := box30373_9_gram50_run32Rows.map Grid.ofRows
private theorem box30373_9_gram50_run32_eq : (box30373_9_gram50_run0.bind (run row30373Orientation.signs 32 0x97a4a97474a2a972a942a2814271a12074b9a2b6a19474a27492a972a0724231ba80b780b480ba7084b9b297b097a2b6439540957285b45384534392a0815431)) = box30373_9_gram50_run32 := by decide +kernel

private theorem box30373_9_gram50_run : box30373_9_gram48_right.bind (run row30373Orientation.signs 64 0x97a4a97474a2a972a942a2814271a12074b9a2b6a19474a27492a972a0724231ba80b780b480ba7084b9b297b097a2b6439540957285b45384534392a08154314231ba80b780ba708410541092108210b398b597b397b297b097a09772958175a194809370934093978398537153849243924231439071903190915095109210) = box30373_9_gram50_run32 :=
  run_from_eq row30373Orientation.signs 32 32 0x97a4a97474a2a972a942a2814271a12074b9a2b6a19474a27492a972a0724231ba80b780b480ba7084b9b297b097a2b6439540957285b45384534392a08154314231ba80b780ba708410541092108210b398b597b397b297b097a09772958175a194809370934093978398537153849243924231439071903190915095109210 box30373_9_gram50_run0_eq (box30373_9_gram50_run32_eq)

def box30373_9_gram50 : Tree 12 := .close 64 0x97a4a97474a2a972a942a2814271a12074b9a2b6a19474a27492a972a0724231ba80b780b480ba7084b9b297b097a2b6439540957285b45384534392a08154314231ba80b780ba708410541092108210b398b597b397b297b097a09772958175a194809370934093978398537153849243924231439071903190915095109210
private theorem box30373_9_gram50_checked : box30373_9_gram50.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box30373_9_gram50_run (by decide +kernel)

def box30373_9_gram48 : Tree 12 := .split 26 0xb780b097a972b780b09740934390b780b0974093a081439071203120921082104210a19480934093978398533250915021509510 0 9 (202261797322778) box30373_9_gram49 box30373_9_gram50
private theorem box30373_9_gram48_checked : box30373_9_gram48.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box30373_9_gram48_run box30373_9_gram48_left_eq box30373_9_gram48_right_eq box30373_9_gram49_checked box30373_9_gram50_checked

private def box30373_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram47_right.bind (run row30373Orientation.signs 32 0xba62a281ba70a870a120b297b097a2b6a194a972a072a081b780ba709210b297b097a2b672858175a19482537153a972a081ba80b78091307120312092108210b297b097a097a194809397839853725380537053325091503150215095309510))).map Grid.toRows)
private def box30373_9_gram51_run0 : Option (Grid 12) := box30373_9_gram51_run0Rows.map Grid.ofRows
private theorem box30373_9_gram51_run0_eq : (box30373_9_gram47_right.bind (run row30373Orientation.signs 32 0xba62a281ba70a870a120b297b097a2b6a194a972a072a081b780ba709210b297b097a2b672858175a19482537153a972a081ba80b78091307120312092108210b297b097a097a194809397839853725380537053325091503150215095309510)) = box30373_9_gram51_run0 := by decide +kernel

private def box30373_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram51_run0.bind (run row30373Orientation.signs 16 0xba62a281ba70a870a120b297b097a2b6a194a972a072a081b780ba709210b297))).map Grid.toRows)
private def box30373_9_gram51_run32 : Option (Grid 12) := box30373_9_gram51_run32Rows.map Grid.ofRows
private theorem box30373_9_gram51_run32_eq : (box30373_9_gram51_run0.bind (run row30373Orientation.signs 16 0xba62a281ba70a870a120b297b097a2b6a194a972a072a081b780ba709210b297)) = box30373_9_gram51_run32 := by decide +kernel

private theorem box30373_9_gram51_run : box30373_9_gram47_right.bind (run row30373Orientation.signs 48 0xba62a281ba70a870a120b297b097a2b6a194a972a072a081b780ba709210b297b097a2b672858175a19482537153a972a081ba80b78091307120312092108210b297b097a097a194809397839853725380537053325091503150215095309510) = box30373_9_gram51_run32 :=
  run_from_eq row30373Orientation.signs 32 16 0xba62a281ba70a870a120b297b097a2b6a194a972a072a081b780ba709210b297b097a2b672858175a19482537153a972a081ba80b78091307120312092108210b297b097a097a194809397839853725380537053325091503150215095309510 box30373_9_gram51_run0_eq (box30373_9_gram51_run32_eq)

def box30373_9_gram51 : Tree 12 := .close 48 0xba62a281ba70a870a120b297b097a2b6a194a972a072a081b780ba709210b297b097a2b672858175a19482537153a972a081ba80b78091307120312092108210b297b097a097a194809397839853725380537053325091503150215095309510
private theorem box30373_9_gram51_checked : box30373_9_gram51.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box30373_9_gram51_run (by decide +kernel)

def box30373_9_gram47 : Tree 12 := .split 12 0xa081b7809210b097a1949150917295109210a97291729210 0 5 (130122450716209) box30373_9_gram48 box30373_9_gram51
private theorem box30373_9_gram47_checked : box30373_9_gram47.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram47_run box30373_9_gram47_left_eq box30373_9_gram47_right_eq box30373_9_gram48_checked box30373_9_gram51_checked

def box30373_9_gram43 : Tree 12 := .split 11 0x91729210958391729870927071209210705340512150 0 9 (197041352437715) box30373_9_gram44 box30373_9_gram47
private theorem box30373_9_gram43_checked : box30373_9_gram43.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram43_run box30373_9_gram43_left_eq box30373_9_gram43_right_eq box30373_9_gram44_checked box30373_9_gram47_checked

def box30373_9_gram41 : Tree 12 := .split 0 0x0 0 5 (121287025409118) box30373_9_gram42 box30373_9_gram43
private theorem box30373_9_gram41_checked : box30373_9_gram41.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram41_run box30373_9_gram41_left_eq box30373_9_gram41_right_eq box30373_9_gram42_checked box30373_9_gram43_checked

def box30373_9_gram35 : Tree 12 := .split 1 0x2150 0 9 (186600462667589) box30373_9_gram36 box30373_9_gram41
private theorem box30373_9_gram35_checked : box30373_9_gram35.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box30373_9_gram35_run box30373_9_gram35_left_eq box30373_9_gram35_right_eq box30373_9_gram36_checked box30373_9_gram41_checked

private def box30373_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram34_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_9_gram52_run0 : Option (Grid 12) := box30373_9_gram52_run0Rows.map Grid.ofRows
private theorem box30373_9_gram52_run0_eq : (box30373_9_gram34_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_9_gram52_run0 := by decide +kernel

private theorem box30373_9_gram52_run : box30373_9_gram34_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_9_gram52_run0 :=
  box30373_9_gram52_run0_eq

def box30373_9_gram52 : Tree 12 := .close 1 0x5130
private theorem box30373_9_gram52_checked : box30373_9_gram52.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box30373_9_gram52_run (by decide +kernel)

def box30373_9_gram34 : Tree 12 := .split 1 0x9130 0 5 (138957876023300) box30373_9_gram35 box30373_9_gram52
theorem box30373_9_gram34_checked : box30373_9_gram34.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram34_run box30373_9_gram34_left_eq box30373_9_gram34_right_eq box30373_9_gram35_checked box30373_9_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
