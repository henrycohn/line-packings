module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box10.Bounds

/-! # Gram checks for row 30373 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30373_10_gram38_run : box30373_10_gram28_right.bind (run row30373Orientation.signs 0 0x0) = box30373_10_gram28_right :=
  run_from_zero row30373Orientation.signs 0 box30373_10_gram28_right

private def box30373_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram28_right 0 0 0 5 (137957681552585) false).map Grid.toRows)
private def box30373_10_gram38_left : Option (Grid 12) := box30373_10_gram38_leftRows.map Grid.ofRows
private theorem box30373_10_gram38_left_eq : splitChild? row30373Orientation.signs box30373_10_gram28_right 0 0 0 5 (137957681552585) false = box30373_10_gram38_left := by decide +kernel

private def box30373_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram28_right 0 0 0 5 (137957681552585) true).map Grid.toRows)
private def box30373_10_gram38_right : Option (Grid 12) := box30373_10_gram38_rightRows.map Grid.ofRows
private theorem box30373_10_gram38_right_eq : splitChild? row30373Orientation.signs box30373_10_gram28_right 0 0 0 5 (137957681552585) true = box30373_10_gram38_right := by decide +kernel

private def box30373_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram38_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_10_gram39_run0 : Option (Grid 12) := box30373_10_gram39_run0Rows.map Grid.ofRows
private theorem box30373_10_gram39_run0_eq : (box30373_10_gram38_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_10_gram39_run0 := by decide +kernel

private theorem box30373_10_gram39_run : box30373_10_gram38_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_10_gram39_run0 :=
  box30373_10_gram39_run0_eq

private def box30373_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram39_run0 0 0 0 9 (187147086496385) false).map Grid.toRows)
private def box30373_10_gram39_left : Option (Grid 12) := box30373_10_gram39_leftRows.map Grid.ofRows
private theorem box30373_10_gram39_left_eq : splitChild? row30373Orientation.signs box30373_10_gram39_run0 0 0 0 9 (187147086496385) false = box30373_10_gram39_left := by decide +kernel

private def box30373_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram39_run0 0 0 0 9 (187147086496385) true).map Grid.toRows)
private def box30373_10_gram39_right : Option (Grid 12) := box30373_10_gram39_rightRows.map Grid.ofRows
private theorem box30373_10_gram39_right_eq : splitChild? row30373Orientation.signs box30373_10_gram39_run0 0 0 0 9 (187147086496385) true = box30373_10_gram39_right := by decide +kernel

private def box30373_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram39_left.bind (run row30373Orientation.signs 4 0x8093958398709210))).map Grid.toRows)
private def box30373_10_gram40_run0 : Option (Grid 12) := box30373_10_gram40_run0Rows.map Grid.ofRows
private theorem box30373_10_gram40_run0_eq : (box30373_10_gram39_left.bind (run row30373Orientation.signs 4 0x8093958398709210)) = box30373_10_gram40_run0 := by decide +kernel

private theorem box30373_10_gram40_run : box30373_10_gram39_left.bind (run row30373Orientation.signs 4 0x8093958398709210) = box30373_10_gram40_run0 :=
  box30373_10_gram40_run0_eq

private def box30373_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram40_run0 0 0 0 5 (120692963312988) false).map Grid.toRows)
private def box30373_10_gram40_left : Option (Grid 12) := box30373_10_gram40_leftRows.map Grid.ofRows
private theorem box30373_10_gram40_left_eq : splitChild? row30373Orientation.signs box30373_10_gram40_run0 0 0 0 5 (120692963312988) false = box30373_10_gram40_left := by decide +kernel

private def box30373_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram40_run0 0 0 0 5 (120692963312988) true).map Grid.toRows)
private def box30373_10_gram40_right : Option (Grid 12) := box30373_10_gram40_rightRows.map Grid.ofRows
private theorem box30373_10_gram40_right_eq : splitChild? row30373Orientation.signs box30373_10_gram40_run0 0 0 0 5 (120692963312988) true = box30373_10_gram40_right := by decide +kernel

private def box30373_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram40_left.bind (run row30373Orientation.signs 32 0x4093407374a243a2a3924392a372a94242a7a2b6ba809270921074b97285a08482538492a0724091b4314231b780b1809130321084b9b197b097a2b681537153b431ba80b780b18092703150b397b297b0977285825343923152a08142314390b78032504210b398b0973285a194a983978398537053b1724091b1903190b7807180825091508150951092108210a397b297b097708597839853805391529250215095309510))).map Grid.toRows)
private def box30373_10_gram41_run0 : Option (Grid 12) := box30373_10_gram41_run0Rows.map Grid.ofRows
private theorem box30373_10_gram41_run0_eq : (box30373_10_gram40_left.bind (run row30373Orientation.signs 32 0x4093407374a243a2a3924392a372a94242a7a2b6ba809270921074b97285a08482538492a0724091b4314231b780b1809130321084b9b197b097a2b681537153b431ba80b780b18092703150b397b297b0977285825343923152a08142314390b78032504210b398b0973285a194a983978398537053b1724091b1903190b7807180825091508150951092108210a397b297b097708597839853805391529250215095309510)) = box30373_10_gram41_run0 := by decide +kernel

private def box30373_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram41_run0.bind (run row30373Orientation.signs 32 0x4093407374a243a2a3924392a372a94242a7a2b6ba809270921074b97285a08482538492a0724091b4314231b780b1809130321084b9b197b097a2b681537153b431ba80b780b18092703150b397b297b0977285825343923152a08142314390b78032504210))).map Grid.toRows)
private def box30373_10_gram41_run32 : Option (Grid 12) := box30373_10_gram41_run32Rows.map Grid.ofRows
private theorem box30373_10_gram41_run32_eq : (box30373_10_gram41_run0.bind (run row30373Orientation.signs 32 0x4093407374a243a2a3924392a372a94242a7a2b6ba809270921074b97285a08482538492a0724091b4314231b780b1809130321084b9b197b097a2b681537153b431ba80b780b18092703150b397b297b0977285825343923152a08142314390b78032504210)) = box30373_10_gram41_run32 := by decide +kernel

private def box30373_10_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram41_run32.bind (run row30373Orientation.signs 19 0x4093407374a243a2a3924392a372a94242a7a2b6ba809270921074b97285a08482538492a072))).map Grid.toRows)
private def box30373_10_gram41_run64 : Option (Grid 12) := box30373_10_gram41_run64Rows.map Grid.ofRows
private theorem box30373_10_gram41_run64_eq : (box30373_10_gram41_run32.bind (run row30373Orientation.signs 19 0x4093407374a243a2a3924392a372a94242a7a2b6ba809270921074b97285a08482538492a072)) = box30373_10_gram41_run64 := by decide +kernel

private theorem box30373_10_gram41_run : box30373_10_gram40_left.bind (run row30373Orientation.signs 83 0x4093407374a243a2a3924392a372a94242a7a2b6ba809270921074b97285a08482538492a0724091b4314231b780b1809130321084b9b197b097a2b681537153b431ba80b780b18092703150b397b297b0977285825343923152a08142314390b78032504210b398b0973285a194a983978398537053b1724091b1903190b7807180825091508150951092108210a397b297b097708597839853805391529250215095309510) = box30373_10_gram41_run64 :=
  run_from_eq row30373Orientation.signs 32 51 0x4093407374a243a2a3924392a372a94242a7a2b6ba809270921074b97285a08482538492a0724091b4314231b780b1809130321084b9b197b097a2b681537153b431ba80b780b18092703150b397b297b0977285825343923152a08142314390b78032504210b398b0973285a194a983978398537053b1724091b1903190b7807180825091508150951092108210a397b297b097708597839853805391529250215095309510 box30373_10_gram41_run0_eq (run_from_eq row30373Orientation.signs 32 19 0x4093407374a243a2a3924392a372a94242a7a2b6ba809270921074b97285a08482538492a0724091b4314231b780b1809130321084b9b197b097a2b681537153b431ba80b780b18092703150b397b297b0977285825343923152a08142314390b78032504210 box30373_10_gram41_run32_eq (box30373_10_gram41_run64_eq))

def box30373_10_gram41 : Tree 12 := .close 83 0x4093407374a243a2a3924392a372a94242a7a2b6ba809270921074b97285a08482538492a0724091b4314231b780b1809130321084b9b197b097a2b681537153b431ba80b780b18092703150b397b297b0977285825343923152a08142314390b78032504210b398b0973285a194a983978398537053b1724091b1903190b7807180825091508150951092108210a397b297b097708597839853805391529250215095309510
private theorem box30373_10_gram41_checked : box30373_10_gram41.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram41_run (by decide +kernel)

private def box30373_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram40_right.bind (run row30373Orientation.signs 16 0xa081a19497839853915095109172927082707120921097839853705321509530))).map Grid.toRows)
private def box30373_10_gram42_run0 : Option (Grid 12) := box30373_10_gram42_run0Rows.map Grid.ofRows
private theorem box30373_10_gram42_run0_eq : (box30373_10_gram40_right.bind (run row30373Orientation.signs 16 0xa081a19497839853915095109172927082707120921097839853705321509530)) = box30373_10_gram42_run0 := by decide +kernel

private theorem box30373_10_gram42_run : box30373_10_gram40_right.bind (run row30373Orientation.signs 16 0xa081a19497839853915095109172927082707120921097839853705321509530) = box30373_10_gram42_run0 :=
  box30373_10_gram42_run0_eq

private def box30373_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram42_run0 0 0 0 9 (176794790687190) false).map Grid.toRows)
private def box30373_10_gram42_left : Option (Grid 12) := box30373_10_gram42_leftRows.map Grid.ofRows
private theorem box30373_10_gram42_left_eq : splitChild? row30373Orientation.signs box30373_10_gram42_run0 0 0 0 9 (176794790687190) false = box30373_10_gram42_left := by decide +kernel

private def box30373_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram42_run0 0 0 0 9 (176794790687190) true).map Grid.toRows)
private def box30373_10_gram42_right : Option (Grid 12) := box30373_10_gram42_rightRows.map Grid.ofRows
private theorem box30373_10_gram42_right_eq : splitChild? row30373Orientation.signs box30373_10_gram42_run0 0 0 0 9 (176794790687190) true = box30373_10_gram42_right := by decide +kernel

private def box30373_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram42_left.bind (run row30373Orientation.signs 32 0xb2a6a281ba70a120b297b097a2b6a194a972a072ba80b780a97092b7a2b6a072a081ba80b297b097a2b6a194a072a081ba80b780a970b097a2b67285a194a081ba80b780a97082508210b297b097a097a1948093709397839853a970915095109210))).map Grid.toRows)
private def box30373_10_gram43_run0 : Option (Grid 12) := box30373_10_gram43_run0Rows.map Grid.ofRows
private theorem box30373_10_gram43_run0_eq : (box30373_10_gram42_left.bind (run row30373Orientation.signs 32 0xb2a6a281ba70a120b297b097a2b6a194a972a072ba80b780a97092b7a2b6a072a081ba80b297b097a2b6a194a072a081ba80b780a970b097a2b67285a194a081ba80b780a97082508210b297b097a097a1948093709397839853a970915095109210)) = box30373_10_gram43_run0 := by decide +kernel

private def box30373_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram43_run0.bind (run row30373Orientation.signs 17 0xb2a6a281ba70a120b297b097a2b6a194a972a072ba80b780a97092b7a2b6a072a081))).map Grid.toRows)
private def box30373_10_gram43_run32 : Option (Grid 12) := box30373_10_gram43_run32Rows.map Grid.ofRows
private theorem box30373_10_gram43_run32_eq : (box30373_10_gram43_run0.bind (run row30373Orientation.signs 17 0xb2a6a281ba70a120b297b097a2b6a194a972a072ba80b780a97092b7a2b6a072a081)) = box30373_10_gram43_run32 := by decide +kernel

private theorem box30373_10_gram43_run : box30373_10_gram42_left.bind (run row30373Orientation.signs 49 0xb2a6a281ba70a120b297b097a2b6a194a972a072ba80b780a97092b7a2b6a072a081ba80b297b097a2b6a194a072a081ba80b780a970b097a2b67285a194a081ba80b780a97082508210b297b097a097a1948093709397839853a970915095109210) = box30373_10_gram43_run32 :=
  run_from_eq row30373Orientation.signs 32 17 0xb2a6a281ba70a120b297b097a2b6a194a972a072ba80b780a97092b7a2b6a072a081ba80b297b097a2b6a194a072a081ba80b780a970b097a2b67285a194a081ba80b780a97082508210b297b097a097a1948093709397839853a970915095109210 box30373_10_gram43_run0_eq (box30373_10_gram43_run32_eq)

def box30373_10_gram43 : Tree 12 := .close 49 0xb2a6a281ba70a120b297b097a2b6a194a972a072ba80b780a97092b7a2b6a072a081ba80b297b097a2b6a194a072a081ba80b780a970b097a2b67285a194a081ba80b780a97082508210b297b097a097a1948093709397839853a970915095109210
private theorem box30373_10_gram43_checked : box30373_10_gram43.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram43_run (by decide +kernel)

private def box30373_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram42_right.bind (run row30373Orientation.signs 32 0xa194a972a072a2b6ba80a072b097a2b6ba80a072b780a2b6ba80a072b097a2b6ba80b780b097a072a2b6ba80b780b097a081b78071808210b297b097a097a194809397839853a970915095109210))).map Grid.toRows)
private def box30373_10_gram44_run0 : Option (Grid 12) := box30373_10_gram44_run0Rows.map Grid.ofRows
private theorem box30373_10_gram44_run0_eq : (box30373_10_gram42_right.bind (run row30373Orientation.signs 32 0xa194a972a072a2b6ba80a072b097a2b6ba80a072b780a2b6ba80a072b097a2b6ba80b780b097a072a2b6ba80b780b097a081b78071808210b297b097a097a194809397839853a970915095109210)) = box30373_10_gram44_run0 := by decide +kernel

private def box30373_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram44_run0.bind (run row30373Orientation.signs 7 0xa194a972a072a2b6ba80a072b097))).map Grid.toRows)
private def box30373_10_gram44_run32 : Option (Grid 12) := box30373_10_gram44_run32Rows.map Grid.ofRows
private theorem box30373_10_gram44_run32_eq : (box30373_10_gram44_run0.bind (run row30373Orientation.signs 7 0xa194a972a072a2b6ba80a072b097)) = box30373_10_gram44_run32 := by decide +kernel

private theorem box30373_10_gram44_run : box30373_10_gram42_right.bind (run row30373Orientation.signs 39 0xa194a972a072a2b6ba80a072b097a2b6ba80a072b780a2b6ba80a072b097a2b6ba80b780b097a072a2b6ba80b780b097a081b78071808210b297b097a097a194809397839853a970915095109210) = box30373_10_gram44_run32 :=
  run_from_eq row30373Orientation.signs 32 7 0xa194a972a072a2b6ba80a072b097a2b6ba80a072b780a2b6ba80a072b097a2b6ba80b780b097a072a2b6ba80b780b097a081b78071808210b297b097a097a194809397839853a970915095109210 box30373_10_gram44_run0_eq (box30373_10_gram44_run32_eq)

private def box30373_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram44_run32 0 0 0 5 (129325322432786) false).map Grid.toRows)
private def box30373_10_gram44_left : Option (Grid 12) := box30373_10_gram44_leftRows.map Grid.ofRows
private theorem box30373_10_gram44_left_eq : splitChild? row30373Orientation.signs box30373_10_gram44_run32 0 0 0 5 (129325322432786) false = box30373_10_gram44_left := by decide +kernel

private def box30373_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram44_run32 0 0 0 5 (129325322432786) true).map Grid.toRows)
private def box30373_10_gram44_right : Option (Grid 12) := box30373_10_gram44_rightRows.map Grid.ofRows
private theorem box30373_10_gram44_right_eq : splitChild? row30373Orientation.signs box30373_10_gram44_run32 0 0 0 5 (129325322432786) true = box30373_10_gram44_right := by decide +kernel

private def box30373_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram44_left.bind (run row30373Orientation.signs 27 0xa210a2b6a194a972a172a072a081ba80a9708150a12071209210b097a2b67285a194809397839853a081ba7082509150815021509510))).map Grid.toRows)
private def box30373_10_gram45_run0 : Option (Grid 12) := box30373_10_gram45_run0Rows.map Grid.ofRows
private theorem box30373_10_gram45_run0_eq : (box30373_10_gram44_left.bind (run row30373Orientation.signs 27 0xa210a2b6a194a972a172a072a081ba80a9708150a12071209210b097a2b67285a194809397839853a081ba7082509150815021509510)) = box30373_10_gram45_run0 := by decide +kernel

private theorem box30373_10_gram45_run : box30373_10_gram44_left.bind (run row30373Orientation.signs 27 0xa210a2b6a194a972a172a072a081ba80a9708150a12071209210b097a2b67285a194809397839853a081ba7082509150815021509510) = box30373_10_gram45_run0 :=
  box30373_10_gram45_run0_eq

def box30373_10_gram45 : Tree 12 := .close 27 0xa210a2b6a194a972a172a072a081ba80a9708150a12071209210b097a2b67285a194809397839853a081ba7082509150815021509510
private theorem box30373_10_gram45_checked : box30373_10_gram45.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram45_run (by decide +kernel)

private def box30373_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram44_right.bind (run row30373Orientation.signs 19 0xa194a972a172a28171209210821072858175a194978398538253715332509150315021509530))).map Grid.toRows)
private def box30373_10_gram46_run0 : Option (Grid 12) := box30373_10_gram46_run0Rows.map Grid.ofRows
private theorem box30373_10_gram46_run0_eq : (box30373_10_gram44_right.bind (run row30373Orientation.signs 19 0xa194a972a172a28171209210821072858175a194978398538253715332509150315021509530)) = box30373_10_gram46_run0 := by decide +kernel

private theorem box30373_10_gram46_run : box30373_10_gram44_right.bind (run row30373Orientation.signs 19 0xa194a972a172a28171209210821072858175a194978398538253715332509150315021509530) = box30373_10_gram46_run0 :=
  box30373_10_gram46_run0_eq

def box30373_10_gram46 : Tree 12 := .close 19 0xa194a972a172a28171209210821072858175a194978398538253715332509150315021509530
private theorem box30373_10_gram46_checked : box30373_10_gram46.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram46_run (by decide +kernel)

def box30373_10_gram44 : Tree 12 := .split 39 0xa194a972a072a2b6ba80a072b097a2b6ba80a072b780a2b6ba80a072b097a2b6ba80b780b097a072a2b6ba80b780b097a081b78071808210b297b097a097a194809397839853a970915095109210 0 5 (129325322432786) box30373_10_gram45 box30373_10_gram46
private theorem box30373_10_gram44_checked : box30373_10_gram44.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram44_run box30373_10_gram44_left_eq box30373_10_gram44_right_eq box30373_10_gram45_checked box30373_10_gram46_checked

def box30373_10_gram42 : Tree 12 := .split 16 0xa081a19497839853915095109172927082707120921097839853705321509530 0 9 (176794790687190) box30373_10_gram43 box30373_10_gram44
private theorem box30373_10_gram42_checked : box30373_10_gram42.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram42_run box30373_10_gram42_left_eq box30373_10_gram42_right_eq box30373_10_gram43_checked box30373_10_gram44_checked

def box30373_10_gram40 : Tree 12 := .split 4 0x8093958398709210 0 5 (120692963312988) box30373_10_gram41 box30373_10_gram42
private theorem box30373_10_gram40_checked : box30373_10_gram40.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram40_run box30373_10_gram40_left_eq box30373_10_gram40_right_eq box30373_10_gram41_checked box30373_10_gram42_checked

private def box30373_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram39_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_10_gram47_run0 : Option (Grid 12) := box30373_10_gram47_run0Rows.map Grid.ofRows
private theorem box30373_10_gram47_run0_eq : (box30373_10_gram39_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_10_gram47_run0 := by decide +kernel

private theorem box30373_10_gram47_run : box30373_10_gram39_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_10_gram47_run0 :=
  box30373_10_gram47_run0_eq

private def box30373_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram47_run0 0 0 0 5 (120692963312988) false).map Grid.toRows)
private def box30373_10_gram47_left : Option (Grid 12) := box30373_10_gram47_leftRows.map Grid.ofRows
private theorem box30373_10_gram47_left_eq : splitChild? row30373Orientation.signs box30373_10_gram47_run0 0 0 0 5 (120692963312988) false = box30373_10_gram47_left := by decide +kernel

private def box30373_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram47_run0 0 0 0 5 (120692963312988) true).map Grid.toRows)
private def box30373_10_gram47_right : Option (Grid 12) := box30373_10_gram47_rightRows.map Grid.ofRows
private theorem box30373_10_gram47_right_eq : splitChild? row30373Orientation.signs box30373_10_gram47_run0 0 0 0 5 (120692963312988) true = box30373_10_gram47_right := by decide +kernel

private def box30373_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram47_left.bind (run row30373Orientation.signs 22 0x1053315250919051319032509150953095103285958391727180987082508150983092108210708580532150))).map Grid.toRows)
private def box30373_10_gram48_run0 : Option (Grid 12) := box30373_10_gram48_run0Rows.map Grid.ofRows
private theorem box30373_10_gram48_run0_eq : (box30373_10_gram47_left.bind (run row30373Orientation.signs 22 0x1053315250919051319032509150953095103285958391727180987082508150983092108210708580532150)) = box30373_10_gram48_run0 := by decide +kernel

private theorem box30373_10_gram48_run : box30373_10_gram47_left.bind (run row30373Orientation.signs 22 0x1053315250919051319032509150953095103285958391727180987082508150983092108210708580532150) = box30373_10_gram48_run0 :=
  box30373_10_gram48_run0_eq

def box30373_10_gram48 : Tree 12 := .close 22 0x1053315250919051319032509150953095103285958391727180987082508150983092108210708580532150
private theorem box30373_10_gram48_checked : box30373_10_gram48.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram48_run (by decide +kernel)

private def box30373_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram47_right.bind (run row30373Orientation.signs 8 0x95839172987071209210705340512150))).map Grid.toRows)
private def box30373_10_gram49_run0 : Option (Grid 12) := box30373_10_gram49_run0Rows.map Grid.ofRows
private theorem box30373_10_gram49_run0_eq : (box30373_10_gram47_right.bind (run row30373Orientation.signs 8 0x95839172987071209210705340512150)) = box30373_10_gram49_run0 := by decide +kernel

private theorem box30373_10_gram49_run : box30373_10_gram47_right.bind (run row30373Orientation.signs 8 0x95839172987071209210705340512150) = box30373_10_gram49_run0 :=
  box30373_10_gram49_run0_eq

private def box30373_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram49_run0 0 0 0 9 (197499382305579) false).map Grid.toRows)
private def box30373_10_gram49_left : Option (Grid 12) := box30373_10_gram49_leftRows.map Grid.ofRows
private theorem box30373_10_gram49_left_eq : splitChild? row30373Orientation.signs box30373_10_gram49_run0 0 0 0 9 (197499382305579) false = box30373_10_gram49_left := by decide +kernel

private def box30373_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram49_run0 0 0 0 9 (197499382305579) true).map Grid.toRows)
private def box30373_10_gram49_right : Option (Grid 12) := box30373_10_gram49_rightRows.map Grid.ofRows
private theorem box30373_10_gram49_right_eq : splitChild? row30373Orientation.signs box30373_10_gram49_run0 0 0 0 9 (197499382305579) true = box30373_10_gram49_right := by decide +kernel

private def box30373_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram49_left.bind (run row30373Orientation.signs 24 0xa2b64093b2974390ba80b780b097b172a081b78082709210b297b197b097a097a1948093978398537190319091509510))).map Grid.toRows)
private def box30373_10_gram50_run0 : Option (Grid 12) := box30373_10_gram50_run0Rows.map Grid.ofRows
private theorem box30373_10_gram50_run0_eq : (box30373_10_gram49_left.bind (run row30373Orientation.signs 24 0xa2b64093b2974390ba80b780b097b172a081b78082709210b297b197b097a097a1948093978398537190319091509510)) = box30373_10_gram50_run0 := by decide +kernel

private theorem box30373_10_gram50_run : box30373_10_gram49_left.bind (run row30373Orientation.signs 24 0xa2b64093b2974390ba80b780b097b172a081b78082709210b297b197b097a097a1948093978398537190319091509510) = box30373_10_gram50_run0 :=
  box30373_10_gram50_run0_eq

private def box30373_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram50_run0 0 0 0 5 (129325322432786) false).map Grid.toRows)
private def box30373_10_gram50_left : Option (Grid 12) := box30373_10_gram50_leftRows.map Grid.ofRows
private theorem box30373_10_gram50_left_eq : splitChild? row30373Orientation.signs box30373_10_gram50_run0 0 0 0 5 (129325322432786) false = box30373_10_gram50_left := by decide +kernel

private def box30373_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram50_run0 0 0 0 5 (129325322432786) true).map Grid.toRows)
private def box30373_10_gram50_right : Option (Grid 12) := box30373_10_gram50_rightRows.map Grid.ofRows
private theorem box30373_10_gram50_right_eq : splitChild? row30373Orientation.signs box30373_10_gram50_run0 0 0 0 5 (129325322432786) true = box30373_10_gram50_right := by decide +kernel

private def box30373_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram50_left.bind (run row30373Orientation.signs 32 0xa2b64093ba804392a072a2b64231ba80a072a2b643924231ba804392a0724231a2b6ba80b297b097b780b097a081b780b0977285a1944392a9724390b7803120921082104210b097a097809397839853409142313250915021509510))).map Grid.toRows)
private def box30373_10_gram51_run0 : Option (Grid 12) := box30373_10_gram51_run0Rows.map Grid.ofRows
private theorem box30373_10_gram51_run0_eq : (box30373_10_gram50_left.bind (run row30373Orientation.signs 32 0xa2b64093ba804392a072a2b64231ba80a072a2b643924231ba804392a0724231a2b6ba80b297b097b780b097a081b780b0977285a1944392a9724390b7803120921082104210b097a097809397839853409142313250915021509510)) = box30373_10_gram51_run0 := by decide +kernel

private def box30373_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram51_run0.bind (run row30373Orientation.signs 14 0xa2b64093ba804392a072a2b64231ba80a072a2b643924231ba804392))).map Grid.toRows)
private def box30373_10_gram51_run32 : Option (Grid 12) := box30373_10_gram51_run32Rows.map Grid.ofRows
private theorem box30373_10_gram51_run32_eq : (box30373_10_gram51_run0.bind (run row30373Orientation.signs 14 0xa2b64093ba804392a072a2b64231ba80a072a2b643924231ba804392)) = box30373_10_gram51_run32 := by decide +kernel

private theorem box30373_10_gram51_run : box30373_10_gram50_left.bind (run row30373Orientation.signs 46 0xa2b64093ba804392a072a2b64231ba80a072a2b643924231ba804392a0724231a2b6ba80b297b097b780b097a081b780b0977285a1944392a9724390b7803120921082104210b097a097809397839853409142313250915021509510) = box30373_10_gram51_run32 :=
  run_from_eq row30373Orientation.signs 32 14 0xa2b64093ba804392a072a2b64231ba80a072a2b643924231ba804392a0724231a2b6ba80b297b097b780b097a081b780b0977285a1944392a9724390b7803120921082104210b097a097809397839853409142313250915021509510 box30373_10_gram51_run0_eq (box30373_10_gram51_run32_eq)

private def box30373_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram51_run32 0 0 0 9 (192323234400982) false).map Grid.toRows)
private def box30373_10_gram51_left : Option (Grid 12) := box30373_10_gram51_leftRows.map Grid.ofRows
private theorem box30373_10_gram51_left_eq : splitChild? row30373Orientation.signs box30373_10_gram51_run32 0 0 0 9 (192323234400982) false = box30373_10_gram51_left := by decide +kernel

private def box30373_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram51_run32 0 0 0 9 (192323234400982) true).map Grid.toRows)
private def box30373_10_gram51_right : Option (Grid 12) := box30373_10_gram51_rightRows.map Grid.ofRows
private theorem box30373_10_gram51_right_eq : splitChild? row30373Orientation.signs box30373_10_gram51_run32 0 0 0 9 (192323234400982) true = box30373_10_gram51_right := by decide +kernel

private def box30373_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram51_left.bind (run row30373Orientation.signs 26 0xb2a6a281ba70a120b297b097a194a972a072a081a2b67285ba80b780ba708250b0978093978398538153a0923190915095109210))).map Grid.toRows)
private def box30373_10_gram52_run0 : Option (Grid 12) := box30373_10_gram52_run0Rows.map Grid.ofRows
private theorem box30373_10_gram52_run0_eq : (box30373_10_gram51_left.bind (run row30373Orientation.signs 26 0xb2a6a281ba70a120b297b097a194a972a072a081a2b67285ba80b780ba708250b0978093978398538153a0923190915095109210)) = box30373_10_gram52_run0 := by decide +kernel

private theorem box30373_10_gram52_run : box30373_10_gram51_left.bind (run row30373Orientation.signs 26 0xb2a6a281ba70a120b297b097a194a972a072a081a2b67285ba80b780ba708250b0978093978398538153a0923190915095109210) = box30373_10_gram52_run0 :=
  box30373_10_gram52_run0_eq

def box30373_10_gram52 : Tree 12 := .close 26 0xb2a6a281ba70a120b297b097a194a972a072a081a2b67285ba80b780ba708250b0978093978398538153a0923190915095109210
private theorem box30373_10_gram52_checked : box30373_10_gram52.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram52_run (by decide +kernel)

private def box30373_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram51_right.bind (run row30373Orientation.signs 32 0xa794a97497a274a2a972a942a281423174b942a7a2b6a1944392a192a9724231b780b480ba7084b974b942a7b097a2b6439540958453a072a942b43154314231ba80b780b180ba7074b9b397b097a2b6439572958475a072a081b4315431ba80b780b180ba7092108210b398b397b09743957295a194809397839853745381534392a092a9725431423131909150951054109210))).map Grid.toRows)
private def box30373_10_gram53_run0 : Option (Grid 12) := box30373_10_gram53_run0Rows.map Grid.ofRows
private theorem box30373_10_gram53_run0_eq : (box30373_10_gram51_right.bind (run row30373Orientation.signs 32 0xa794a97497a274a2a972a942a281423174b942a7a2b6a1944392a192a9724231b780b480ba7084b974b942a7b097a2b6439540958453a072a942b43154314231ba80b780b180ba7074b9b397b097a2b6439572958475a072a081b4315431ba80b780b180ba7092108210b398b397b09743957295a194809397839853745381534392a092a9725431423131909150951054109210)) = box30373_10_gram53_run0 := by decide +kernel

private def box30373_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram53_run0.bind (run row30373Orientation.signs 32 0xa794a97497a274a2a972a942a281423174b942a7a2b6a1944392a192a9724231b780b480ba7084b974b942a7b097a2b6439540958453a072a942b43154314231ba80b780b180ba7074b9b397b097a2b643957295))).map Grid.toRows)
private def box30373_10_gram53_run32 : Option (Grid 12) := box30373_10_gram53_run32Rows.map Grid.ofRows
private theorem box30373_10_gram53_run32_eq : (box30373_10_gram53_run0.bind (run row30373Orientation.signs 32 0xa794a97497a274a2a972a942a281423174b942a7a2b6a1944392a192a9724231b780b480ba7084b974b942a7b097a2b6439540958453a072a942b43154314231ba80b780b180ba7074b9b397b097a2b643957295)) = box30373_10_gram53_run32 := by decide +kernel

private def box30373_10_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram53_run32.bind (run row30373Orientation.signs 10 0xa794a97497a274a2a972a942a281423174b942a7))).map Grid.toRows)
private def box30373_10_gram53_run64 : Option (Grid 12) := box30373_10_gram53_run64Rows.map Grid.ofRows
private theorem box30373_10_gram53_run64_eq : (box30373_10_gram53_run32.bind (run row30373Orientation.signs 10 0xa794a97497a274a2a972a942a281423174b942a7)) = box30373_10_gram53_run64 := by decide +kernel

private theorem box30373_10_gram53_run : box30373_10_gram51_right.bind (run row30373Orientation.signs 74 0xa794a97497a274a2a972a942a281423174b942a7a2b6a1944392a192a9724231b780b480ba7084b974b942a7b097a2b6439540958453a072a942b43154314231ba80b780b180ba7074b9b397b097a2b6439572958475a072a081b4315431ba80b780b180ba7092108210b398b397b09743957295a194809397839853745381534392a092a9725431423131909150951054109210) = box30373_10_gram53_run64 :=
  run_from_eq row30373Orientation.signs 32 42 0xa794a97497a274a2a972a942a281423174b942a7a2b6a1944392a192a9724231b780b480ba7084b974b942a7b097a2b6439540958453a072a942b43154314231ba80b780b180ba7074b9b397b097a2b6439572958475a072a081b4315431ba80b780b180ba7092108210b398b397b09743957295a194809397839853745381534392a092a9725431423131909150951054109210 box30373_10_gram53_run0_eq (run_from_eq row30373Orientation.signs 32 10 0xa794a97497a274a2a972a942a281423174b942a7a2b6a1944392a192a9724231b780b480ba7084b974b942a7b097a2b6439540958453a072a942b43154314231ba80b780b180ba7074b9b397b097a2b643957295 box30373_10_gram53_run32_eq (box30373_10_gram53_run64_eq))

def box30373_10_gram53 : Tree 12 := .close 74 0xa794a97497a274a2a972a942a281423174b942a7a2b6a1944392a192a9724231b780b480ba7084b974b942a7b097a2b6439540958453a072a942b43154314231ba80b780b180ba7074b9b397b097a2b6439572958475a072a081b4315431ba80b780b180ba7092108210b398b397b09743957295a194809397839853745381534392a092a9725431423131909150951054109210
private theorem box30373_10_gram53_checked : box30373_10_gram53.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram53_run (by decide +kernel)

def box30373_10_gram51 : Tree 12 := .split 46 0xa2b64093ba804392a072a2b64231ba80a072a2b643924231ba804392a0724231a2b6ba80b297b097b780b097a081b780b0977285a1944392a9724390b7803120921082104210b097a097809397839853409142313250915021509510 0 9 (192323234400982) box30373_10_gram52 box30373_10_gram53
private theorem box30373_10_gram51_checked : box30373_10_gram51.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram51_run box30373_10_gram51_left_eq box30373_10_gram51_right_eq box30373_10_gram52_checked box30373_10_gram53_checked

private def box30373_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram50_right.bind (run row30373Orientation.signs 31 0x21a7a2b6a194a972a172a180ba70a2b6728581757153a072ba80b780ba7071208210b297b097a09772859783985382538053705332509150315021509510))).map Grid.toRows)
private def box30373_10_gram54_run0 : Option (Grid 12) := box30373_10_gram54_run0Rows.map Grid.ofRows
private theorem box30373_10_gram54_run0_eq : (box30373_10_gram50_right.bind (run row30373Orientation.signs 31 0x21a7a2b6a194a972a172a180ba70a2b6728581757153a072ba80b780ba7071208210b297b097a09772859783985382538053705332509150315021509510)) = box30373_10_gram54_run0 := by decide +kernel

private theorem box30373_10_gram54_run : box30373_10_gram50_right.bind (run row30373Orientation.signs 31 0x21a7a2b6a194a972a172a180ba70a2b6728581757153a072ba80b780ba7071208210b297b097a09772859783985382538053705332509150315021509510) = box30373_10_gram54_run0 :=
  box30373_10_gram54_run0_eq

def box30373_10_gram54 : Tree 12 := .close 31 0x21a7a2b6a194a972a172a180ba70a2b6728581757153a072ba80b780ba7071208210b297b097a09772859783985382538053705332509150315021509510
private theorem box30373_10_gram54_checked : box30373_10_gram54.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram54_run (by decide +kernel)

def box30373_10_gram50 : Tree 12 := .split 24 0xa2b64093b2974390ba80b780b097b172a081b78082709210b297b197b097a097a1948093978398537190319091509510 0 5 (129325322432786) box30373_10_gram51 box30373_10_gram54
private theorem box30373_10_gram50_checked : box30373_10_gram50.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram50_run box30373_10_gram50_left_eq box30373_10_gram50_right_eq box30373_10_gram51_checked box30373_10_gram54_checked

private def box30373_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram49_right.bind (run row30373Orientation.signs 29 0x4093a9724390409343904093b1724390b7809210b297b197b0974093439031907180915095104093917243909210409391724390921040939130))).map Grid.toRows)
private def box30373_10_gram55_run0 : Option (Grid 12) := box30373_10_gram55_run0Rows.map Grid.ofRows
private theorem box30373_10_gram55_run0_eq : (box30373_10_gram49_right.bind (run row30373Orientation.signs 29 0x4093a9724390409343904093b1724390b7809210b297b197b0974093439031907180915095104093917243909210409391724390921040939130)) = box30373_10_gram55_run0 := by decide +kernel

private theorem box30373_10_gram55_run : box30373_10_gram49_right.bind (run row30373Orientation.signs 29 0x4093a9724390409343904093b1724390b7809210b297b197b0974093439031907180915095104093917243909210409391724390921040939130) = box30373_10_gram55_run0 :=
  box30373_10_gram55_run0_eq

private def box30373_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram55_run0 0 0 0 5 (129325322432786) false).map Grid.toRows)
private def box30373_10_gram55_left : Option (Grid 12) := box30373_10_gram55_leftRows.map Grid.ofRows
private theorem box30373_10_gram55_left_eq : splitChild? row30373Orientation.signs box30373_10_gram55_run0 0 0 0 5 (129325322432786) false = box30373_10_gram55_left := by decide +kernel

private def box30373_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram55_run0 0 0 0 5 (129325322432786) true).map Grid.toRows)
private def box30373_10_gram55_right : Option (Grid 12) := box30373_10_gram55_rightRows.map Grid.ofRows
private theorem box30373_10_gram55_right_eq : splitChild? row30373Orientation.signs box30373_10_gram55_run0 0 0 0 5 (129325322432786) true = box30373_10_gram55_right := by decide +kernel

private def box30373_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram55_left.bind (run row30373Orientation.signs 29 0x43955431b7805410b09740934392a9724231b7804392a081423143907120312092104210b097a194809340939783985343903250915021509510))).map Grid.toRows)
private def box30373_10_gram56_run0 : Option (Grid 12) := box30373_10_gram56_run0Rows.map Grid.ofRows
private theorem box30373_10_gram56_run0_eq : (box30373_10_gram55_left.bind (run row30373Orientation.signs 29 0x43955431b7805410b09740934392a9724231b7804392a081423143907120312092104210b097a194809340939783985343903250915021509510)) = box30373_10_gram56_run0 := by decide +kernel

private theorem box30373_10_gram56_run : box30373_10_gram55_left.bind (run row30373Orientation.signs 29 0x43955431b7805410b09740934392a9724231b7804392a081423143907120312092104210b097a194809340939783985343903250915021509510) = box30373_10_gram56_run0 :=
  box30373_10_gram56_run0_eq

private def box30373_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram56_run0 0 0 0 9 (202675530210176) false).map Grid.toRows)
private def box30373_10_gram56_left : Option (Grid 12) := box30373_10_gram56_leftRows.map Grid.ofRows
private theorem box30373_10_gram56_left_eq : splitChild? row30373Orientation.signs box30373_10_gram56_run0 0 0 0 9 (202675530210176) false = box30373_10_gram56_left := by decide +kernel

private def box30373_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram56_run0 0 0 0 9 (202675530210176) true).map Grid.toRows)
private def box30373_10_gram56_right : Option (Grid 12) := box30373_10_gram56_rightRows.map Grid.ofRows
private theorem box30373_10_gram56_right_eq : splitChild? row30373Orientation.signs box30373_10_gram56_run0 0 0 0 9 (202675530210176) true = box30373_10_gram56_right := by decide +kernel

private def box30373_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram56_left.bind (run row30373Orientation.signs 32 0xb2a6a295ba85a875b594a57474a2a5925492a9429542542142a7b597b297a2b6ba7074b9b097a0724231b780b480b097a2b64395729540958453a0815431ba80b780ba709210b297b097a097439572958475a19480937093978398537453815354313190915095109210))).map Grid.toRows)
private def box30373_10_gram57_run0 : Option (Grid 12) := box30373_10_gram57_run0Rows.map Grid.ofRows
private theorem box30373_10_gram57_run0_eq : (box30373_10_gram56_left.bind (run row30373Orientation.signs 32 0xb2a6a295ba85a875b594a57474a2a5925492a9429542542142a7b597b297a2b6ba7074b9b097a0724231b780b480b097a2b64395729540958453a0815431ba80b780ba709210b297b097a097439572958475a19480937093978398537453815354313190915095109210)) = box30373_10_gram57_run0 := by decide +kernel

private def box30373_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram57_run0.bind (run row30373Orientation.signs 21 0xb2a6a295ba85a875b594a57474a2a5925492a9429542542142a7b597b297a2b6ba7074b9b097a0724231))).map Grid.toRows)
private def box30373_10_gram57_run32 : Option (Grid 12) := box30373_10_gram57_run32Rows.map Grid.ofRows
private theorem box30373_10_gram57_run32_eq : (box30373_10_gram57_run0.bind (run row30373Orientation.signs 21 0xb2a6a295ba85a875b594a57474a2a5925492a9429542542142a7b597b297a2b6ba7074b9b097a0724231)) = box30373_10_gram57_run32 := by decide +kernel

private theorem box30373_10_gram57_run : box30373_10_gram56_left.bind (run row30373Orientation.signs 53 0xb2a6a295ba85a875b594a57474a2a5925492a9429542542142a7b597b297a2b6ba7074b9b097a0724231b780b480b097a2b64395729540958453a0815431ba80b780ba709210b297b097a097439572958475a19480937093978398537453815354313190915095109210) = box30373_10_gram57_run32 :=
  run_from_eq row30373Orientation.signs 32 21 0xb2a6a295ba85a875b594a57474a2a5925492a9429542542142a7b597b297a2b6ba7074b9b097a0724231b780b480b097a2b64395729540958453a0815431ba80b780ba709210b297b097a097439572958475a19480937093978398537453815354313190915095109210 box30373_10_gram57_run0_eq (box30373_10_gram57_run32_eq)

def box30373_10_gram57 : Tree 12 := .close 53 0xb2a6a295ba85a875b594a57474a2a5925492a9429542542142a7b597b297a2b6ba7074b9b097a0724231b780b480b097a2b64395729540958453a0815431ba80b780ba709210b297b097a097439572958475a19480937093978398537453815354313190915095109210
private theorem box30373_10_gram57_checked : box30373_10_gram57.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram57_run (by decide +kernel)

private def box30373_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram56_right.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a6a27474a2ba70421074b942a7b297b097a2b6a0844093a0724081ba80b78084b974b9b097a2b643957285a081b4315431ba80b780b18092108210b398b397b297b097a09743957295817580937093978398537153543171903190915095109210))).map Grid.toRows)
private def box30373_10_gram58_run0 : Option (Grid 12) := box30373_10_gram58_run0Rows.map Grid.ofRows
private theorem box30373_10_gram58_run0_eq : (box30373_10_gram56_right.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a6a27474a2ba70421074b942a7b297b097a2b6a0844093a0724081ba80b78084b974b9b097a2b643957285a081b4315431ba80b780b18092108210b398b397b297b097a09743957295817580937093978398537153543171903190915095109210)) = box30373_10_gram58_run0 := by decide +kernel

private def box30373_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram58_run0.bind (run row30373Orientation.signs 19 0x42a7a2b6b2a6a27474a2ba70421074b942a7b297b097a2b6a0844093a0724081ba80b78084b9))).map Grid.toRows)
private def box30373_10_gram58_run32 : Option (Grid 12) := box30373_10_gram58_run32Rows.map Grid.ofRows
private theorem box30373_10_gram58_run32_eq : (box30373_10_gram58_run0.bind (run row30373Orientation.signs 19 0x42a7a2b6b2a6a27474a2ba70421074b942a7b297b097a2b6a0844093a0724081ba80b78084b9)) = box30373_10_gram58_run32 := by decide +kernel

private theorem box30373_10_gram58_run : box30373_10_gram56_right.bind (run row30373Orientation.signs 51 0x42a7a2b6b2a6a27474a2ba70421074b942a7b297b097a2b6a0844093a0724081ba80b78084b974b9b097a2b643957285a081b4315431ba80b780b18092108210b398b397b297b097a09743957295817580937093978398537153543171903190915095109210) = box30373_10_gram58_run32 :=
  run_from_eq row30373Orientation.signs 32 19 0x42a7a2b6b2a6a27474a2ba70421074b942a7b297b097a2b6a0844093a0724081ba80b78084b974b9b097a2b643957285a081b4315431ba80b780b18092108210b398b397b297b097a09743957295817580937093978398537153543171903190915095109210 box30373_10_gram58_run0_eq (box30373_10_gram58_run32_eq)

def box30373_10_gram58 : Tree 12 := .close 51 0x42a7a2b6b2a6a27474a2ba70421074b942a7b297b097a2b6a0844093a0724081ba80b78084b974b9b097a2b643957285a081b4315431ba80b780b18092108210b398b397b297b097a09743957295817580937093978398537153543171903190915095109210
private theorem box30373_10_gram58_checked : box30373_10_gram58.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram58_run (by decide +kernel)

def box30373_10_gram56 : Tree 12 := .split 29 0x43955431b7805410b09740934392a9724231b7804392a081423143907120312092104210b097a194809340939783985343903250915021509510 0 9 (202675530210176) box30373_10_gram57 box30373_10_gram58
private theorem box30373_10_gram56_checked : box30373_10_gram56.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram56_run box30373_10_gram56_left_eq box30373_10_gram56_right_eq box30373_10_gram57_checked box30373_10_gram58_checked

private def box30373_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram55_right.bind (run row30373Orientation.signs 32 0x74a2a2814231a12074b9a2b64395a194a072b4315431b180ba70a970b370b397b297b097a2b6439572858175a0815431ba80b78071808270913071203120541092108210b297b097a097a19480934093978398537253815380537053439242313250915031502150953095104210))).map Grid.toRows)
private def box30373_10_gram59_run0 : Option (Grid 12) := box30373_10_gram59_run0Rows.map Grid.ofRows
private theorem box30373_10_gram59_run0_eq : (box30373_10_gram55_right.bind (run row30373Orientation.signs 32 0x74a2a2814231a12074b9a2b64395a194a072b4315431b180ba70a970b370b397b297b097a2b6439572858175a0815431ba80b78071808270913071203120541092108210b297b097a097a19480934093978398537253815380537053439242313250915031502150953095104210)) = box30373_10_gram59_run0 := by decide +kernel

private def box30373_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram59_run0.bind (run row30373Orientation.signs 23 0x74a2a2814231a12074b9a2b64395a194a072b4315431b180ba70a970b370b397b297b097a2b6439572858175a081))).map Grid.toRows)
private def box30373_10_gram59_run32 : Option (Grid 12) := box30373_10_gram59_run32Rows.map Grid.ofRows
private theorem box30373_10_gram59_run32_eq : (box30373_10_gram59_run0.bind (run row30373Orientation.signs 23 0x74a2a2814231a12074b9a2b64395a194a072b4315431b180ba70a970b370b397b297b097a2b6439572858175a081)) = box30373_10_gram59_run32 := by decide +kernel

private theorem box30373_10_gram59_run : box30373_10_gram55_right.bind (run row30373Orientation.signs 55 0x74a2a2814231a12074b9a2b64395a194a072b4315431b180ba70a970b370b397b297b097a2b6439572858175a0815431ba80b78071808270913071203120541092108210b297b097a097a19480934093978398537253815380537053439242313250915031502150953095104210) = box30373_10_gram59_run32 :=
  run_from_eq row30373Orientation.signs 32 23 0x74a2a2814231a12074b9a2b64395a194a072b4315431b180ba70a970b370b397b297b097a2b6439572858175a0815431ba80b78071808270913071203120541092108210b297b097a097a19480934093978398537253815380537053439242313250915031502150953095104210 box30373_10_gram59_run0_eq (box30373_10_gram59_run32_eq)

def box30373_10_gram59 : Tree 12 := .close 55 0x74a2a2814231a12074b9a2b64395a194a072b4315431b180ba70a970b370b397b297b097a2b6439572858175a0815431ba80b78071808270913071203120541092108210b297b097a097a19480934093978398537253815380537053439242313250915031502150953095104210
private theorem box30373_10_gram59_checked : box30373_10_gram59.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram59_run (by decide +kernel)

def box30373_10_gram55 : Tree 12 := .split 29 0x4093a9724390409343904093b1724390b7809210b297b197b0974093439031907180915095104093917243909210409391724390921040939130 0 5 (129325322432786) box30373_10_gram56 box30373_10_gram59
private theorem box30373_10_gram55_checked : box30373_10_gram55.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram55_run box30373_10_gram55_left_eq box30373_10_gram55_right_eq box30373_10_gram56_checked box30373_10_gram59_checked

def box30373_10_gram49 : Tree 12 := .split 8 0x95839172987071209210705340512150 0 9 (197499382305579) box30373_10_gram50 box30373_10_gram55
private theorem box30373_10_gram49_checked : box30373_10_gram49.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram47_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram49_run box30373_10_gram49_left_eq box30373_10_gram49_right_eq box30373_10_gram50_checked box30373_10_gram55_checked

def box30373_10_gram47 : Tree 12 := .split 1 0x9130 0 5 (120692963312988) box30373_10_gram48 box30373_10_gram49
private theorem box30373_10_gram47_checked : box30373_10_gram47.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram47_run box30373_10_gram47_left_eq box30373_10_gram47_right_eq box30373_10_gram48_checked box30373_10_gram49_checked

def box30373_10_gram39 : Tree 12 := .split 1 0x2150 0 9 (187147086496385) box30373_10_gram40 box30373_10_gram47
private theorem box30373_10_gram39_checked : box30373_10_gram39.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram39_run box30373_10_gram39_left_eq box30373_10_gram39_right_eq box30373_10_gram40_checked box30373_10_gram47_checked

private def box30373_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram38_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_10_gram60_run0 : Option (Grid 12) := box30373_10_gram60_run0Rows.map Grid.ofRows
private theorem box30373_10_gram60_run0_eq : (box30373_10_gram38_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_10_gram60_run0 := by decide +kernel

private theorem box30373_10_gram60_run : box30373_10_gram38_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_10_gram60_run0 :=
  box30373_10_gram60_run0_eq

def box30373_10_gram60 : Tree 12 := .close 1 0x5130
private theorem box30373_10_gram60_checked : box30373_10_gram60.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram60_run (by decide +kernel)

def box30373_10_gram38 : Tree 12 := .split 0 0x0 0 5 (137957681552585) box30373_10_gram39 box30373_10_gram60
theorem box30373_10_gram38_checked : box30373_10_gram38.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram38_run box30373_10_gram38_left_eq box30373_10_gram38_right_eq box30373_10_gram39_checked box30373_10_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
