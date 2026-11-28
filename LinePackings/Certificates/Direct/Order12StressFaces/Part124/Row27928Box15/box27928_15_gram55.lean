module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.Bounds

/-! # Gram checks for row 27928 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram1_right.bind (run row27928Orientation.signs 1 0x9461))).map Grid.toRows)
private def box27928_15_gram55_run0 : Option (Grid 12) := box27928_15_gram55_run0Rows.map Grid.ofRows
private theorem box27928_15_gram55_run0_eq : (box27928_15_gram1_right.bind (run row27928Orientation.signs 1 0x9461)) = box27928_15_gram55_run0 := by decide +kernel

private theorem box27928_15_gram55_run : box27928_15_gram1_right.bind (run row27928Orientation.signs 1 0x9461) = box27928_15_gram55_run0 :=
  box27928_15_gram55_run0_eq

private def box27928_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram55_run0 0 0 1 9 (67545579996260) false).map Grid.toRows)
private def box27928_15_gram55_left : Option (Grid 12) := box27928_15_gram55_leftRows.map Grid.ofRows
private theorem box27928_15_gram55_left_eq : splitChild? row27928Orientation.signs box27928_15_gram55_run0 0 0 1 9 (67545579996260) false = box27928_15_gram55_left := by decide +kernel

private def box27928_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram55_run0 0 0 1 9 (67545579996260) true).map Grid.toRows)
private def box27928_15_gram55_right : Option (Grid 12) := box27928_15_gram55_rightRows.map Grid.ofRows
private theorem box27928_15_gram55_right_eq : splitChild? row27928Orientation.signs box27928_15_gram55_run0 0 0 1 9 (67545579996260) true = box27928_15_gram55_right := by decide +kernel

private def box27928_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram55_left.bind (run row27928Orientation.signs 2 0x82912190))).map Grid.toRows)
private def box27928_15_gram56_run0 : Option (Grid 12) := box27928_15_gram56_run0Rows.map Grid.ofRows
private theorem box27928_15_gram56_run0_eq : (box27928_15_gram55_left.bind (run row27928Orientation.signs 2 0x82912190)) = box27928_15_gram56_run0 := by decide +kernel

private theorem box27928_15_gram56_run : box27928_15_gram55_left.bind (run row27928Orientation.signs 2 0x82912190) = box27928_15_gram56_run0 :=
  box27928_15_gram56_run0_eq

private def box27928_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram56_run0 0 0 1 6 (126397239165511) false).map Grid.toRows)
private def box27928_15_gram56_left : Option (Grid 12) := box27928_15_gram56_leftRows.map Grid.ofRows
private theorem box27928_15_gram56_left_eq : splitChild? row27928Orientation.signs box27928_15_gram56_run0 0 0 1 6 (126397239165511) false = box27928_15_gram56_left := by decide +kernel

private def box27928_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram56_run0 0 0 1 6 (126397239165511) true).map Grid.toRows)
private def box27928_15_gram56_right : Option (Grid 12) := box27928_15_gram56_rightRows.map Grid.ofRows
private theorem box27928_15_gram56_right_eq : splitChild? row27928Orientation.signs box27928_15_gram56_run0 0 0 1 6 (126397239165511) true = box27928_15_gram56_right := by decide +kernel

private def box27928_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram56_left.bind (run row27928Orientation.signs 1 0x5261))).map Grid.toRows)
private def box27928_15_gram57_run0 : Option (Grid 12) := box27928_15_gram57_run0Rows.map Grid.ofRows
private theorem box27928_15_gram57_run0_eq : (box27928_15_gram56_left.bind (run row27928Orientation.signs 1 0x5261)) = box27928_15_gram57_run0 := by decide +kernel

private theorem box27928_15_gram57_run : box27928_15_gram56_left.bind (run row27928Orientation.signs 1 0x5261) = box27928_15_gram57_run0 :=
  box27928_15_gram57_run0_eq

private def box27928_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram57_run0 0 0 1 9 (50649731786576) false).map Grid.toRows)
private def box27928_15_gram57_left : Option (Grid 12) := box27928_15_gram57_leftRows.map Grid.ofRows
private theorem box27928_15_gram57_left_eq : splitChild? row27928Orientation.signs box27928_15_gram57_run0 0 0 1 9 (50649731786576) false = box27928_15_gram57_left := by decide +kernel

private def box27928_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram57_run0 0 0 1 9 (50649731786576) true).map Grid.toRows)
private def box27928_15_gram57_right : Option (Grid 12) := box27928_15_gram57_rightRows.map Grid.ofRows
private theorem box27928_15_gram57_right_eq : splitChild? row27928Orientation.signs box27928_15_gram57_run0 0 0 1 9 (50649731786576) true = box27928_15_gram57_right := by decide +kernel

private def box27928_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram57_left.bind (run row27928Orientation.signs 8 0x841080912190a1968193903186219521))).map Grid.toRows)
private def box27928_15_gram58_run0 : Option (Grid 12) := box27928_15_gram58_run0Rows.map Grid.ofRows
private theorem box27928_15_gram58_run0_eq : (box27928_15_gram57_left.bind (run row27928Orientation.signs 8 0x841080912190a1968193903186219521)) = box27928_15_gram58_run0 := by decide +kernel

private theorem box27928_15_gram58_run : box27928_15_gram57_left.bind (run row27928Orientation.signs 8 0x841080912190a1968193903186219521) = box27928_15_gram58_run0 :=
  box27928_15_gram58_run0_eq

private def box27928_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram58_run0 0 0 1 6 (112688428596195) false).map Grid.toRows)
private def box27928_15_gram58_left : Option (Grid 12) := box27928_15_gram58_leftRows.map Grid.ofRows
private theorem box27928_15_gram58_left_eq : splitChild? row27928Orientation.signs box27928_15_gram58_run0 0 0 1 6 (112688428596195) false = box27928_15_gram58_left := by decide +kernel

private def box27928_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram58_run0 0 0 1 6 (112688428596195) true).map Grid.toRows)
private def box27928_15_gram58_right : Option (Grid 12) := box27928_15_gram58_rightRows.map Grid.ofRows
private theorem box27928_15_gram58_right_eq : splitChild? row27928Orientation.signs box27928_15_gram58_run0 0 0 1 6 (112688428596195) true = box27928_15_gram58_right := by decide +kernel

private def box27928_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram58_left.bind (run row27928Orientation.signs 9 0xb398b983b398b983b398a196b95395616031))).map Grid.toRows)
private def box27928_15_gram59_run0 : Option (Grid 12) := box27928_15_gram59_run0Rows.map Grid.ofRows
private theorem box27928_15_gram59_run0_eq : (box27928_15_gram58_left.bind (run row27928Orientation.signs 9 0xb398b983b398b983b398a196b95395616031)) = box27928_15_gram59_run0 := by decide +kernel

private theorem box27928_15_gram59_run : box27928_15_gram58_left.bind (run row27928Orientation.signs 9 0xb398b983b398b983b398a196b95395616031) = box27928_15_gram59_run0 :=
  box27928_15_gram59_run0_eq

private def box27928_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram59_run0 0 0 1 9 (42201807681734) false).map Grid.toRows)
private def box27928_15_gram59_left : Option (Grid 12) := box27928_15_gram59_leftRows.map Grid.ofRows
private theorem box27928_15_gram59_left_eq : splitChild? row27928Orientation.signs box27928_15_gram59_run0 0 0 1 9 (42201807681734) false = box27928_15_gram59_left := by decide +kernel

private def box27928_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram59_run0 0 0 1 9 (42201807681734) true).map Grid.toRows)
private def box27928_15_gram59_right : Option (Grid 12) := box27928_15_gram59_rightRows.map Grid.ofRows
private theorem box27928_15_gram59_right_eq : splitChild? row27928Orientation.signs box27928_15_gram59_run0 0 0 1 9 (42201807681734) true = box27928_15_gram59_right := by decide +kernel

private def box27928_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram59_left.bind (run row27928Orientation.signs 32 0x92419421942042b7b472b491b291b19842b7b186b983b263b653b691b491b2914291409163a9b398b198b186b695b98394a18691a3912190b398a1968193b983b95395619031))).map Grid.toRows)
private def box27928_15_gram60_run0 : Option (Grid 12) := box27928_15_gram60_run0Rows.map Grid.ofRows
private theorem box27928_15_gram60_run0_eq : (box27928_15_gram59_left.bind (run row27928Orientation.signs 32 0x92419421942042b7b472b491b291b19842b7b186b983b263b653b691b491b2914291409163a9b398b198b186b695b98394a18691a3912190b398a1968193b983b95395619031)) = box27928_15_gram60_run0 := by decide +kernel

private def box27928_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram60_run0.bind (run row27928Orientation.signs 3 0x924194219420))).map Grid.toRows)
private def box27928_15_gram60_run32 : Option (Grid 12) := box27928_15_gram60_run32Rows.map Grid.ofRows
private theorem box27928_15_gram60_run32_eq : (box27928_15_gram60_run0.bind (run row27928Orientation.signs 3 0x924194219420)) = box27928_15_gram60_run32 := by decide +kernel

private theorem box27928_15_gram60_run : box27928_15_gram59_left.bind (run row27928Orientation.signs 35 0x92419421942042b7b472b491b291b19842b7b186b983b263b653b691b491b2914291409163a9b398b198b186b695b98394a18691a3912190b398a1968193b983b95395619031) = box27928_15_gram60_run32 :=
  run_from_eq row27928Orientation.signs 32 3 0x92419421942042b7b472b491b291b19842b7b186b983b263b653b691b491b2914291409163a9b398b198b186b695b98394a18691a3912190b398a1968193b983b95395619031 box27928_15_gram60_run0_eq (box27928_15_gram60_run32_eq)

def box27928_15_gram60 : Tree 12 := .close 35 0x92419421942042b7b472b491b291b19842b7b186b983b263b653b691b491b2914291409163a9b398b198b186b695b98394a18691a3912190b398a1968193b983b95395619031
private theorem box27928_15_gram60_checked : box27928_15_gram60.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box27928_15_gram60_run (by decide +kernel)

private def box27928_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram59_right.bind (run row27928Orientation.signs 32 0xb094b084b98394b284b2b47240628491649142914091b941b490b9409420b0a842b7b386ba74b274b983b283b653b472a742b4914091b061423194a042b7b386b186b274b983b283b653b472b49143914091423194a042b7b386b186b983b283b653a062b49143914091532194a03210b398a296b186b695b983b0836083b263a062a89186916391a2918291809140919261526194a02190321063a9b398a1962196b16581938093b983b953a062a391a291609195619461926190312190))).map Grid.toRows)
private def box27928_15_gram61_run0 : Option (Grid 12) := box27928_15_gram61_run0Rows.map Grid.ofRows
private theorem box27928_15_gram61_run0_eq : (box27928_15_gram59_right.bind (run row27928Orientation.signs 32 0xb094b084b98394b284b2b47240628491649142914091b941b490b9409420b0a842b7b386ba74b274b983b283b653b472a742b4914091b061423194a042b7b386b186b274b983b283b653b472b49143914091423194a042b7b386b186b983b283b653a062b49143914091532194a03210b398a296b186b695b983b0836083b263a062a89186916391a2918291809140919261526194a02190321063a9b398a1962196b16581938093b983b953a062a391a291609195619461926190312190)) = box27928_15_gram61_run0 := by decide +kernel

private def box27928_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram61_run0.bind (run row27928Orientation.signs 32 0xb094b084b98394b284b2b47240628491649142914091b941b490b9409420b0a842b7b386ba74b274b983b283b653b472a742b4914091b061423194a042b7b386b186b274b983b283b653b472b49143914091423194a042b7b386b186b983b283b653a062b49143914091532194a03210b398a296b186b695b983b0836083))).map Grid.toRows)
private def box27928_15_gram61_run32 : Option (Grid 12) := box27928_15_gram61_run32Rows.map Grid.ofRows
private theorem box27928_15_gram61_run32_eq : (box27928_15_gram61_run0.bind (run row27928Orientation.signs 32 0xb094b084b98394b284b2b47240628491649142914091b941b490b9409420b0a842b7b386ba74b274b983b283b653b472a742b4914091b061423194a042b7b386b186b274b983b283b653b472b49143914091423194a042b7b386b186b983b283b653a062b49143914091532194a03210b398a296b186b695b983b0836083)) = box27928_15_gram61_run32 := by decide +kernel

private def box27928_15_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram61_run32.bind (run row27928Orientation.signs 31 0xb094b084b98394b284b2b47240628491649142914091b941b490b9409420b0a842b7b386ba74b274b983b283b653b472a742b4914091b061423194a042b7))).map Grid.toRows)
private def box27928_15_gram61_run64 : Option (Grid 12) := box27928_15_gram61_run64Rows.map Grid.ofRows
private theorem box27928_15_gram61_run64_eq : (box27928_15_gram61_run32.bind (run row27928Orientation.signs 31 0xb094b084b98394b284b2b47240628491649142914091b941b490b9409420b0a842b7b386ba74b274b983b283b653b472a742b4914091b061423194a042b7)) = box27928_15_gram61_run64 := by decide +kernel

private theorem box27928_15_gram61_run : box27928_15_gram59_right.bind (run row27928Orientation.signs 95 0xb094b084b98394b284b2b47240628491649142914091b941b490b9409420b0a842b7b386ba74b274b983b283b653b472a742b4914091b061423194a042b7b386b186b274b983b283b653b472b49143914091423194a042b7b386b186b983b283b653a062b49143914091532194a03210b398a296b186b695b983b0836083b263a062a89186916391a2918291809140919261526194a02190321063a9b398a1962196b16581938093b983b953a062a391a291609195619461926190312190) = box27928_15_gram61_run64 :=
  run_from_eq row27928Orientation.signs 32 63 0xb094b084b98394b284b2b47240628491649142914091b941b490b9409420b0a842b7b386ba74b274b983b283b653b472a742b4914091b061423194a042b7b386b186b274b983b283b653b472b49143914091423194a042b7b386b186b983b283b653a062b49143914091532194a03210b398a296b186b695b983b0836083b263a062a89186916391a2918291809140919261526194a02190321063a9b398a1962196b16581938093b983b953a062a391a291609195619461926190312190 box27928_15_gram61_run0_eq (run_from_eq row27928Orientation.signs 32 31 0xb094b084b98394b284b2b47240628491649142914091b941b490b9409420b0a842b7b386ba74b274b983b283b653b472a742b4914091b061423194a042b7b386b186b274b983b283b653b472b49143914091423194a042b7b386b186b983b283b653a062b49143914091532194a03210b398a296b186b695b983b0836083 box27928_15_gram61_run32_eq (box27928_15_gram61_run64_eq))

def box27928_15_gram61 : Tree 12 := .close 95 0xb094b084b98394b284b2b47240628491649142914091b941b490b9409420b0a842b7b386ba74b274b983b283b653b472a742b4914091b061423194a042b7b386b186b274b983b283b653b472b49143914091423194a042b7b386b186b983b283b653a062b49143914091532194a03210b398a296b186b695b983b0836083b263a062a89186916391a2918291809140919261526194a02190321063a9b398a1962196b16581938093b983b953a062a391a291609195619461926190312190
private theorem box27928_15_gram61_checked : box27928_15_gram61.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram61_run (by decide +kernel)

def box27928_15_gram59 : Tree 12 := .split 9 0xb398b983b398b983b398a196b95395616031 1 9 (42201807681734) box27928_15_gram60 box27928_15_gram61
private theorem box27928_15_gram59_checked : box27928_15_gram59.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram59_run box27928_15_gram59_left_eq box27928_15_gram59_right_eq box27928_15_gram60_checked box27928_15_gram61_checked

private def box27928_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram58_right.bind (run row27928Orientation.signs 32 0xb398b983b932b398b983b253b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b398b983b398b953952153218291526132102196a291976194614361))).map Grid.toRows)
private def box27928_15_gram62_run0 : Option (Grid 12) := box27928_15_gram62_run0Rows.map Grid.ofRows
private theorem box27928_15_gram62_run0_eq : (box27928_15_gram58_right.bind (run row27928Orientation.signs 32 0xb398b983b932b398b983b253b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b398b983b398b953952153218291526132102196a291976194614361)) = box27928_15_gram62_run0 := by decide +kernel

private def box27928_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram62_run0.bind (run row27928Orientation.signs 14 0xb398b983b932b398b983b253b932b398b983b283b253b932b398b983))).map Grid.toRows)
private def box27928_15_gram62_run32 : Option (Grid 12) := box27928_15_gram62_run32Rows.map Grid.ofRows
private theorem box27928_15_gram62_run32_eq : (box27928_15_gram62_run0.bind (run row27928Orientation.signs 14 0xb398b983b932b398b983b253b932b398b983b283b253b932b398b983)) = box27928_15_gram62_run32 := by decide +kernel

private theorem box27928_15_gram62_run : box27928_15_gram58_right.bind (run row27928Orientation.signs 46 0xb398b983b932b398b983b253b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b398b983b398b953952153218291526132102196a291976194614361) = box27928_15_gram62_run32 :=
  run_from_eq row27928Orientation.signs 32 14 0xb398b983b932b398b983b253b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b398b983b398b953952153218291526132102196a291976194614361 box27928_15_gram62_run0_eq (box27928_15_gram62_run32_eq)

private def box27928_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram62_run32 0 0 1 9 (42201807681734) false).map Grid.toRows)
private def box27928_15_gram62_left : Option (Grid 12) := box27928_15_gram62_leftRows.map Grid.ofRows
private theorem box27928_15_gram62_left_eq : splitChild? row27928Orientation.signs box27928_15_gram62_run32 0 0 1 9 (42201807681734) false = box27928_15_gram62_left := by decide +kernel

private def box27928_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram62_run32 0 0 1 9 (42201807681734) true).map Grid.toRows)
private def box27928_15_gram62_right : Option (Grid 12) := box27928_15_gram62_rightRows.map Grid.ofRows
private theorem box27928_15_gram62_right_eq : splitChild? row27928Orientation.signs box27928_15_gram62_run32 0 0 1 9 (42201807681734) true = box27928_15_gram62_right := by decide +kernel

private def box27928_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram62_left.bind (run row27928Orientation.signs 32 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194b983b65371929472974297b1b971b39842b7b1867194b983b283b65371929742b93297b1b491b39842b7b1867194b983b283b653b2537192b93297b1b491b398b186b983b283b653b25371929742b932b39842b797a4b983b283b253a742b932b49194a063a9b39842b7b186b983b283b653b253a062a352b932b4914231532194a0321063a9b398a296b186b165b983b283b653b253a0628691a391829192615261532121903210b398a596a296a1968193b983b95360919561926190312190))).map Grid.toRows)
private def box27928_15_gram63_run0 : Option (Grid 12) := box27928_15_gram63_run0Rows.map Grid.ofRows
private theorem box27928_15_gram63_run0_eq : (box27928_15_gram62_left.bind (run row27928Orientation.signs 32 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194b983b65371929472974297b1b971b39842b7b1867194b983b283b65371929742b93297b1b491b39842b7b1867194b983b283b653b2537192b93297b1b491b398b186b983b283b653b25371929742b932b39842b797a4b983b283b253a742b932b49194a063a9b39842b7b186b983b283b653b253a062a352b932b4914231532194a0321063a9b398a296b186b165b983b283b653b253a0628691a391829192615261532121903210b398a596a296a1968193b983b95360919561926190312190)) = box27928_15_gram63_run0 := by decide +kernel

private def box27928_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram63_run0.bind (run row27928Orientation.signs 32 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194b983b65371929472974297b1b971b39842b7b1867194b983b283b65371929742b93297b1b491b39842b7b1867194b983b283b653b2537192b93297b1b491b398b186b983b283b653b25371929742b932b39842b797a4b983b283b253a742b932b49194a063a9b39842b7b186b983b283b653b253a062a352b932b49142315321))).map Grid.toRows)
private def box27928_15_gram63_run32 : Option (Grid 12) := box27928_15_gram63_run32Rows.map Grid.ofRows
private theorem box27928_15_gram63_run32_eq : (box27928_15_gram63_run0.bind (run row27928Orientation.signs 32 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194b983b65371929472974297b1b971b39842b7b1867194b983b283b65371929742b93297b1b491b39842b7b1867194b983b283b653b2537192b93297b1b491b398b186b983b283b653b25371929742b932b39842b797a4b983b283b253a742b932b49194a063a9b39842b7b186b983b283b653b253a062a352b932b49142315321)) = box27928_15_gram63_run32 := by decide +kernel

private def box27928_15_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram63_run32.bind (run row27928Orientation.signs 32 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194b983b65371929472974297b1b971b39842b7b1867194b983b283b65371929742b93297b1b491b39842b7b1867194b983b283b653b2537192b93297b1b491b398))).map Grid.toRows)
private def box27928_15_gram63_run64 : Option (Grid 12) := box27928_15_gram63_run64Rows.map Grid.ofRows
private theorem box27928_15_gram63_run64_eq : (box27928_15_gram63_run32.bind (run row27928Orientation.signs 32 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194b983b65371929472974297b1b971b39842b7b1867194b983b283b65371929742b93297b1b491b39842b7b1867194b983b283b653b2537192b93297b1b491b398)) = box27928_15_gram63_run64 := by decide +kernel

private def box27928_15_gram63_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram63_run64.bind (run row27928Orientation.signs 17 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194))).map Grid.toRows)
private def box27928_15_gram63_run96 : Option (Grid 12) := box27928_15_gram63_run96Rows.map Grid.ofRows
private theorem box27928_15_gram63_run96_eq : (box27928_15_gram63_run64.bind (run row27928Orientation.signs 17 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194)) = box27928_15_gram63_run96 := by decide +kernel

private theorem box27928_15_gram63_run : box27928_15_gram62_left.bind (run row27928Orientation.signs 113 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194b983b65371929472974297b1b971b39842b7b1867194b983b283b65371929742b93297b1b491b39842b7b1867194b983b283b653b2537192b93297b1b491b398b186b983b283b653b25371929742b932b39842b797a4b983b283b253a742b932b49194a063a9b39842b7b186b983b283b653b253a062a352b932b4914231532194a0321063a9b398a296b186b165b983b283b653b253a0628691a391829192615261532121903210b398a596a296a1968193b983b95360919561926190312190) = box27928_15_gram63_run96 :=
  run_from_eq row27928Orientation.signs 32 81 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194b983b65371929472974297b1b971b39842b7b1867194b983b283b65371929742b93297b1b491b39842b7b1867194b983b283b653b2537192b93297b1b491b398b186b983b283b653b25371929742b932b39842b797a4b983b283b253a742b932b49194a063a9b39842b7b186b983b283b653b253a062a352b932b4914231532194a0321063a9b398a296b186b165b983b283b653b253a0628691a391829192615261532121903210b398a596a296a1968193b983b95360919561926190312190 box27928_15_gram63_run0_eq (run_from_eq row27928Orientation.signs 32 49 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194b983b65371929472974297b1b971b39842b7b1867194b983b283b65371929742b93297b1b491b39842b7b1867194b983b283b653b2537192b93297b1b491b398b186b983b283b653b25371929742b932b39842b797a4b983b283b253a742b932b49194a063a9b39842b7b186b983b283b653b253a062a352b932b49142315321 box27928_15_gram63_run32_eq (run_from_eq row27928Orientation.signs 32 17 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194b983b65371929472974297b1b971b39842b7b1867194b983b283b65371929742b93297b1b491b39842b7b1867194b983b283b653b2537192b93297b1b491b398 box27928_15_gram63_run64_eq (box27928_15_gram63_run96_eq)))

def box27928_15_gram63 : Tree 12 := .close 113 0x92b7b297b983b283b27397417341b3987194b9837192947297b1b971b398b1867194b983b65371929472974297b1b971b39842b7b1867194b983b283b65371929742b93297b1b491b39842b7b1867194b983b283b653b2537192b93297b1b491b398b186b983b283b653b25371929742b932b39842b797a4b983b283b253a742b932b49194a063a9b39842b7b186b983b283b653b253a062a352b932b4914231532194a0321063a9b398a296b186b165b983b283b653b253a0628691a391829192615261532121903210b398a596a296a1968193b983b95360919561926190312190
private theorem box27928_15_gram63_checked : box27928_15_gram63.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box27928_15_gram63_run (by decide +kernel)

private def box27928_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram62_right.bind (run row27928Orientation.signs 3 0x912021969031))).map Grid.toRows)
private def box27928_15_gram64_run0 : Option (Grid 12) := box27928_15_gram64_run0Rows.map Grid.ofRows
private theorem box27928_15_gram64_run0_eq : (box27928_15_gram62_right.bind (run row27928Orientation.signs 3 0x912021969031)) = box27928_15_gram64_run0 := by decide +kernel

private theorem box27928_15_gram64_run : box27928_15_gram62_right.bind (run row27928Orientation.signs 3 0x912021969031) = box27928_15_gram64_run0 :=
  box27928_15_gram64_run0_eq

def box27928_15_gram64 : Tree 12 := .close 3 0x912021969031
private theorem box27928_15_gram64_checked : box27928_15_gram64.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram64_run (by decide +kernel)

def box27928_15_gram62 : Tree 12 := .split 46 0xb398b983b932b398b983b253b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b398b983b398b953952153218291526132102196a291976194614361 1 9 (42201807681734) box27928_15_gram63 box27928_15_gram64
private theorem box27928_15_gram62_checked : box27928_15_gram62.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box27928_15_gram62_run box27928_15_gram62_left_eq box27928_15_gram62_right_eq box27928_15_gram63_checked box27928_15_gram64_checked

def box27928_15_gram58 : Tree 12 := .split 8 0x841080912190a1968193903186219521 1 6 (112688428596195) box27928_15_gram59 box27928_15_gram62
private theorem box27928_15_gram58_checked : box27928_15_gram58.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram58_run box27928_15_gram58_left_eq box27928_15_gram58_right_eq box27928_15_gram59_checked box27928_15_gram62_checked

private def box27928_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram57_right.bind (run row27928Orientation.signs 32 0xb283b273b3827382b37273424391829132919231423194a03210736481932193b283b38273827362a0627642913264914391829140914361b25192314231602194a0219032106192a0624391a291329163219021602121909210a196219681939031))).map Grid.toRows)
private def box27928_15_gram65_run0 : Option (Grid 12) := box27928_15_gram65_run0Rows.map Grid.ofRows
private theorem box27928_15_gram65_run0_eq : (box27928_15_gram57_right.bind (run row27928Orientation.signs 32 0xb283b273b3827382b37273424391829132919231423194a03210736481932193b283b38273827362a0627642913264914391829140914361b25192314231602194a0219032106192a0624391a291329163219021602121909210a196219681939031)) = box27928_15_gram65_run0 := by decide +kernel

private def box27928_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram65_run0.bind (run row27928Orientation.signs 17 0xb283b273b3827382b37273424391829132919231423194a03210736481932193b283))).map Grid.toRows)
private def box27928_15_gram65_run32 : Option (Grid 12) := box27928_15_gram65_run32Rows.map Grid.ofRows
private theorem box27928_15_gram65_run32_eq : (box27928_15_gram65_run0.bind (run row27928Orientation.signs 17 0xb283b273b3827382b37273424391829132919231423194a03210736481932193b283)) = box27928_15_gram65_run32 := by decide +kernel

private theorem box27928_15_gram65_run : box27928_15_gram57_right.bind (run row27928Orientation.signs 49 0xb283b273b3827382b37273424391829132919231423194a03210736481932193b283b38273827362a0627642913264914391829140914361b25192314231602194a0219032106192a0624391a291329163219021602121909210a196219681939031) = box27928_15_gram65_run32 :=
  run_from_eq row27928Orientation.signs 32 17 0xb283b273b3827382b37273424391829132919231423194a03210736481932193b283b38273827362a0627642913264914391829140914361b25192314231602194a0219032106192a0624391a291329163219021602121909210a196219681939031 box27928_15_gram65_run0_eq (box27928_15_gram65_run32_eq)

def box27928_15_gram65 : Tree 12 := .close 49 0xb283b273b3827382b37273424391829132919231423194a03210736481932193b283b38273827362a0627642913264914391829140914361b25192314231602194a0219032106192a0624391a291329163219021602121909210a196219681939031
private theorem box27928_15_gram65_checked : box27928_15_gram65.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram65_run (by decide +kernel)

def box27928_15_gram57 : Tree 12 := .split 1 0x5261 1 9 (50649731786576) box27928_15_gram58 box27928_15_gram65
private theorem box27928_15_gram57_checked : box27928_15_gram57.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram57_run box27928_15_gram57_left_eq box27928_15_gram57_right_eq box27928_15_gram58_checked box27928_15_gram65_checked

private def box27928_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram56_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_15_gram66_run0 : Option (Grid 12) := box27928_15_gram66_run0Rows.map Grid.ofRows
private theorem box27928_15_gram66_run0_eq : (box27928_15_gram56_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_15_gram66_run0 := by decide +kernel

private theorem box27928_15_gram66_run : box27928_15_gram56_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_15_gram66_run0 :=
  box27928_15_gram66_run0_eq

def box27928_15_gram66 : Tree 12 := .close 2 0x92102196
private theorem box27928_15_gram66_checked : box27928_15_gram66.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram66_run (by decide +kernel)

def box27928_15_gram56 : Tree 12 := .split 2 0x82912190 1 6 (126397239165511) box27928_15_gram57 box27928_15_gram66
private theorem box27928_15_gram56_checked : box27928_15_gram56.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram56_run box27928_15_gram56_left_eq box27928_15_gram56_right_eq box27928_15_gram57_checked box27928_15_gram66_checked

private def box27928_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram55_right.bind (run row27928Orientation.signs 4 0x9210219690312190))).map Grid.toRows)
private def box27928_15_gram67_run0 : Option (Grid 12) := box27928_15_gram67_run0Rows.map Grid.ofRows
private theorem box27928_15_gram67_run0_eq : (box27928_15_gram55_right.bind (run row27928Orientation.signs 4 0x9210219690312190)) = box27928_15_gram67_run0 := by decide +kernel

private theorem box27928_15_gram67_run : box27928_15_gram55_right.bind (run row27928Orientation.signs 4 0x9210219690312190) = box27928_15_gram67_run0 :=
  box27928_15_gram67_run0_eq

def box27928_15_gram67 : Tree 12 := .close 4 0x9210219690312190
private theorem box27928_15_gram67_checked : box27928_15_gram67.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram67_run (by decide +kernel)

def box27928_15_gram55 : Tree 12 := .split 1 0x9461 1 9 (67545579996260) box27928_15_gram56 box27928_15_gram67
theorem box27928_15_gram55_checked : box27928_15_gram55.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_15_gram55_run box27928_15_gram55_left_eq box27928_15_gram55_right_eq box27928_15_gram56_checked box27928_15_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
