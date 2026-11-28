module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram199_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_30_gram200_run0 : Option (Grid 12) := box12112_30_gram200_run0Rows.map Grid.ofRows
private theorem box12112_30_gram200_run0_eq : (box12112_30_gram199_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_30_gram200_run0 := by decide +kernel

private theorem box12112_30_gram200_run : box12112_30_gram199_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_30_gram200_run0 :=
  box12112_30_gram200_run0_eq

private def box12112_30_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram200_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram200_left : Option (Grid 12) := box12112_30_gram200_leftRows.map Grid.ofRows
private theorem box12112_30_gram200_left_eq : splitChild? row12112Orientation.signs box12112_30_gram200_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram200_left := by decide +kernel

private def box12112_30_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram200_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram200_right : Option (Grid 12) := box12112_30_gram200_rightRows.map Grid.ofRows
private theorem box12112_30_gram200_right_eq : splitChild? row12112Orientation.signs box12112_30_gram200_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram200_right := by decide +kernel

private def box12112_30_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram200_left.bind (run row12112Orientation.signs 5 0x72857532928672838632))).map Grid.toRows)
private def box12112_30_gram201_run0 : Option (Grid 12) := box12112_30_gram201_run0Rows.map Grid.ofRows
private theorem box12112_30_gram201_run0_eq : (box12112_30_gram200_left.bind (run row12112Orientation.signs 5 0x72857532928672838632)) = box12112_30_gram201_run0 := by decide +kernel

private theorem box12112_30_gram201_run : box12112_30_gram200_left.bind (run row12112Orientation.signs 5 0x72857532928672838632) = box12112_30_gram201_run0 :=
  box12112_30_gram201_run0_eq

private def box12112_30_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram201_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram201_left : Option (Grid 12) := box12112_30_gram201_leftRows.map Grid.ofRows
private theorem box12112_30_gram201_left_eq : splitChild? row12112Orientation.signs box12112_30_gram201_run0 0 0 2 3 (35853926302227) false = box12112_30_gram201_left := by decide +kernel

private def box12112_30_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram201_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram201_right : Option (Grid 12) := box12112_30_gram201_rightRows.map Grid.ofRows
private theorem box12112_30_gram201_right_eq : splitChild? row12112Orientation.signs box12112_30_gram201_run0 0 0 2 3 (35853926302227) true = box12112_30_gram201_right := by decide +kernel

private def box12112_30_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram201_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_30_gram202_run0 : Option (Grid 12) := box12112_30_gram202_run0Rows.map Grid.ofRows
private theorem box12112_30_gram202_run0_eq : (box12112_30_gram201_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_30_gram202_run0 := by decide +kernel

private theorem box12112_30_gram202_run : box12112_30_gram201_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_30_gram202_run0 :=
  box12112_30_gram202_run0_eq

private def box12112_30_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram202_run0 0 0 3 6 (-19252040791285) false).map Grid.toRows)
private def box12112_30_gram202_left : Option (Grid 12) := box12112_30_gram202_leftRows.map Grid.ofRows
private theorem box12112_30_gram202_left_eq : splitChild? row12112Orientation.signs box12112_30_gram202_run0 0 0 3 6 (-19252040791285) false = box12112_30_gram202_left := by decide +kernel

private def box12112_30_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram202_run0 0 0 3 6 (-19252040791285) true).map Grid.toRows)
private def box12112_30_gram202_right : Option (Grid 12) := box12112_30_gram202_rightRows.map Grid.ofRows
private theorem box12112_30_gram202_right_eq : splitChild? row12112Orientation.signs box12112_30_gram202_run0 0 0 3 6 (-19252040791285) true = box12112_30_gram202_right := by decide +kernel

private def box12112_30_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram202_left.bind (run row12112Orientation.signs 10 0x9365958271329271928650628632653261326032))).map Grid.toRows)
private def box12112_30_gram203_run0 : Option (Grid 12) := box12112_30_gram203_run0Rows.map Grid.ofRows
private theorem box12112_30_gram203_run0_eq : (box12112_30_gram202_left.bind (run row12112Orientation.signs 10 0x9365958271329271928650628632653261326032)) = box12112_30_gram203_run0 := by decide +kernel

private theorem box12112_30_gram203_run : box12112_30_gram202_left.bind (run row12112Orientation.signs 10 0x9365958271329271928650628632653261326032) = box12112_30_gram203_run0 :=
  box12112_30_gram203_run0_eq

private def box12112_30_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram203_run0 0 0 2 8 (-158991017518431) false).map Grid.toRows)
private def box12112_30_gram203_left : Option (Grid 12) := box12112_30_gram203_leftRows.map Grid.ofRows
private theorem box12112_30_gram203_left_eq : splitChild? row12112Orientation.signs box12112_30_gram203_run0 0 0 2 8 (-158991017518431) false = box12112_30_gram203_left := by decide +kernel

private def box12112_30_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram203_run0 0 0 2 8 (-158991017518431) true).map Grid.toRows)
private def box12112_30_gram203_right : Option (Grid 12) := box12112_30_gram203_rightRows.map Grid.ofRows
private theorem box12112_30_gram203_right_eq : splitChild? row12112Orientation.signs box12112_30_gram203_run0 0 0 2 8 (-158991017518431) true = box12112_30_gram203_right := by decide +kernel

private def box12112_30_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram203_left.bind (run row12112Orientation.signs 32 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a3724372a342a7326432b1324271a321432174bab1a44263a163a653a253a372b43264324231a721a32143214398a3b7a194a9844263a253b372a341a7214321849064804398a3b74296936590659582a1726481438140819271a721849090659783b26381639582b3724081713284919271907140516197b376a2857285a87593659065a1947563b263816351639582b372a172917276326532713270329271a721619792869176a2857285a1947683758372839183538250828652863281328032))).map Grid.toRows)
private def box12112_30_gram204_run0 : Option (Grid 12) := box12112_30_gram204_run0Rows.map Grid.ofRows
private theorem box12112_30_gram204_run0_eq : (box12112_30_gram203_left.bind (run row12112Orientation.signs 32 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a3724372a342a7326432b1324271a321432174bab1a44263a163a653a253a372b43264324231a721a32143214398a3b7a194a9844263a253b372a341a7214321849064804398a3b74296936590659582a1726481438140819271a721849090659783b26381639582b3724081713284919271907140516197b376a2857285a87593659065a1947563b263816351639582b372a172917276326532713270329271a721619792869176a2857285a1947683758372839183538250828652863281328032)) = box12112_30_gram204_run0 := by decide +kernel

private def box12112_30_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram204_run0.bind (run row12112Orientation.signs 32 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a3724372a342a7326432b1324271a321432174bab1a44263a163a653a253a372b43264324231a721a32143214398a3b7a194a9844263a253b372a341a7214321849064804398a3b74296936590659582a1726481438140819271a721849090659783b26381639582b3724081713284919271907140516197b376a2857285a8759365))).map Grid.toRows)
private def box12112_30_gram204_run32 : Option (Grid 12) := box12112_30_gram204_run32Rows.map Grid.ofRows
private theorem box12112_30_gram204_run32_eq : (box12112_30_gram204_run0.bind (run row12112Orientation.signs 32 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a3724372a342a7326432b1324271a321432174bab1a44263a163a653a253a372b43264324231a721a32143214398a3b7a194a9844263a253b372a341a7214321849064804398a3b74296936590659582a1726481438140819271a721849090659783b26381639582b3724081713284919271907140516197b376a2857285a8759365)) = box12112_30_gram204_run32 := by decide +kernel

private def box12112_30_gram204_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram204_run32.bind (run row12112Orientation.signs 32 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a3724372a342a7326432b1324271a321432174bab1a44263a163a653a253a372b43264324231a721a32143214398a3b7a194a9844263a253b372a341a72143218490))).map Grid.toRows)
private def box12112_30_gram204_run64 : Option (Grid 12) := box12112_30_gram204_run64Rows.map Grid.ofRows
private theorem box12112_30_gram204_run64_eq : (box12112_30_gram204_run32.bind (run row12112Orientation.signs 32 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a3724372a342a7326432b1324271a321432174bab1a44263a163a653a253a372b43264324231a721a32143214398a3b7a194a9844263a253b372a341a72143218490)) = box12112_30_gram204_run64 := by decide +kernel

private def box12112_30_gram204_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram204_run64.bind (run row12112Orientation.signs 19 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a372))).map Grid.toRows)
private def box12112_30_gram204_run96 : Option (Grid 12) := box12112_30_gram204_run96Rows.map Grid.ofRows
private theorem box12112_30_gram204_run96_eq : (box12112_30_gram204_run64.bind (run row12112Orientation.signs 19 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a372)) = box12112_30_gram204_run96 := by decide +kernel

private theorem box12112_30_gram204_run : box12112_30_gram203_left.bind (run row12112Orientation.signs 115 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a3724372a342a7326432b1324271a321432174bab1a44263a163a653a253a372b43264324231a721a32143214398a3b7a194a9844263a253b372a341a7214321849064804398a3b74296936590659582a1726481438140819271a721849090659783b26381639582b3724081713284919271907140516197b376a2857285a87593659065a1947563b263816351639582b372a172917276326532713270329271a721619792869176a2857285a1947683758372839183538250828652863281328032) = box12112_30_gram204_run96 :=
  run_from_eq row12112Orientation.signs 32 83 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a3724372a342a7326432b1324271a321432174bab1a44263a163a653a253a372b43264324231a721a32143214398a3b7a194a9844263a253b372a341a7214321849064804398a3b74296936590659582a1726481438140819271a721849090659783b26381639582b3724081713284919271907140516197b376a2857285a87593659065a1947563b263816351639582b372a172917276326532713270329271a721619792869176a2857285a1947683758372839183538250828652863281328032 box12112_30_gram204_run0_eq (run_from_eq row12112Orientation.signs 32 51 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a3724372a342a7326432b1324271a321432174bab1a44263a163a653a253a372b43264324231a721a32143214398a3b7a194a9844263a253b372a341a7214321849064804398a3b74296936590659582a1726481438140819271a721849090659783b26381639582b3724081713284919271907140516197b376a2857285a8759365 box12112_30_gram204_run32_eq (run_from_eq row12112Orientation.signs 32 19 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a3724372a342a7326432b1324271a321432174bab1a44263a163a653a253a372b43264324231a721a32143214398a3b7a194a9844263a253b372a341a72143218490 box12112_30_gram204_run64_eq (box12112_30_gram204_run96_eq)))

def box12112_30_gram204 : Tree 12 := .close 115 0xa64343a2a372a342a732a63272a1a271a3214321a1b7b1a4a16464a34263a163a653a253a3724372a342a7326432b1324271a321432174bab1a44263a163a653a253a372b43264324231a721a32143214398a3b7a194a9844263a253b372a341a7214321849064804398a3b74296936590659582a1726481438140819271a721849090659783b26381639582b3724081713284919271907140516197b376a2857285a87593659065a1947563b263816351639582b372a172917276326532713270329271a721619792869176a2857285a1947683758372839183538250828652863281328032
private theorem box12112_30_gram204_checked : box12112_30_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram203_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram204_run (by decide +kernel)

private def box12112_30_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram203_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b863b263b163b372b263b372b263b372b263a0519286b376a19491728632763271329286a28572835163538250828652))).map Grid.toRows)
private def box12112_30_gram205_run0 : Option (Grid 12) := box12112_30_gram205_run0Rows.map Grid.ofRows
private theorem box12112_30_gram205_run0_eq : (box12112_30_gram203_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b863b263b163b372b263b372b263b372b263a0519286b376a19491728632763271329286a28572835163538250828652)) = box12112_30_gram205_run0 := by decide +kernel

private theorem box12112_30_gram205_run : box12112_30_gram203_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b863b263b163b372b263b372b263b372b263a0519286b376a19491728632763271329286a28572835163538250828652) = box12112_30_gram205_run0 :=
  box12112_30_gram205_run0_eq

private def box12112_30_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram205_run0 0 0 2 3 (32865149127914) false).map Grid.toRows)
private def box12112_30_gram205_left : Option (Grid 12) := box12112_30_gram205_leftRows.map Grid.ofRows
private theorem box12112_30_gram205_left_eq : splitChild? row12112Orientation.signs box12112_30_gram205_run0 0 0 2 3 (32865149127914) false = box12112_30_gram205_left := by decide +kernel

private def box12112_30_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram205_run0 0 0 2 3 (32865149127914) true).map Grid.toRows)
private def box12112_30_gram205_right : Option (Grid 12) := box12112_30_gram205_rightRows.map Grid.ofRows
private theorem box12112_30_gram205_right_eq : splitChild? row12112Orientation.signs box12112_30_gram205_run0 0 0 2 3 (32865149127914) true = box12112_30_gram205_right := by decide +kernel

private def box12112_30_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram205_left.bind (run row12112Orientation.signs 25 0x51baa1b7b1a5b563b3726532b13271325132a721a150a0b8a0b7a8b57283b5635163b0635382b872b37280327032a7212130))).map Grid.toRows)
private def box12112_30_gram206_run0 : Option (Grid 12) := box12112_30_gram206_run0Rows.map Grid.ofRows
private theorem box12112_30_gram206_run0_eq : (box12112_30_gram205_left.bind (run row12112Orientation.signs 25 0x51baa1b7b1a5b563b3726532b13271325132a721a150a0b8a0b7a8b57283b5635163b0635382b872b37280327032a7212130)) = box12112_30_gram206_run0 := by decide +kernel

private theorem box12112_30_gram206_run : box12112_30_gram205_left.bind (run row12112Orientation.signs 25 0x51baa1b7b1a5b563b3726532b13271325132a721a150a0b8a0b7a8b57283b5635163b0635382b872b37280327032a7212130) = box12112_30_gram206_run0 :=
  box12112_30_gram206_run0_eq

def box12112_30_gram206 : Tree 12 := .close 25 0x51baa1b7b1a5b563b3726532b13271325132a721a150a0b8a0b7a8b57283b5635163b0635382b872b37280327032a7212130
private theorem box12112_30_gram206_checked : box12112_30_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram205_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram206_run (by decide +kernel)

private def box12112_30_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram205_right.bind (run row12112Orientation.signs 32 0xb1a4a194a172b432b13271324391a2514251a941a150421051baa0b8a0b7a8b5b1a572839183b563b2635163b06370635382b372a17293625062b8326532b1328132713261325132803260329271a7212130))).map Grid.toRows)
private def box12112_30_gram207_run0 : Option (Grid 12) := box12112_30_gram207_run0Rows.map Grid.ofRows
private theorem box12112_30_gram207_run0_eq : (box12112_30_gram205_right.bind (run row12112Orientation.signs 32 0xb1a4a194a172b432b13271324391a2514251a941a150421051baa0b8a0b7a8b5b1a572839183b563b2635163b06370635382b372a17293625062b8326532b1328132713261325132803260329271a7212130)) = box12112_30_gram207_run0 := by decide +kernel

private def box12112_30_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram207_run0.bind (run row12112Orientation.signs 9 0xb1a4a194a172b432b13271324391a2514251))).map Grid.toRows)
private def box12112_30_gram207_run32 : Option (Grid 12) := box12112_30_gram207_run32Rows.map Grid.ofRows
private theorem box12112_30_gram207_run32_eq : (box12112_30_gram207_run0.bind (run row12112Orientation.signs 9 0xb1a4a194a172b432b13271324391a2514251)) = box12112_30_gram207_run32 := by decide +kernel

private theorem box12112_30_gram207_run : box12112_30_gram205_right.bind (run row12112Orientation.signs 41 0xb1a4a194a172b432b13271324391a2514251a941a150421051baa0b8a0b7a8b5b1a572839183b563b2635163b06370635382b372a17293625062b8326532b1328132713261325132803260329271a7212130) = box12112_30_gram207_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a4a194a172b432b13271324391a2514251a941a150421051baa0b8a0b7a8b5b1a572839183b563b2635163b06370635382b372a17293625062b8326532b1328132713261325132803260329271a7212130 box12112_30_gram207_run0_eq (box12112_30_gram207_run32_eq)

def box12112_30_gram207 : Tree 12 := .close 41 0xb1a4a194a172b432b13271324391a2514251a941a150421051baa0b8a0b7a8b5b1a572839183b563b2635163b06370635382b372a17293625062b8326532b1328132713261325132803260329271a7212130
private theorem box12112_30_gram207_checked : box12112_30_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram205_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram207_run (by decide +kernel)

def box12112_30_gram205 : Tree 12 := .split 32 0xb263b372b263b372b263b372b263b372b863b263b163b372b263b372b263b372b263a0519286b376a19491728632763271329286a28572835163538250828652 2 3 (32865149127914) box12112_30_gram206 box12112_30_gram207
private theorem box12112_30_gram205_checked : box12112_30_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram203_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram205_run box12112_30_gram205_left_eq box12112_30_gram205_right_eq box12112_30_gram206_checked box12112_30_gram207_checked

def box12112_30_gram203 : Tree 12 := .split 10 0x9365958271329271928650628632653261326032 2 8 (-158991017518431) box12112_30_gram204 box12112_30_gram205
private theorem box12112_30_gram203_checked : box12112_30_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram202_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram203_run box12112_30_gram203_left_eq box12112_30_gram203_right_eq box12112_30_gram204_checked box12112_30_gram205_checked

private def box12112_30_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram202_right.bind (run row12112Orientation.signs 8 0xb263b376768350627632653261326032))).map Grid.toRows)
private def box12112_30_gram208_run0 : Option (Grid 12) := box12112_30_gram208_run0Rows.map Grid.ofRows
private theorem box12112_30_gram208_run0_eq : (box12112_30_gram202_right.bind (run row12112Orientation.signs 8 0xb263b376768350627632653261326032)) = box12112_30_gram208_run0 := by decide +kernel

private theorem box12112_30_gram208_run : box12112_30_gram202_right.bind (run row12112Orientation.signs 8 0xb263b376768350627632653261326032) = box12112_30_gram208_run0 :=
  box12112_30_gram208_run0_eq

private def box12112_30_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram208_run0 0 0 2 8 (-158991017518431) false).map Grid.toRows)
private def box12112_30_gram208_left : Option (Grid 12) := box12112_30_gram208_leftRows.map Grid.ofRows
private theorem box12112_30_gram208_left_eq : splitChild? row12112Orientation.signs box12112_30_gram208_run0 0 0 2 8 (-158991017518431) false = box12112_30_gram208_left := by decide +kernel

private def box12112_30_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram208_run0 0 0 2 8 (-158991017518431) true).map Grid.toRows)
private def box12112_30_gram208_right : Option (Grid 12) := box12112_30_gram208_rightRows.map Grid.ofRows
private theorem box12112_30_gram208_right_eq : splitChild? row12112Orientation.signs box12112_30_gram208_run0 0 0 2 8 (-158991017518431) true = box12112_30_gram208_right := by decide +kernel

private def box12112_30_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram208_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a372a251a941a721a321a150a31051baa3b7b1a5a285a194b132a941a150a0b8a8b5b563b263b063b082b872b372b263b372a0b7b263b163b063b372b263b372a051b263b372b863b263b372b263b3729172a7217285a1947563b263516391726532713270329286b3767683728353825082865286328032))).map Grid.toRows)
private def box12112_30_gram209_run0 : Option (Grid 12) := box12112_30_gram209_run0Rows.map Grid.ofRows
private theorem box12112_30_gram209_run0_eq : (box12112_30_gram208_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a372a251a941a721a321a150a31051baa3b7b1a5a285a194b132a941a150a0b8a8b5b563b263b063b082b872b372b263b372a0b7b263b163b063b372b263b372a051b263b372b863b263b372b263b3729172a7217285a1947563b263516391726532713270329286b3767683728353825082865286328032)) = box12112_30_gram209_run0 := by decide +kernel

private def box12112_30_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram209_run0.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a372a251a941a721a321a150a31051baa3b7b1a5a285a194b132a941a150a0b8a8b5b563b263b063b082b872b372b263b372a0b7b263b163))).map Grid.toRows)
private def box12112_30_gram209_run32 : Option (Grid 12) := box12112_30_gram209_run32Rows.map Grid.ofRows
private theorem box12112_30_gram209_run32_eq : (box12112_30_gram209_run0.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a372a251a941a721a321a150a31051baa3b7b1a5a285a194b132a941a150a0b8a8b5b563b263b063b082b872b372b263b372a0b7b263b163)) = box12112_30_gram209_run32 := by decide +kernel

private def box12112_30_gram209_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram209_run32.bind (run row12112Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box12112_30_gram209_run64 : Option (Grid 12) := box12112_30_gram209_run64Rows.map Grid.ofRows
private theorem box12112_30_gram209_run64_eq : (box12112_30_gram209_run32.bind (run row12112Orientation.signs 1 0xb1a5)) = box12112_30_gram209_run64 := by decide +kernel

private theorem box12112_30_gram209_run : box12112_30_gram208_left.bind (run row12112Orientation.signs 65 0xb1a5a194b5a3b563b372a372a251a941a721a321a150a31051baa3b7b1a5a285a194b132a941a150a0b8a8b5b563b263b063b082b872b372b263b372a0b7b263b163b063b372b263b372a051b263b372b863b263b372b263b3729172a7217285a1947563b263516391726532713270329286b3767683728353825082865286328032) = box12112_30_gram209_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb1a5a194b5a3b563b372a372a251a941a721a321a150a31051baa3b7b1a5a285a194b132a941a150a0b8a8b5b563b263b063b082b872b372b263b372a0b7b263b163b063b372b263b372a051b263b372b863b263b372b263b3729172a7217285a1947563b263516391726532713270329286b3767683728353825082865286328032 box12112_30_gram209_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb1a5a194b5a3b563b372a372a251a941a721a321a150a31051baa3b7b1a5a285a194b132a941a150a0b8a8b5b563b263b063b082b872b372b263b372a0b7b263b163 box12112_30_gram209_run32_eq (box12112_30_gram209_run64_eq))

def box12112_30_gram209 : Tree 12 := .close 65 0xb1a5a194b5a3b563b372a372a251a941a721a321a150a31051baa3b7b1a5a285a194b132a941a150a0b8a8b5b563b263b063b082b872b372b263b372a0b7b263b163b063b372b263b372a051b263b372b863b263b372b263b3729172a7217285a1947563b263516391726532713270329286b3767683728353825082865286328032
private theorem box12112_30_gram209_checked : box12112_30_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram209_run (by decide +kernel)

private def box12112_30_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram208_right.bind (run row12112Orientation.signs 32 0xa163a6536153a3b2b3a2b372a6b1a2b1a251a3215321a15051baa0b8a8b5b1a5a194b563b263b063a653b872b372b132a051a941a150a31051baa0b8a3b7a8b5b1a5b563b263b063b872b372b132b032a150a0b8a8b5b563b263b063b872b372b263b372a051a0b7b263b063b372b032b263b372b263b163b372a721a194b863b263b37291729286b26351637063b372863265327132a28572835382508286528032))).map Grid.toRows)
private def box12112_30_gram210_run0 : Option (Grid 12) := box12112_30_gram210_run0Rows.map Grid.ofRows
private theorem box12112_30_gram210_run0_eq : (box12112_30_gram208_right.bind (run row12112Orientation.signs 32 0xa163a6536153a3b2b3a2b372a6b1a2b1a251a3215321a15051baa0b8a8b5b1a5a194b563b263b063a653b872b372b132a051a941a150a31051baa0b8a3b7a8b5b1a5b563b263b063b872b372b132b032a150a0b8a8b5b563b263b063b872b372b263b372a051a0b7b263b063b372b032b263b372b263b163b372a721a194b863b263b37291729286b26351637063b372863265327132a28572835382508286528032)) = box12112_30_gram210_run0 := by decide +kernel

private def box12112_30_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram210_run0.bind (run row12112Orientation.signs 32 0xa163a6536153a3b2b3a2b372a6b1a2b1a251a3215321a15051baa0b8a8b5b1a5a194b563b263b063a653b872b372b132a051a941a150a31051baa0b8a3b7a8b5b1a5b563b263b063b872b372b132b032a150a0b8a8b5b563b263b063b872b372b263))).map Grid.toRows)
private def box12112_30_gram210_run32 : Option (Grid 12) := box12112_30_gram210_run32Rows.map Grid.ofRows
private theorem box12112_30_gram210_run32_eq : (box12112_30_gram210_run0.bind (run row12112Orientation.signs 32 0xa163a6536153a3b2b3a2b372a6b1a2b1a251a3215321a15051baa0b8a8b5b1a5a194b563b263b063a653b872b372b132a051a941a150a31051baa0b8a3b7a8b5b1a5b563b263b063b872b372b132b032a150a0b8a8b5b563b263b063b872b372b263)) = box12112_30_gram210_run32 := by decide +kernel

private def box12112_30_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram210_run32.bind (run row12112Orientation.signs 17 0xa163a6536153a3b2b3a2b372a6b1a2b1a251a3215321a15051baa0b8a8b5b1a5a194))).map Grid.toRows)
private def box12112_30_gram210_run64 : Option (Grid 12) := box12112_30_gram210_run64Rows.map Grid.ofRows
private theorem box12112_30_gram210_run64_eq : (box12112_30_gram210_run32.bind (run row12112Orientation.signs 17 0xa163a6536153a3b2b3a2b372a6b1a2b1a251a3215321a15051baa0b8a8b5b1a5a194)) = box12112_30_gram210_run64 := by decide +kernel

private theorem box12112_30_gram210_run : box12112_30_gram208_right.bind (run row12112Orientation.signs 81 0xa163a6536153a3b2b3a2b372a6b1a2b1a251a3215321a15051baa0b8a8b5b1a5a194b563b263b063a653b872b372b132a051a941a150a31051baa0b8a3b7a8b5b1a5b563b263b063b872b372b132b032a150a0b8a8b5b563b263b063b872b372b263b372a051a0b7b263b063b372b032b263b372b263b163b372a721a194b863b263b37291729286b26351637063b372863265327132a28572835382508286528032) = box12112_30_gram210_run64 :=
  run_from_eq row12112Orientation.signs 32 49 0xa163a6536153a3b2b3a2b372a6b1a2b1a251a3215321a15051baa0b8a8b5b1a5a194b563b263b063a653b872b372b132a051a941a150a31051baa0b8a3b7a8b5b1a5b563b263b063b872b372b132b032a150a0b8a8b5b563b263b063b872b372b263b372a051a0b7b263b063b372b032b263b372b263b163b372a721a194b863b263b37291729286b26351637063b372863265327132a28572835382508286528032 box12112_30_gram210_run0_eq (run_from_eq row12112Orientation.signs 32 17 0xa163a6536153a3b2b3a2b372a6b1a2b1a251a3215321a15051baa0b8a8b5b1a5a194b563b263b063a653b872b372b132a051a941a150a31051baa0b8a3b7a8b5b1a5b563b263b063b872b372b132b032a150a0b8a8b5b563b263b063b872b372b263 box12112_30_gram210_run32_eq (box12112_30_gram210_run64_eq))

def box12112_30_gram210 : Tree 12 := .close 81 0xa163a6536153a3b2b3a2b372a6b1a2b1a251a3215321a15051baa0b8a8b5b1a5a194b563b263b063a653b872b372b132a051a941a150a31051baa0b8a3b7a8b5b1a5b563b263b063b872b372b132b032a150a0b8a8b5b563b263b063b872b372b263b372a051a0b7b263b063b372b032b263b372b263b163b372a721a194b863b263b37291729286b26351637063b372863265327132a28572835382508286528032
private theorem box12112_30_gram210_checked : box12112_30_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram208_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram210_run (by decide +kernel)

def box12112_30_gram208 : Tree 12 := .split 8 0xb263b376768350627632653261326032 2 8 (-158991017518431) box12112_30_gram209 box12112_30_gram210
private theorem box12112_30_gram208_checked : box12112_30_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram202_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram208_run box12112_30_gram208_left_eq box12112_30_gram208_right_eq box12112_30_gram209_checked box12112_30_gram210_checked

def box12112_30_gram202 : Tree 12 := .split 1 0x2130 3 6 (-19252040791285) box12112_30_gram203 box12112_30_gram208
private theorem box12112_30_gram202_checked : box12112_30_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram201_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram202_run box12112_30_gram202_left_eq box12112_30_gram202_right_eq box12112_30_gram203_checked box12112_30_gram208_checked

private def box12112_30_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram201_right.bind (run row12112Orientation.signs 32 0x632121806198819661948691648186318031849061988196918386929362849140819271907161988196928690867285758391835382936290628152863281327132613251327032603292712130))).map Grid.toRows)
private def box12112_30_gram211_run0 : Option (Grid 12) := box12112_30_gram211_run0Rows.map Grid.ofRows
private theorem box12112_30_gram211_run0_eq : (box12112_30_gram201_right.bind (run row12112Orientation.signs 32 0x632121806198819661948691648186318031849061988196918386929362849140819271907161988196928690867285758391835382936290628152863281327132613251327032603292712130)) = box12112_30_gram211_run0 := by decide +kernel

private def box12112_30_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram211_run0.bind (run row12112Orientation.signs 7 0x6321218061988196619486916481))).map Grid.toRows)
private def box12112_30_gram211_run32 : Option (Grid 12) := box12112_30_gram211_run32Rows.map Grid.ofRows
private theorem box12112_30_gram211_run32_eq : (box12112_30_gram211_run0.bind (run row12112Orientation.signs 7 0x6321218061988196619486916481)) = box12112_30_gram211_run32 := by decide +kernel

private theorem box12112_30_gram211_run : box12112_30_gram201_right.bind (run row12112Orientation.signs 39 0x632121806198819661948691648186318031849061988196918386929362849140819271907161988196928690867285758391835382936290628152863281327132613251327032603292712130) = box12112_30_gram211_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x632121806198819661948691648186318031849061988196918386929362849140819271907161988196928690867285758391835382936290628152863281327132613251327032603292712130 box12112_30_gram211_run0_eq (box12112_30_gram211_run32_eq)

def box12112_30_gram211 : Tree 12 := .close 39 0x632121806198819661948691648186318031849061988196918386929362849140819271907161988196928690867285758391835382936290628152863281327132613251327032603292712130
private theorem box12112_30_gram211_checked : box12112_30_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram211_run (by decide +kernel)

def box12112_30_gram201 : Tree 12 := .split 5 0x72857532928672838632 2 3 (35853926302227) box12112_30_gram202 box12112_30_gram211
private theorem box12112_30_gram201_checked : box12112_30_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram200_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram201_run box12112_30_gram201_left_eq box12112_30_gram201_right_eq box12112_30_gram202_checked box12112_30_gram211_checked

private theorem box12112_30_gram212_run : box12112_30_gram200_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram200_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram200_right

private def box12112_30_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram200_right 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram212_left : Option (Grid 12) := box12112_30_gram212_leftRows.map Grid.ofRows
private theorem box12112_30_gram212_left_eq : splitChild? row12112Orientation.signs box12112_30_gram200_right 0 0 2 3 (35853926302227) false = box12112_30_gram212_left := by decide +kernel

private def box12112_30_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram200_right 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram212_right : Option (Grid 12) := box12112_30_gram212_rightRows.map Grid.ofRows
private theorem box12112_30_gram212_right_eq : splitChild? row12112Orientation.signs box12112_30_gram200_right 0 0 2 3 (35853926302227) true = box12112_30_gram212_right := by decide +kernel

private def box12112_30_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram212_left.bind (run row12112Orientation.signs 29 0xa8b5b263b372b832b532b263b372b263b372b263b372b263b372b263b372b263b372a05271324210b276b1657283538250628032603250322130))).map Grid.toRows)
private def box12112_30_gram213_run0 : Option (Grid 12) := box12112_30_gram213_run0Rows.map Grid.ofRows
private theorem box12112_30_gram213_run0_eq : (box12112_30_gram212_left.bind (run row12112Orientation.signs 29 0xa8b5b263b372b832b532b263b372b263b372b263b372b263b372b263b372b263b372a05271324210b276b1657283538250628032603250322130)) = box12112_30_gram213_run0 := by decide +kernel

private theorem box12112_30_gram213_run : box12112_30_gram212_left.bind (run row12112Orientation.signs 29 0xa8b5b263b372b832b532b263b372b263b372b263b372b263b372b263b372b263b372a05271324210b276b1657283538250628032603250322130) = box12112_30_gram213_run0 :=
  box12112_30_gram213_run0_eq

private def box12112_30_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram213_run0 0 0 3 6 (-19252040791285) false).map Grid.toRows)
private def box12112_30_gram213_left : Option (Grid 12) := box12112_30_gram213_leftRows.map Grid.ofRows
private theorem box12112_30_gram213_left_eq : splitChild? row12112Orientation.signs box12112_30_gram213_run0 0 0 3 6 (-19252040791285) false = box12112_30_gram213_left := by decide +kernel

private def box12112_30_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram213_run0 0 0 3 6 (-19252040791285) true).map Grid.toRows)
private def box12112_30_gram213_right : Option (Grid 12) := box12112_30_gram213_rightRows.map Grid.ofRows
private theorem box12112_30_gram213_right_eq : splitChild? row12112Orientation.signs box12112_30_gram213_run0 0 0 3 6 (-19252040791285) true = box12112_30_gram213_right := by decide +kernel

private def box12112_30_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram213_left.bind (run row12112Orientation.signs 32 0x51bab1a4b451a15054ba51bab1a5b4324251a051a150431051baa0514051a15051baa152a05154baa0b8a8b5a285a1949172a152b832b532b132b0329286a8b5a285b863b563b2635163b063b3725062b8328632653261326032))).map Grid.toRows)
private def box12112_30_gram214_run0 : Option (Grid 12) := box12112_30_gram214_run0Rows.map Grid.ofRows
private theorem box12112_30_gram214_run0_eq : (box12112_30_gram213_left.bind (run row12112Orientation.signs 32 0x51bab1a4b451a15054ba51bab1a5b4324251a051a150431051baa0514051a15051baa152a05154baa0b8a8b5a285a1949172a152b832b532b132b0329286a8b5a285b863b563b2635163b063b3725062b8328632653261326032)) = box12112_30_gram214_run0 := by decide +kernel

private def box12112_30_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram214_run0.bind (run row12112Orientation.signs 13 0x51bab1a4b451a15054ba51bab1a5b4324251a051a150431051ba))).map Grid.toRows)
private def box12112_30_gram214_run32 : Option (Grid 12) := box12112_30_gram214_run32Rows.map Grid.ofRows
private theorem box12112_30_gram214_run32_eq : (box12112_30_gram214_run0.bind (run row12112Orientation.signs 13 0x51bab1a4b451a15054ba51bab1a5b4324251a051a150431051ba)) = box12112_30_gram214_run32 := by decide +kernel

private theorem box12112_30_gram214_run : box12112_30_gram213_left.bind (run row12112Orientation.signs 45 0x51bab1a4b451a15054ba51bab1a5b4324251a051a150431051baa0514051a15051baa152a05154baa0b8a8b5a285a1949172a152b832b532b132b0329286a8b5a285b863b563b2635163b063b3725062b8328632653261326032) = box12112_30_gram214_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x51bab1a4b451a15054ba51bab1a5b4324251a051a150431051baa0514051a15051baa152a05154baa0b8a8b5a285a1949172a152b832b532b132b0329286a8b5a285b863b563b2635163b063b3725062b8328632653261326032 box12112_30_gram214_run0_eq (box12112_30_gram214_run32_eq)

def box12112_30_gram214 : Tree 12 := .close 45 0x51bab1a4b451a15054ba51bab1a5b4324251a051a150431051baa0514051a15051baa152a05154baa0b8a8b5a285a1949172a152b832b532b132b0329286a8b5a285b863b563b2635163b063b3725062b8328632653261326032
private theorem box12112_30_gram214_checked : box12112_30_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram213_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram214_run (by decide +kernel)

private def box12112_30_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram213_right.bind (run row12112Orientation.signs 29 0xb1a4a163a653a152b432a34142314310a25343b2a152b1324251405154baa3b5a385a285b563b372b432425154baa8b5b563b263516365326132))).map Grid.toRows)
private def box12112_30_gram215_run0 : Option (Grid 12) := box12112_30_gram215_run0Rows.map Grid.ofRows
private theorem box12112_30_gram215_run0_eq : (box12112_30_gram213_right.bind (run row12112Orientation.signs 29 0xb1a4a163a653a152b432a34142314310a25343b2a152b1324251405154baa3b5a385a285b563b372b432425154baa8b5b563b263516365326132)) = box12112_30_gram215_run0 := by decide +kernel

private theorem box12112_30_gram215_run : box12112_30_gram213_right.bind (run row12112Orientation.signs 29 0xb1a4a163a653a152b432a34142314310a25343b2a152b1324251405154baa3b5a385a285b563b372b432425154baa8b5b563b263516365326132) = box12112_30_gram215_run0 :=
  box12112_30_gram215_run0_eq

def box12112_30_gram215 : Tree 12 := .close 29 0xb1a4a163a653a152b432a34142314310a25343b2a152b1324251405154baa3b5a385a285b563b372b432425154baa8b5b563b263516365326132
private theorem box12112_30_gram215_checked : box12112_30_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram213_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram215_run (by decide +kernel)

def box12112_30_gram213 : Tree 12 := .split 29 0xa8b5b263b372b832b532b263b372b263b372b263b372b263b372b263b372b263b372a05271324210b276b1657283538250628032603250322130 3 6 (-19252040791285) box12112_30_gram214 box12112_30_gram215
private theorem box12112_30_gram213_checked : box12112_30_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram212_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram213_run box12112_30_gram213_left_eq box12112_30_gram213_right_eq box12112_30_gram214_checked box12112_30_gram215_checked

private def box12112_30_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram212_right.bind (run row12112Orientation.signs 9 0x713292719286728386528632713251322130))).map Grid.toRows)
private def box12112_30_gram216_run0 : Option (Grid 12) := box12112_30_gram216_run0Rows.map Grid.ofRows
private theorem box12112_30_gram216_run0_eq : (box12112_30_gram212_right.bind (run row12112Orientation.signs 9 0x713292719286728386528632713251322130)) = box12112_30_gram216_run0 := by decide +kernel

private theorem box12112_30_gram216_run : box12112_30_gram212_right.bind (run row12112Orientation.signs 9 0x713292719286728386528632713251322130) = box12112_30_gram216_run0 :=
  box12112_30_gram216_run0_eq

private def box12112_30_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram216_run0 0 0 3 6 (-19252040791285) false).map Grid.toRows)
private def box12112_30_gram216_left : Option (Grid 12) := box12112_30_gram216_leftRows.map Grid.ofRows
private theorem box12112_30_gram216_left_eq : splitChild? row12112Orientation.signs box12112_30_gram216_run0 0 0 3 6 (-19252040791285) false = box12112_30_gram216_left := by decide +kernel

private def box12112_30_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram216_run0 0 0 3 6 (-19252040791285) true).map Grid.toRows)
private def box12112_30_gram216_right : Option (Grid 12) := box12112_30_gram216_rightRows.map Grid.ofRows
private theorem box12112_30_gram216_right_eq : splitChild? row12112Orientation.signs box12112_30_gram216_run0 0 0 3 6 (-19252040791285) true = box12112_30_gram216_right := by decide +kernel

private def box12112_30_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram216_left.bind (run row12112Orientation.signs 32 0x9461645154ba61949164b563b4635463b432648143618490648043104210b263b372906240814031b263b3728491439192869183b2639362863281329271907181969286b37676839183867381637063936290628632763261326032))).map Grid.toRows)
private def box12112_30_gram217_run0 : Option (Grid 12) := box12112_30_gram217_run0Rows.map Grid.ofRows
private theorem box12112_30_gram217_run0_eq : (box12112_30_gram216_left.bind (run row12112Orientation.signs 32 0x9461645154ba61949164b563b4635463b432648143618490648043104210b263b372906240814031b263b3728491439192869183b2639362863281329271907181969286b37676839183867381637063936290628632763261326032)) = box12112_30_gram217_run0 := by decide +kernel

private def box12112_30_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram217_run0.bind (run row12112Orientation.signs 14 0x9461645154ba61949164b563b4635463b43264814361849064804310))).map Grid.toRows)
private def box12112_30_gram217_run32 : Option (Grid 12) := box12112_30_gram217_run32Rows.map Grid.ofRows
private theorem box12112_30_gram217_run32_eq : (box12112_30_gram217_run0.bind (run row12112Orientation.signs 14 0x9461645154ba61949164b563b4635463b43264814361849064804310)) = box12112_30_gram217_run32 := by decide +kernel

private theorem box12112_30_gram217_run : box12112_30_gram216_left.bind (run row12112Orientation.signs 46 0x9461645154ba61949164b563b4635463b432648143618490648043104210b263b372906240814031b263b3728491439192869183b2639362863281329271907181969286b37676839183867381637063936290628632763261326032) = box12112_30_gram217_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x9461645154ba61949164b563b4635463b432648143618490648043104210b263b372906240814031b263b3728491439192869183b2639362863281329271907181969286b37676839183867381637063936290628632763261326032 box12112_30_gram217_run0_eq (box12112_30_gram217_run32_eq)

def box12112_30_gram217 : Tree 12 := .close 46 0x9461645154ba61949164b563b4635463b432648143618490648043104210b263b372906240814031b263b3728491439192869183b2639362863281329271907181969286b37676839183867381637063936290628632763261326032
private theorem box12112_30_gram217_checked : box12112_30_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram216_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram217_run (by decide +kernel)

private def box12112_30_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram216_right.bind (run row12112Orientation.signs 32 0x21b4b19442b3b4634263b972b372b432b132648143618490648043104210b263b163b37240814031b263b372849143919071b263b37291729362813292869086b2638163806390628632b37686737063763261326032))).map Grid.toRows)
private def box12112_30_gram218_run0 : Option (Grid 12) := box12112_30_gram218_run0Rows.map Grid.ofRows
private theorem box12112_30_gram218_run0_eq : (box12112_30_gram216_right.bind (run row12112Orientation.signs 32 0x21b4b19442b3b4634263b972b372b432b132648143618490648043104210b263b163b37240814031b263b372849143919071b263b37291729362813292869086b2638163806390628632b37686737063763261326032)) = box12112_30_gram218_run0 := by decide +kernel

private def box12112_30_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram218_run0.bind (run row12112Orientation.signs 11 0x21b4b19442b3b4634263b972b372b432b13264814361))).map Grid.toRows)
private def box12112_30_gram218_run32 : Option (Grid 12) := box12112_30_gram218_run32Rows.map Grid.ofRows
private theorem box12112_30_gram218_run32_eq : (box12112_30_gram218_run0.bind (run row12112Orientation.signs 11 0x21b4b19442b3b4634263b972b372b432b13264814361)) = box12112_30_gram218_run32 := by decide +kernel

private theorem box12112_30_gram218_run : box12112_30_gram216_right.bind (run row12112Orientation.signs 43 0x21b4b19442b3b4634263b972b372b432b132648143618490648043104210b263b163b37240814031b263b372849143919071b263b37291729362813292869086b2638163806390628632b37686737063763261326032) = box12112_30_gram218_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x21b4b19442b3b4634263b972b372b432b132648143618490648043104210b263b163b37240814031b263b372849143919071b263b37291729362813292869086b2638163806390628632b37686737063763261326032 box12112_30_gram218_run0_eq (box12112_30_gram218_run32_eq)

def box12112_30_gram218 : Tree 12 := .close 43 0x21b4b19442b3b4634263b972b372b432b132648143618490648043104210b263b163b37240814031b263b372849143919071b263b37291729362813292869086b2638163806390628632b37686737063763261326032
private theorem box12112_30_gram218_checked : box12112_30_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram216_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram218_run (by decide +kernel)

def box12112_30_gram216 : Tree 12 := .split 9 0x713292719286728386528632713251322130 3 6 (-19252040791285) box12112_30_gram217 box12112_30_gram218
private theorem box12112_30_gram216_checked : box12112_30_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram212_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram216_run box12112_30_gram216_left_eq box12112_30_gram216_right_eq box12112_30_gram217_checked box12112_30_gram218_checked

def box12112_30_gram212 : Tree 12 := .split 0 0x0 2 3 (35853926302227) box12112_30_gram213 box12112_30_gram216
private theorem box12112_30_gram212_checked : box12112_30_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram200_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram212_run box12112_30_gram212_left_eq box12112_30_gram212_right_eq box12112_30_gram213_checked box12112_30_gram216_checked

def box12112_30_gram200 : Tree 12 := .split 1 0x8673 2 8 (-153377337276482) box12112_30_gram201 box12112_30_gram212
theorem box12112_30_gram200_checked : box12112_30_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram199_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram200_run box12112_30_gram200_left_eq box12112_30_gram200_right_eq box12112_30_gram201_checked box12112_30_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
