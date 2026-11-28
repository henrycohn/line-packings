module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box12.Bounds

/-! # Gram checks for row 11132 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11132_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4))).map Grid.toRows)
private def box11132_12_gram26_run0 : Option (Grid 12) := box11132_12_gram26_run0Rows.map Grid.ofRows
private theorem box11132_12_gram26_run0_eq : (box11132_12_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4)) = box11132_12_gram26_run0 := by decide +kernel

private theorem box11132_12_gram26_run : box11132_12_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4) = box11132_12_gram26_run0 :=
  box11132_12_gram26_run0_eq

private def box11132_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram26_run0 0 0 3 4 (81116106032470) false).map Grid.toRows)
private def box11132_12_gram26_left : Option (Grid 12) := box11132_12_gram26_leftRows.map Grid.ofRows
private theorem box11132_12_gram26_left_eq : splitChild? row11132Orientation.signs box11132_12_gram26_run0 0 0 3 4 (81116106032470) false = box11132_12_gram26_left := by decide +kernel

private def box11132_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram26_run0 0 0 3 4 (81116106032470) true).map Grid.toRows)
private def box11132_12_gram26_right : Option (Grid 12) := box11132_12_gram26_rightRows.map Grid.ofRows
private theorem box11132_12_gram26_right_eq : splitChild? row11132Orientation.signs box11132_12_gram26_run0 0 0 3 4 (81116106032470) true = box11132_12_gram26_right := by decide +kernel

private theorem box11132_12_gram27_run : box11132_12_gram26_left.bind (run row11132Orientation.signs 0 0x0) = box11132_12_gram26_left :=
  run_from_zero row11132Orientation.signs 0 box11132_12_gram26_left

private def box11132_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram26_left 0 0 4 7 (-89529301071551) false).map Grid.toRows)
private def box11132_12_gram27_left : Option (Grid 12) := box11132_12_gram27_leftRows.map Grid.ofRows
private theorem box11132_12_gram27_left_eq : splitChild? row11132Orientation.signs box11132_12_gram26_left 0 0 4 7 (-89529301071551) false = box11132_12_gram27_left := by decide +kernel

private def box11132_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram26_left 0 0 4 7 (-89529301071551) true).map Grid.toRows)
private def box11132_12_gram27_right : Option (Grid 12) := box11132_12_gram27_rightRows.map Grid.ofRows
private theorem box11132_12_gram27_right_eq : splitChild? row11132Orientation.signs box11132_12_gram26_left 0 0 4 7 (-89529301071551) true = box11132_12_gram27_right := by decide +kernel

private def box11132_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram27_left.bind (run row11132Orientation.signs 1 0x7264))).map Grid.toRows)
private def box11132_12_gram28_run0 : Option (Grid 12) := box11132_12_gram28_run0Rows.map Grid.ofRows
private theorem box11132_12_gram28_run0_eq : (box11132_12_gram27_left.bind (run row11132Orientation.signs 1 0x7264)) = box11132_12_gram28_run0 := by decide +kernel

private theorem box11132_12_gram28_run : box11132_12_gram27_left.bind (run row11132Orientation.signs 1 0x7264) = box11132_12_gram28_run0 :=
  box11132_12_gram28_run0_eq

private def box11132_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram28_run0 0 0 3 4 (53852133758464) false).map Grid.toRows)
private def box11132_12_gram28_left : Option (Grid 12) := box11132_12_gram28_leftRows.map Grid.ofRows
private theorem box11132_12_gram28_left_eq : splitChild? row11132Orientation.signs box11132_12_gram28_run0 0 0 3 4 (53852133758464) false = box11132_12_gram28_left := by decide +kernel

private def box11132_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram28_run0 0 0 3 4 (53852133758464) true).map Grid.toRows)
private def box11132_12_gram28_right : Option (Grid 12) := box11132_12_gram28_rightRows.map Grid.ofRows
private theorem box11132_12_gram28_right_eq : splitChild? row11132Orientation.signs box11132_12_gram28_run0 0 0 3 4 (53852133758464) true = box11132_12_gram28_right := by decide +kernel

private theorem box11132_12_gram29_run : box11132_12_gram28_left.bind (run row11132Orientation.signs 0 0x0) = box11132_12_gram28_left :=
  run_from_zero row11132Orientation.signs 0 box11132_12_gram28_left

private def box11132_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram28_left 0 0 4 7 (-109372842547733) false).map Grid.toRows)
private def box11132_12_gram29_left : Option (Grid 12) := box11132_12_gram29_leftRows.map Grid.ofRows
private theorem box11132_12_gram29_left_eq : splitChild? row11132Orientation.signs box11132_12_gram28_left 0 0 4 7 (-109372842547733) false = box11132_12_gram29_left := by decide +kernel

private def box11132_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram28_left 0 0 4 7 (-109372842547733) true).map Grid.toRows)
private def box11132_12_gram29_right : Option (Grid 12) := box11132_12_gram29_rightRows.map Grid.ofRows
private theorem box11132_12_gram29_right_eq : splitChild? row11132Orientation.signs box11132_12_gram28_left 0 0 4 7 (-109372842547733) true = box11132_12_gram29_right := by decide +kernel

private def box11132_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram29_left.bind (run row11132Orientation.signs 9 0x82b58574a964b25454a7a674917497648743))).map Grid.toRows)
private def box11132_12_gram30_run0 : Option (Grid 12) := box11132_12_gram30_run0Rows.map Grid.ofRows
private theorem box11132_12_gram30_run0_eq : (box11132_12_gram29_left.bind (run row11132Orientation.signs 9 0x82b58574a964b25454a7a674917497648743)) = box11132_12_gram30_run0 := by decide +kernel

private theorem box11132_12_gram30_run : box11132_12_gram29_left.bind (run row11132Orientation.signs 9 0x82b58574a964b25454a7a674917497648743) = box11132_12_gram30_run0 :=
  box11132_12_gram30_run0_eq

private def box11132_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram30_run0 0 0 3 4 (40220147621461) false).map Grid.toRows)
private def box11132_12_gram30_left : Option (Grid 12) := box11132_12_gram30_leftRows.map Grid.ofRows
private theorem box11132_12_gram30_left_eq : splitChild? row11132Orientation.signs box11132_12_gram30_run0 0 0 3 4 (40220147621461) false = box11132_12_gram30_left := by decide +kernel

private def box11132_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram30_run0 0 0 3 4 (40220147621461) true).map Grid.toRows)
private def box11132_12_gram30_right : Option (Grid 12) := box11132_12_gram30_rightRows.map Grid.ofRows
private theorem box11132_12_gram30_right_eq : splitChild? row11132Orientation.signs box11132_12_gram30_run0 0 0 3 4 (40220147621461) true = box11132_12_gram30_right := by decide +kernel

private def box11132_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram30_left.bind (run row11132Orientation.signs 17 0x6321213032a863a7a27682b5a37482743274b254724332405487a387728487434031))).map Grid.toRows)
private def box11132_12_gram31_run0 : Option (Grid 12) := box11132_12_gram31_run0Rows.map Grid.ofRows
private theorem box11132_12_gram31_run0_eq : (box11132_12_gram30_left.bind (run row11132Orientation.signs 17 0x6321213032a863a7a27682b5a37482743274b254724332405487a387728487434031)) = box11132_12_gram31_run0 := by decide +kernel

private theorem box11132_12_gram31_run : box11132_12_gram30_left.bind (run row11132Orientation.signs 17 0x6321213032a863a7a27682b5a37482743274b254724332405487a387728487434031) = box11132_12_gram31_run0 :=
  box11132_12_gram31_run0_eq

def box11132_12_gram31 : Tree 12 := .close 17 0x6321213032a863a7a27682b5a37482743274b254724332405487a387728487434031
private theorem box11132_12_gram31_checked : box11132_12_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram31_run (by decide +kernel)

private def box11132_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram30_right.bind (run row11132Orientation.signs 32 0xb1a5ba75b765b694b194a1649164b493b6835163b75386437543a143514354a2b352653261328621ba80b480a2803240213084b953a832a8b39898a793a763a7a097427682b5b0a5ba8550848574a3745374a364b254874372439043804354a2a382a082b05253403240532084b950a898a75487a276427682b58574937463749364b254874382437243804354a250a2a042324084b998a763a7a0975487a387a2764276874372437043324084b993b898a77084874390414031))).map Grid.toRows)
private def box11132_12_gram32_run0 : Option (Grid 12) := box11132_12_gram32_run0Rows.map Grid.ofRows
private theorem box11132_12_gram32_run0_eq : (box11132_12_gram30_right.bind (run row11132Orientation.signs 32 0xb1a5ba75b765b694b194a1649164b493b6835163b75386437543a143514354a2b352653261328621ba80b480a2803240213084b953a832a8b39898a793a763a7a097427682b5b0a5ba8550848574a3745374a364b254874372439043804354a2a382a082b05253403240532084b950a898a75487a276427682b58574937463749364b254874382437243804354a250a2a042324084b998a763a7a0975487a387a2764276874372437043324084b993b898a77084874390414031)) = box11132_12_gram32_run0 := by decide +kernel

private def box11132_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram32_run0.bind (run row11132Orientation.signs 32 0xb1a5ba75b765b694b194a1649164b493b6835163b75386437543a143514354a2b352653261328621ba80b480a2803240213084b953a832a8b39898a793a763a7a097427682b5b0a5ba8550848574a3745374a364b254874372439043804354a2a382a082b05253403240532084b950a898a75487a276427682b5))).map Grid.toRows)
private def box11132_12_gram32_run32 : Option (Grid 12) := box11132_12_gram32_run32Rows.map Grid.ofRows
private theorem box11132_12_gram32_run32_eq : (box11132_12_gram32_run0.bind (run row11132Orientation.signs 32 0xb1a5ba75b765b694b194a1649164b493b6835163b75386437543a143514354a2b352653261328621ba80b480a2803240213084b953a832a8b39898a793a763a7a097427682b5b0a5ba8550848574a3745374a364b254874372439043804354a2a382a082b05253403240532084b950a898a75487a276427682b5)) = box11132_12_gram32_run32 := by decide +kernel

private def box11132_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram32_run32.bind (run row11132Orientation.signs 29 0xb1a5ba75b765b694b194a1649164b493b6835163b75386437543a143514354a2b352653261328621ba80b480a2803240213084b953a832a8b398))).map Grid.toRows)
private def box11132_12_gram32_run64 : Option (Grid 12) := box11132_12_gram32_run64Rows.map Grid.ofRows
private theorem box11132_12_gram32_run64_eq : (box11132_12_gram32_run32.bind (run row11132Orientation.signs 29 0xb1a5ba75b765b694b194a1649164b493b6835163b75386437543a143514354a2b352653261328621ba80b480a2803240213084b953a832a8b398)) = box11132_12_gram32_run64 := by decide +kernel

private theorem box11132_12_gram32_run : box11132_12_gram30_right.bind (run row11132Orientation.signs 93 0xb1a5ba75b765b694b194a1649164b493b6835163b75386437543a143514354a2b352653261328621ba80b480a2803240213084b953a832a8b39898a793a763a7a097427682b5b0a5ba8550848574a3745374a364b254874372439043804354a2a382a082b05253403240532084b950a898a75487a276427682b58574937463749364b254874382437243804354a250a2a042324084b998a763a7a0975487a387a2764276874372437043324084b993b898a77084874390414031) = box11132_12_gram32_run64 :=
  run_from_eq row11132Orientation.signs 32 61 0xb1a5ba75b765b694b194a1649164b493b6835163b75386437543a143514354a2b352653261328621ba80b480a2803240213084b953a832a8b39898a793a763a7a097427682b5b0a5ba8550848574a3745374a364b254874372439043804354a2a382a082b05253403240532084b950a898a75487a276427682b58574937463749364b254874382437243804354a250a2a042324084b998a763a7a0975487a387a2764276874372437043324084b993b898a77084874390414031 box11132_12_gram32_run0_eq (run_from_eq row11132Orientation.signs 32 29 0xb1a5ba75b765b694b194a1649164b493b6835163b75386437543a143514354a2b352653261328621ba80b480a2803240213084b953a832a8b39898a793a763a7a097427682b5b0a5ba8550848574a3745374a364b254874372439043804354a2a382a082b05253403240532084b950a898a75487a276427682b5 box11132_12_gram32_run32_eq (box11132_12_gram32_run64_eq))

def box11132_12_gram32 : Tree 12 := .close 93 0xb1a5ba75b765b694b194a1649164b493b6835163b75386437543a143514354a2b352653261328621ba80b480a2803240213084b953a832a8b39898a793a763a7a097427682b5b0a5ba8550848574a3745374a364b254874372439043804354a2a382a082b05253403240532084b950a898a75487a276427682b58574937463749364b254874382437243804354a250a2a042324084b998a763a7a0975487a387a2764276874372437043324084b993b898a77084874390414031
private theorem box11132_12_gram32_checked : box11132_12_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram32_run (by decide +kernel)

def box11132_12_gram30 : Tree 12 := .split 9 0x82b58574a964b25454a7a674917497648743 3 4 (40220147621461) box11132_12_gram31 box11132_12_gram32
private theorem box11132_12_gram30_checked : box11132_12_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram30_run box11132_12_gram30_left_eq box11132_12_gram30_right_eq box11132_12_gram31_checked box11132_12_gram32_checked

private def box11132_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram29_right.bind (run row11132Orientation.signs 8 0x934193a7a38793849174976487548743))).map Grid.toRows)
private def box11132_12_gram33_run0 : Option (Grid 12) := box11132_12_gram33_run0Rows.map Grid.ofRows
private theorem box11132_12_gram33_run0_eq : (box11132_12_gram29_right.bind (run row11132Orientation.signs 8 0x934193a7a38793849174976487548743)) = box11132_12_gram33_run0 := by decide +kernel

private theorem box11132_12_gram33_run : box11132_12_gram29_right.bind (run row11132Orientation.signs 8 0x934193a7a38793849174976487548743) = box11132_12_gram33_run0 :=
  box11132_12_gram33_run0_eq

def box11132_12_gram33 : Tree 12 := .close 8 0x934193a7a38793849174976487548743
private theorem box11132_12_gram33_checked : box11132_12_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram33_run (by decide +kernel)

def box11132_12_gram29 : Tree 12 := .split 0 0x0 4 7 (-109372842547733) box11132_12_gram30 box11132_12_gram33
private theorem box11132_12_gram29_checked : box11132_12_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram29_run box11132_12_gram29_left_eq box11132_12_gram29_right_eq box11132_12_gram30_checked box11132_12_gram33_checked

private def box11132_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram28_right.bind (run row11132Orientation.signs 3 0x824032404031))).map Grid.toRows)
private def box11132_12_gram34_run0 : Option (Grid 12) := box11132_12_gram34_run0Rows.map Grid.ofRows
private theorem box11132_12_gram34_run0_eq : (box11132_12_gram28_right.bind (run row11132Orientation.signs 3 0x824032404031)) = box11132_12_gram34_run0 := by decide +kernel

private theorem box11132_12_gram34_run : box11132_12_gram28_right.bind (run row11132Orientation.signs 3 0x824032404031) = box11132_12_gram34_run0 :=
  box11132_12_gram34_run0_eq

private def box11132_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram34_run0 0 0 4 7 (-109372842547733) false).map Grid.toRows)
private def box11132_12_gram34_left : Option (Grid 12) := box11132_12_gram34_leftRows.map Grid.ofRows
private theorem box11132_12_gram34_left_eq : splitChild? row11132Orientation.signs box11132_12_gram34_run0 0 0 4 7 (-109372842547733) false = box11132_12_gram34_left := by decide +kernel

private def box11132_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram34_run0 0 0 4 7 (-109372842547733) true).map Grid.toRows)
private def box11132_12_gram34_right : Option (Grid 12) := box11132_12_gram34_rightRows.map Grid.ofRows
private theorem box11132_12_gram34_right_eq : splitChild? row11132Orientation.signs box11132_12_gram34_run0 0 0 4 7 (-109372842547733) true = box11132_12_gram34_right := by decide +kernel

private def box11132_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram34_left.bind (run row11132Orientation.signs 7 0x84b998a7a96486a7a67497648743))).map Grid.toRows)
private def box11132_12_gram35_run0 : Option (Grid 12) := box11132_12_gram35_run0Rows.map Grid.ofRows
private theorem box11132_12_gram35_run0_eq : (box11132_12_gram34_left.bind (run row11132Orientation.signs 7 0x84b998a7a96486a7a67497648743)) = box11132_12_gram35_run0 := by decide +kernel

private theorem box11132_12_gram35_run : box11132_12_gram34_left.bind (run row11132Orientation.signs 7 0x84b998a7a96486a7a67497648743) = box11132_12_gram35_run0 :=
  box11132_12_gram35_run0_eq

private def box11132_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram35_run0 0 0 3 4 (67484119895467) false).map Grid.toRows)
private def box11132_12_gram35_left : Option (Grid 12) := box11132_12_gram35_leftRows.map Grid.ofRows
private theorem box11132_12_gram35_left_eq : splitChild? row11132Orientation.signs box11132_12_gram35_run0 0 0 3 4 (67484119895467) false = box11132_12_gram35_left := by decide +kernel

private def box11132_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram35_run0 0 0 3 4 (67484119895467) true).map Grid.toRows)
private def box11132_12_gram35_right : Option (Grid 12) := box11132_12_gram35_rightRows.map Grid.ofRows
private theorem box11132_12_gram35_right_eq : splitChild? row11132Orientation.signs box11132_12_gram35_run0 0 0 3 4 (67484119895467) true = box11132_12_gram35_right := by decide +kernel

private def box11132_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram35_left.bind (run row11132Orientation.signs 23 0x84b9b48282b585748743b243824084b9b498b39898a793648743804384b998a793848743324084b998a787434031))).map Grid.toRows)
private def box11132_12_gram36_run0 : Option (Grid 12) := box11132_12_gram36_run0Rows.map Grid.ofRows
private theorem box11132_12_gram36_run0_eq : (box11132_12_gram35_left.bind (run row11132Orientation.signs 23 0x84b9b48282b585748743b243824084b9b498b39898a793648743804384b998a793848743324084b998a787434031)) = box11132_12_gram36_run0 := by decide +kernel

private theorem box11132_12_gram36_run : box11132_12_gram35_left.bind (run row11132Orientation.signs 23 0x84b9b48282b585748743b243824084b9b498b39898a793648743804384b998a793848743324084b998a787434031) = box11132_12_gram36_run0 :=
  box11132_12_gram36_run0_eq

def box11132_12_gram36 : Tree 12 := .close 23 0x84b9b48282b585748743b243824084b9b498b39898a793648743804384b998a793848743324084b998a787434031
private theorem box11132_12_gram36_checked : box11132_12_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram36_run (by decide +kernel)

private def box11132_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram35_right.bind (run row11132Orientation.signs 17 0xb243b498b398984090749064324084b993b898a7b384708460849364874386434031))).map Grid.toRows)
private def box11132_12_gram37_run0 : Option (Grid 12) := box11132_12_gram37_run0Rows.map Grid.ofRows
private theorem box11132_12_gram37_run0_eq : (box11132_12_gram35_right.bind (run row11132Orientation.signs 17 0xb243b498b398984090749064324084b993b898a7b384708460849364874386434031)) = box11132_12_gram37_run0 := by decide +kernel

private theorem box11132_12_gram37_run : box11132_12_gram35_right.bind (run row11132Orientation.signs 17 0xb243b498b398984090749064324084b993b898a7b384708460849364874386434031) = box11132_12_gram37_run0 :=
  box11132_12_gram37_run0_eq

private def box11132_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram37_run0 0 0 4 7 (-119294613285824) false).map Grid.toRows)
private def box11132_12_gram37_left : Option (Grid 12) := box11132_12_gram37_leftRows.map Grid.ofRows
private theorem box11132_12_gram37_left_eq : splitChild? row11132Orientation.signs box11132_12_gram37_run0 0 0 4 7 (-119294613285824) false = box11132_12_gram37_left := by decide +kernel

private def box11132_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram37_run0 0 0 4 7 (-119294613285824) true).map Grid.toRows)
private def box11132_12_gram37_right : Option (Grid 12) := box11132_12_gram37_rightRows.map Grid.ofRows
private theorem box11132_12_gram37_right_eq : splitChild? row11132Orientation.signs box11132_12_gram37_run0 0 0 4 7 (-119294613285824) true = box11132_12_gram37_right := by decide +kernel

private def box11132_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram37_left.bind (run row11132Orientation.signs 9 0x84b9b482824084b998a782b5857497648743))).map Grid.toRows)
private def box11132_12_gram38_run0 : Option (Grid 12) := box11132_12_gram38_run0Rows.map Grid.ofRows
private theorem box11132_12_gram38_run0_eq : (box11132_12_gram37_left.bind (run row11132Orientation.signs 9 0x84b9b482824084b998a782b5857497648743)) = box11132_12_gram38_run0 := by decide +kernel

private theorem box11132_12_gram38_run : box11132_12_gram37_left.bind (run row11132Orientation.signs 9 0x84b9b482824084b998a782b5857497648743) = box11132_12_gram38_run0 :=
  box11132_12_gram38_run0_eq

def box11132_12_gram38 : Tree 12 := .close 9 0x84b9b482824084b998a782b5857497648743
private theorem box11132_12_gram38_checked : box11132_12_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram38_run (by decide +kernel)

private def box11132_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram37_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a7427682b5857497647240))).map Grid.toRows)
private def box11132_12_gram39_run0 : Option (Grid 12) := box11132_12_gram39_run0Rows.map Grid.ofRows
private theorem box11132_12_gram39_run0_eq : (box11132_12_gram37_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a7427682b5857497647240)) = box11132_12_gram39_run0 := by decide +kernel

private theorem box11132_12_gram39_run : box11132_12_gram37_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a7427682b5857497647240) = box11132_12_gram39_run0 :=
  box11132_12_gram39_run0_eq

def box11132_12_gram39 : Tree 12 := .close 10 0x84b9b482824084b998a7427682b5857497647240
private theorem box11132_12_gram39_checked : box11132_12_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram39_run (by decide +kernel)

def box11132_12_gram37 : Tree 12 := .split 17 0xb243b498b398984090749064324084b993b898a7b384708460849364874386434031 4 7 (-119294613285824) box11132_12_gram38 box11132_12_gram39
private theorem box11132_12_gram37_checked : box11132_12_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box11132_12_gram37_run box11132_12_gram37_left_eq box11132_12_gram37_right_eq box11132_12_gram38_checked box11132_12_gram39_checked

def box11132_12_gram35 : Tree 12 := .split 7 0x84b998a7a96486a7a67497648743 3 4 (67484119895467) box11132_12_gram36 box11132_12_gram37
private theorem box11132_12_gram35_checked : box11132_12_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram35_run box11132_12_gram35_left_eq box11132_12_gram35_right_eq box11132_12_gram36_checked box11132_12_gram37_checked

private def box11132_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram34_right.bind (run row11132Orientation.signs 32 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052903184a0b480a340324053a8b39898a7b497a397a0974276b06572a460a49184508493745374b25487a3b493b78365a254a2a082b352b052903184a082a0a340324053a8b39898a7a397a097a276427682b5937572a4918450845374b25487a354a250a29062604284a08540a340534053a7a397a097a276427672a49274724354a293a260a250a29062604298a795a7a397a097a276427672a492746074a964724370435362a342704260329341904154a7427672a4a6749174976472438740))).map Grid.toRows)
private def box11132_12_gram40_run0 : Option (Grid 12) := box11132_12_gram40_run0Rows.map Grid.ofRows
private theorem box11132_12_gram40_run0_eq : (box11132_12_gram34_right.bind (run row11132Orientation.signs 32 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052903184a0b480a340324053a8b39898a7b497a397a0974276b06572a460a49184508493745374b25487a3b493b78365a254a2a082b352b052903184a082a0a340324053a8b39898a7a397a097a276427682b5937572a4918450845374b25487a354a250a29062604284a08540a340534053a7a397a097a276427672a49274724354a293a260a250a29062604298a795a7a397a097a276427672a492746074a964724370435362a342704260329341904154a7427672a4a6749174976472438740)) = box11132_12_gram40_run0 := by decide +kernel

private def box11132_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram40_run0.bind (run row11132Orientation.signs 32 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052903184a0b480a340324053a8b39898a7b497a397a0974276b06572a460a49184508493745374b25487a3b493b78365a254a2a082b352b052903184a082a0a340324053a8b39898a7a397a097a276427682b5937572a4918450845374b25487a354a250a29062604284a08540a340534053a7a397a097a276427672a492747243))).map Grid.toRows)
private def box11132_12_gram40_run32 : Option (Grid 12) := box11132_12_gram40_run32Rows.map Grid.ofRows
private theorem box11132_12_gram40_run32_eq : (box11132_12_gram40_run0.bind (run row11132Orientation.signs 32 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052903184a0b480a340324053a8b39898a7b497a397a0974276b06572a460a49184508493745374b25487a3b493b78365a254a2a082b352b052903184a082a0a340324053a8b39898a7a397a097a276427682b5937572a4918450845374b25487a354a250a29062604284a08540a340534053a7a397a097a276427672a492747243)) = box11132_12_gram40_run32 := by decide +kernel

private def box11132_12_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram40_run32.bind (run row11132Orientation.signs 32 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052903184a0b480a340324053a8b39898a7b497a397a0974276b06572a460a49184508493745374b25487a3b493b78365a254a2a082b352b052903184a082a0a340))).map Grid.toRows)
private def box11132_12_gram40_run64 : Option (Grid 12) := box11132_12_gram40_run64Rows.map Grid.ofRows
private theorem box11132_12_gram40_run64_eq : (box11132_12_gram40_run32.bind (run row11132Orientation.signs 32 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052903184a0b480a340324053a8b39898a7b497a397a0974276b06572a460a49184508493745374b25487a3b493b78365a254a2a082b352b052903184a082a0a340)) = box11132_12_gram40_run64 := by decide +kernel

private def box11132_12_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram40_run64.bind (run row11132Orientation.signs 16 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052))).map Grid.toRows)
private def box11132_12_gram40_run96 : Option (Grid 12) := box11132_12_gram40_run96Rows.map Grid.ofRows
private theorem box11132_12_gram40_run96_eq : (box11132_12_gram40_run64.bind (run row11132Orientation.signs 16 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052)) = box11132_12_gram40_run96 := by decide +kernel

private theorem box11132_12_gram40_run : box11132_12_gram34_right.bind (run row11132Orientation.signs 112 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052903184a0b480a340324053a8b39898a7b497a397a0974276b06572a460a49184508493745374b25487a3b493b78365a254a2a082b352b052903184a082a0a340324053a8b39898a7a397a097a276427682b5937572a4918450845374b25487a354a250a29062604284a08540a340534053a7a397a097a276427672a49274724354a293a260a250a29062604298a795a7a397a097a276427672a492746074a964724370435362a342704260329341904154a7427672a4a6749174976472438740) = box11132_12_gram40_run96 :=
  run_from_eq row11132Orientation.signs 32 80 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052903184a0b480a340324053a8b39898a7b497a397a0974276b06572a460a49184508493745374b25487a3b493b78365a254a2a082b352b052903184a082a0a340324053a8b39898a7a397a097a276427682b5937572a4918450845374b25487a354a250a29062604284a08540a340534053a7a397a097a276427672a49274724354a293a260a250a29062604298a795a7a397a097a276427672a492746074a964724370435362a342704260329341904154a7427672a4a6749174976472438740 box11132_12_gram40_run0_eq (run_from_eq row11132Orientation.signs 32 48 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052903184a0b480a340324053a8b39898a7b497a397a0974276b06572a460a49184508493745374b25487a3b493b78365a254a2a082b352b052903184a082a0a340324053a8b39898a7a397a097a276427682b5937572a4918450845374b25487a354a250a29062604284a08540a340534053a7a397a097a276427672a492747243 box11132_12_gram40_run32_eq (run_from_eq row11132Orientation.signs 32 16 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052903184a0b480a340324053a8b39898a7b497a397a0974276b06572a460a49184508493745374b25487a3b493b78365a254a2a082b352b052903184a082a0a340 box11132_12_gram40_run64_eq (box11132_12_gram40_run96_eq)))

def box11132_12_gram40 : Tree 12 := .close 112 0x8174748387438143879198b084b998a787a3874391438143b0439043b352b052903184a0b480a340324053a8b39898a7b497a397a0974276b06572a460a49184508493745374b25487a3b493b78365a254a2a082b352b052903184a082a0a340324053a8b39898a7a397a097a276427682b5937572a4918450845374b25487a354a250a29062604284a08540a340534053a7a397a097a276427672a49274724354a293a260a250a29062604298a795a7a397a097a276427672a492746074a964724370435362a342704260329341904154a7427672a4a6749174976472438740
private theorem box11132_12_gram40_checked : box11132_12_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram40_run (by decide +kernel)

def box11132_12_gram34 : Tree 12 := .split 3 0x824032404031 4 7 (-109372842547733) box11132_12_gram35 box11132_12_gram40
private theorem box11132_12_gram34_checked : box11132_12_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box11132_12_gram34_run box11132_12_gram34_left_eq box11132_12_gram34_right_eq box11132_12_gram35_checked box11132_12_gram40_checked

def box11132_12_gram28 : Tree 12 := .split 1 0x7264 3 4 (53852133758464) box11132_12_gram29 box11132_12_gram34
private theorem box11132_12_gram28_checked : box11132_12_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram28_run box11132_12_gram28_left_eq box11132_12_gram28_right_eq box11132_12_gram29_checked box11132_12_gram34_checked

private def box11132_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram27_right.bind (run row11132Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11132_12_gram41_run0 : Option (Grid 12) := box11132_12_gram41_run0Rows.map Grid.ofRows
private theorem box11132_12_gram41_run0_eq : (box11132_12_gram27_right.bind (run row11132Orientation.signs 2 0xa065a674)) = box11132_12_gram41_run0 := by decide +kernel

private theorem box11132_12_gram41_run : box11132_12_gram27_right.bind (run row11132Orientation.signs 2 0xa065a674) = box11132_12_gram41_run0 :=
  box11132_12_gram41_run0_eq

def box11132_12_gram41 : Tree 12 := .close 2 0xa065a674
private theorem box11132_12_gram41_checked : box11132_12_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram41_run (by decide +kernel)

def box11132_12_gram27 : Tree 12 := .split 0 0x0 4 7 (-89529301071551) box11132_12_gram28 box11132_12_gram41
private theorem box11132_12_gram27_checked : box11132_12_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram27_run box11132_12_gram27_left_eq box11132_12_gram27_right_eq box11132_12_gram28_checked box11132_12_gram41_checked

private def box11132_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram26_right.bind (run row11132Orientation.signs 9 0x403143104031431040314310b38484314031))).map Grid.toRows)
private def box11132_12_gram42_run0 : Option (Grid 12) := box11132_12_gram42_run0Rows.map Grid.ofRows
private theorem box11132_12_gram42_run0_eq : (box11132_12_gram26_right.bind (run row11132Orientation.signs 9 0x403143104031431040314310b38484314031)) = box11132_12_gram42_run0 := by decide +kernel

private theorem box11132_12_gram42_run : box11132_12_gram26_right.bind (run row11132Orientation.signs 9 0x403143104031431040314310b38484314031) = box11132_12_gram42_run0 :=
  box11132_12_gram42_run0_eq

private def box11132_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram42_run0 0 0 4 7 (-89529301071551) false).map Grid.toRows)
private def box11132_12_gram42_left : Option (Grid 12) := box11132_12_gram42_leftRows.map Grid.ofRows
private theorem box11132_12_gram42_left_eq : splitChild? row11132Orientation.signs box11132_12_gram42_run0 0 0 4 7 (-89529301071551) false = box11132_12_gram42_left := by decide +kernel

private def box11132_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram42_run0 0 0 4 7 (-89529301071551) true).map Grid.toRows)
private def box11132_12_gram42_right : Option (Grid 12) := box11132_12_gram42_rightRows.map Grid.ofRows
private theorem box11132_12_gram42_right_eq : splitChild? row11132Orientation.signs box11132_12_gram42_run0 0 0 4 7 (-89529301071551) true = box11132_12_gram42_right := by decide +kernel

private def box11132_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram42_left.bind (run row11132Orientation.signs 7 0x7084936487438643403132404310))).map Grid.toRows)
private def box11132_12_gram43_run0 : Option (Grid 12) := box11132_12_gram43_run0Rows.map Grid.ofRows
private theorem box11132_12_gram43_run0_eq : (box11132_12_gram42_left.bind (run row11132Orientation.signs 7 0x7084936487438643403132404310)) = box11132_12_gram43_run0 := by decide +kernel

private theorem box11132_12_gram43_run : box11132_12_gram42_left.bind (run row11132Orientation.signs 7 0x7084936487438643403132404310) = box11132_12_gram43_run0 :=
  box11132_12_gram43_run0_eq

private def box11132_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram43_run0 0 0 4 7 (-109372842547733) false).map Grid.toRows)
private def box11132_12_gram43_left : Option (Grid 12) := box11132_12_gram43_leftRows.map Grid.ofRows
private theorem box11132_12_gram43_left_eq : splitChild? row11132Orientation.signs box11132_12_gram43_run0 0 0 4 7 (-109372842547733) false = box11132_12_gram43_left := by decide +kernel

private def box11132_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram43_run0 0 0 4 7 (-109372842547733) true).map Grid.toRows)
private def box11132_12_gram43_right : Option (Grid 12) := box11132_12_gram43_rightRows.map Grid.ofRows
private theorem box11132_12_gram43_right_eq : splitChild? row11132Orientation.signs box11132_12_gram43_run0 0 0 4 7 (-109372842547733) true = box11132_12_gram43_right := by decide +kernel

private def box11132_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram43_left.bind (run row11132Orientation.signs 32 0xb476b694b784b684b783b482b681824084b9b49882b5b284b1849864b2438143824084b9b498b39882a59384986484b998a7a2968574a96486a754a7a67497648743))).map Grid.toRows)
private def box11132_12_gram44_run0 : Option (Grid 12) := box11132_12_gram44_run0Rows.map Grid.ofRows
private theorem box11132_12_gram44_run0_eq : (box11132_12_gram43_left.bind (run row11132Orientation.signs 32 0xb476b694b784b684b783b482b681824084b9b49882b5b284b1849864b2438143824084b9b498b39882a59384986484b998a7a2968574a96486a754a7a67497648743)) = box11132_12_gram44_run0 := by decide +kernel

private def box11132_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram44_run0.bind (run row11132Orientation.signs 1 0xb476))).map Grid.toRows)
private def box11132_12_gram44_run32 : Option (Grid 12) := box11132_12_gram44_run32Rows.map Grid.ofRows
private theorem box11132_12_gram44_run32_eq : (box11132_12_gram44_run0.bind (run row11132Orientation.signs 1 0xb476)) = box11132_12_gram44_run32 := by decide +kernel

private theorem box11132_12_gram44_run : box11132_12_gram43_left.bind (run row11132Orientation.signs 33 0xb476b694b784b684b783b482b681824084b9b49882b5b284b1849864b2438143824084b9b498b39882a59384986484b998a7a2968574a96486a754a7a67497648743) = box11132_12_gram44_run32 :=
  run_from_eq row11132Orientation.signs 32 1 0xb476b694b784b684b783b482b681824084b9b49882b5b284b1849864b2438143824084b9b498b39882a59384986484b998a7a2968574a96486a754a7a67497648743 box11132_12_gram44_run0_eq (box11132_12_gram44_run32_eq)

def box11132_12_gram44 : Tree 12 := .close 33 0xb476b694b784b684b783b482b681824084b9b49882b5b284b1849864b2438143824084b9b498b39882a59384986484b998a7a2968574a96486a754a7a67497648743
private theorem box11132_12_gram44_checked : box11132_12_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram44_run (by decide +kernel)

private def box11132_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram43_right.bind (run row11132Orientation.signs 17 0x427672a450848574b25454a250a2a042a964a26486a754a74276a674917497647240))).map Grid.toRows)
private def box11132_12_gram45_run0 : Option (Grid 12) := box11132_12_gram45_run0Rows.map Grid.ofRows
private theorem box11132_12_gram45_run0_eq : (box11132_12_gram43_right.bind (run row11132Orientation.signs 17 0x427672a450848574b25454a250a2a042a964a26486a754a74276a674917497647240)) = box11132_12_gram45_run0 := by decide +kernel

private theorem box11132_12_gram45_run : box11132_12_gram43_right.bind (run row11132Orientation.signs 17 0x427672a450848574b25454a250a2a042a964a26486a754a74276a674917497647240) = box11132_12_gram45_run0 :=
  box11132_12_gram45_run0_eq

private def box11132_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram45_run0 0 0 3 4 (97820603046202) false).map Grid.toRows)
private def box11132_12_gram45_left : Option (Grid 12) := box11132_12_gram45_leftRows.map Grid.ofRows
private theorem box11132_12_gram45_left_eq : splitChild? row11132Orientation.signs box11132_12_gram45_run0 0 0 3 4 (97820603046202) false = box11132_12_gram45_left := by decide +kernel

private def box11132_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram45_run0 0 0 3 4 (97820603046202) true).map Grid.toRows)
private def box11132_12_gram45_right : Option (Grid 12) := box11132_12_gram45_rightRows.map Grid.ofRows
private theorem box11132_12_gram45_right_eq : splitChild? row11132Orientation.signs box11132_12_gram45_run0 0 0 3 4 (97820603046202) true = box11132_12_gram45_right := by decide +kernel

private def box11132_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram45_left.bind (run row11132Orientation.signs 32 0x90b898a787a3b043a382a3729062b052b49782b560a4508492747264b783b24354a2b74285403240b498b39898a74276b78350a298408740934082407240a097907470838043934190414031))).map Grid.toRows)
private def box11132_12_gram46_run0 : Option (Grid 12) := box11132_12_gram46_run0Rows.map Grid.ofRows
private theorem box11132_12_gram46_run0_eq : (box11132_12_gram45_left.bind (run row11132Orientation.signs 32 0x90b898a787a3b043a382a3729062b052b49782b560a4508492747264b783b24354a2b74285403240b498b39898a74276b78350a298408740934082407240a097907470838043934190414031)) = box11132_12_gram46_run0 := by decide +kernel

private def box11132_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram46_run0.bind (run row11132Orientation.signs 6 0x90b898a787a3b043a382a372))).map Grid.toRows)
private def box11132_12_gram46_run32 : Option (Grid 12) := box11132_12_gram46_run32Rows.map Grid.ofRows
private theorem box11132_12_gram46_run32_eq : (box11132_12_gram46_run0.bind (run row11132Orientation.signs 6 0x90b898a787a3b043a382a372)) = box11132_12_gram46_run32 := by decide +kernel

private theorem box11132_12_gram46_run : box11132_12_gram45_left.bind (run row11132Orientation.signs 38 0x90b898a787a3b043a382a3729062b052b49782b560a4508492747264b783b24354a2b74285403240b498b39898a74276b78350a298408740934082407240a097907470838043934190414031) = box11132_12_gram46_run32 :=
  run_from_eq row11132Orientation.signs 32 6 0x90b898a787a3b043a382a3729062b052b49782b560a4508492747264b783b24354a2b74285403240b498b39898a74276b78350a298408740934082407240a097907470838043934190414031 box11132_12_gram46_run0_eq (box11132_12_gram46_run32_eq)

def box11132_12_gram46 : Tree 12 := .close 38 0x90b898a787a3b043a382a3729062b052b49782b560a4508492747264b783b24354a2b74285403240b498b39898a74276b78350a298408740934082407240a097907470838043934190414031
private theorem box11132_12_gram46_checked : box11132_12_gram46.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram46_run (by decide +kernel)

private def box11132_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram45_right.bind (run row11132Orientation.signs 21 0xb094b08490748043b4829062b042403182404310b49882b56084867492749864b2548643b05284314031))).map Grid.toRows)
private def box11132_12_gram47_run0 : Option (Grid 12) := box11132_12_gram47_run0Rows.map Grid.ofRows
private theorem box11132_12_gram47_run0_eq : (box11132_12_gram45_right.bind (run row11132Orientation.signs 21 0xb094b08490748043b4829062b042403182404310b49882b56084867492749864b2548643b05284314031)) = box11132_12_gram47_run0 := by decide +kernel

private theorem box11132_12_gram47_run : box11132_12_gram45_right.bind (run row11132Orientation.signs 21 0xb094b08490748043b4829062b042403182404310b49882b56084867492749864b2548643b05284314031) = box11132_12_gram47_run0 :=
  box11132_12_gram47_run0_eq

def box11132_12_gram47 : Tree 12 := .close 21 0xb094b08490748043b4829062b042403182404310b49882b56084867492749864b2548643b05284314031
private theorem box11132_12_gram47_checked : box11132_12_gram47.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram47_run (by decide +kernel)

def box11132_12_gram45 : Tree 12 := .split 17 0x427672a450848574b25454a250a2a042a964a26486a754a74276a674917497647240 3 4 (97820603046202) box11132_12_gram46 box11132_12_gram47
private theorem box11132_12_gram45_checked : box11132_12_gram45.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box11132_12_gram45_run box11132_12_gram45_left_eq box11132_12_gram45_right_eq box11132_12_gram46_checked box11132_12_gram47_checked

def box11132_12_gram43 : Tree 12 := .split 7 0x7084936487438643403132404310 4 7 (-109372842547733) box11132_12_gram44 box11132_12_gram45
private theorem box11132_12_gram43_checked : box11132_12_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram43_run box11132_12_gram43_left_eq box11132_12_gram43_right_eq box11132_12_gram44_checked box11132_12_gram45_checked

private def box11132_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram42_right.bind (run row11132Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11132_12_gram48_run0 : Option (Grid 12) := box11132_12_gram48_run0Rows.map Grid.ofRows
private theorem box11132_12_gram48_run0_eq : (box11132_12_gram42_right.bind (run row11132Orientation.signs 2 0xa065a674)) = box11132_12_gram48_run0 := by decide +kernel

private theorem box11132_12_gram48_run : box11132_12_gram42_right.bind (run row11132Orientation.signs 2 0xa065a674) = box11132_12_gram48_run0 :=
  box11132_12_gram48_run0_eq

def box11132_12_gram48 : Tree 12 := .close 2 0xa065a674
private theorem box11132_12_gram48_checked : box11132_12_gram48.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram48_run (by decide +kernel)

def box11132_12_gram42 : Tree 12 := .split 9 0x403143104031431040314310b38484314031 4 7 (-89529301071551) box11132_12_gram43 box11132_12_gram48
private theorem box11132_12_gram42_checked : box11132_12_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box11132_12_gram42_run box11132_12_gram42_left_eq box11132_12_gram42_right_eq box11132_12_gram43_checked box11132_12_gram48_checked

def box11132_12_gram26 : Tree 12 := .split 2 0x547672a4 3 4 (81116106032470) box11132_12_gram27 box11132_12_gram42
theorem box11132_12_gram26_checked : box11132_12_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_12_gram26_run box11132_12_gram26_left_eq box11132_12_gram26_right_eq box11132_12_gram27_checked box11132_12_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
