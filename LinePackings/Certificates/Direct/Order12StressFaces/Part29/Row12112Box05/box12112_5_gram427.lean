module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_5_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram395_right.bind (run row12112Orientation.signs 14 0x32108652653221303210213032102130321021303210425372302130))).map Grid.toRows)
private def box12112_5_gram427_run0 : Option (Grid 12) := box12112_5_gram427_run0Rows.map Grid.ofRows
private theorem box12112_5_gram427_run0_eq : (box12112_5_gram395_right.bind (run row12112Orientation.signs 14 0x32108652653221303210213032102130321021303210425372302130)) = box12112_5_gram427_run0 := by decide +kernel

private theorem box12112_5_gram427_run : box12112_5_gram395_right.bind (run row12112Orientation.signs 14 0x32108652653221303210213032102130321021303210425372302130) = box12112_5_gram427_run0 :=
  box12112_5_gram427_run0_eq

private def box12112_5_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram427_run0 0 0 3 6 (59815841293924) false).map Grid.toRows)
private def box12112_5_gram427_left : Option (Grid 12) := box12112_5_gram427_leftRows.map Grid.ofRows
private theorem box12112_5_gram427_left_eq : splitChild? row12112Orientation.signs box12112_5_gram427_run0 0 0 3 6 (59815841293924) false = box12112_5_gram427_left := by decide +kernel

private def box12112_5_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram427_run0 0 0 3 6 (59815841293924) true).map Grid.toRows)
private def box12112_5_gram427_right : Option (Grid 12) := box12112_5_gram427_rightRows.map Grid.ofRows
private theorem box12112_5_gram427_right_eq : splitChild? row12112Orientation.signs box12112_5_gram427_run0 0 0 3 6 (59815841293924) true = box12112_5_gram427_right := by decide +kernel

private def box12112_5_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram427_left.bind (run row12112Orientation.signs 4 0x5132512050626032))).map Grid.toRows)
private def box12112_5_gram428_run0 : Option (Grid 12) := box12112_5_gram428_run0Rows.map Grid.ofRows
private theorem box12112_5_gram428_run0_eq : (box12112_5_gram427_left.bind (run row12112Orientation.signs 4 0x5132512050626032)) = box12112_5_gram428_run0 := by decide +kernel

private theorem box12112_5_gram428_run : box12112_5_gram427_left.bind (run row12112Orientation.signs 4 0x5132512050626032) = box12112_5_gram428_run0 :=
  box12112_5_gram428_run0_eq

private def box12112_5_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram428_run0 0 0 2 8 (-63442039038289) false).map Grid.toRows)
private def box12112_5_gram428_left : Option (Grid 12) := box12112_5_gram428_leftRows.map Grid.ofRows
private theorem box12112_5_gram428_left_eq : splitChild? row12112Orientation.signs box12112_5_gram428_run0 0 0 2 8 (-63442039038289) false = box12112_5_gram428_left := by decide +kernel

private def box12112_5_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram428_run0 0 0 2 8 (-63442039038289) true).map Grid.toRows)
private def box12112_5_gram428_right : Option (Grid 12) := box12112_5_gram428_rightRows.map Grid.ofRows
private theorem box12112_5_gram428_right_eq : splitChild? row12112Orientation.signs box12112_5_gram428_run0 0 0 2 8 (-63442039038289) true = box12112_5_gram428_right := by decide +kernel

private def box12112_5_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram428_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_5_gram429_run0 : Option (Grid 12) := box12112_5_gram429_run0Rows.map Grid.ofRows
private theorem box12112_5_gram429_run0_eq : (box12112_5_gram428_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_5_gram429_run0 := by decide +kernel

private theorem box12112_5_gram429_run : box12112_5_gram428_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_5_gram429_run0 :=
  box12112_5_gram429_run0_eq

private def box12112_5_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram429_run0 0 0 3 6 (35635783033026) false).map Grid.toRows)
private def box12112_5_gram429_left : Option (Grid 12) := box12112_5_gram429_leftRows.map Grid.ofRows
private theorem box12112_5_gram429_left_eq : splitChild? row12112Orientation.signs box12112_5_gram429_run0 0 0 3 6 (35635783033026) false = box12112_5_gram429_left := by decide +kernel

private def box12112_5_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram429_run0 0 0 3 6 (35635783033026) true).map Grid.toRows)
private def box12112_5_gram429_right : Option (Grid 12) := box12112_5_gram429_rightRows.map Grid.ofRows
private theorem box12112_5_gram429_right_eq : splitChild? row12112Orientation.signs box12112_5_gram429_run0 0 0 3 6 (35635783033026) true = box12112_5_gram429_right := by decide +kernel

private def box12112_5_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram429_left.bind (run row12112Orientation.signs 5 0xb263b162613260326130))).map Grid.toRows)
private def box12112_5_gram430_run0 : Option (Grid 12) := box12112_5_gram430_run0Rows.map Grid.ofRows
private theorem box12112_5_gram430_run0_eq : (box12112_5_gram429_left.bind (run row12112Orientation.signs 5 0xb263b162613260326130)) = box12112_5_gram430_run0 := by decide +kernel

private theorem box12112_5_gram430_run : box12112_5_gram429_left.bind (run row12112Orientation.signs 5 0xb263b162613260326130) = box12112_5_gram430_run0 :=
  box12112_5_gram430_run0_eq

private def box12112_5_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram430_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram430_left : Option (Grid 12) := box12112_5_gram430_leftRows.map Grid.ofRows
private theorem box12112_5_gram430_left_eq : splitChild? row12112Orientation.signs box12112_5_gram430_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram430_left := by decide +kernel

private def box12112_5_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram430_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram430_right : Option (Grid 12) := box12112_5_gram430_rightRows.map Grid.ofRows
private theorem box12112_5_gram430_right_eq : splitChild? row12112Orientation.signs box12112_5_gram430_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram430_right := by decide +kernel

private def box12112_5_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram430_left.bind (run row12112Orientation.signs 3 0x768372838132))).map Grid.toRows)
private def box12112_5_gram431_run0 : Option (Grid 12) := box12112_5_gram431_run0Rows.map Grid.ofRows
private theorem box12112_5_gram431_run0_eq : (box12112_5_gram430_left.bind (run row12112Orientation.signs 3 0x768372838132)) = box12112_5_gram431_run0 := by decide +kernel

private theorem box12112_5_gram431_run : box12112_5_gram430_left.bind (run row12112Orientation.signs 3 0x768372838132) = box12112_5_gram431_run0 :=
  box12112_5_gram431_run0_eq

private def box12112_5_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram431_run0 0 0 3 6 (23545753902577) false).map Grid.toRows)
private def box12112_5_gram431_left : Option (Grid 12) := box12112_5_gram431_leftRows.map Grid.ofRows
private theorem box12112_5_gram431_left_eq : splitChild? row12112Orientation.signs box12112_5_gram431_run0 0 0 3 6 (23545753902577) false = box12112_5_gram431_left := by decide +kernel

private def box12112_5_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram431_run0 0 0 3 6 (23545753902577) true).map Grid.toRows)
private def box12112_5_gram431_right : Option (Grid 12) := box12112_5_gram431_rightRows.map Grid.ofRows
private theorem box12112_5_gram431_right_eq : splitChild? row12112Orientation.signs box12112_5_gram431_run0 0 0 3 6 (23545753902577) true = box12112_5_gram431_right := by decide +kernel

private def box12112_5_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram431_left.bind (run row12112Orientation.signs 32 0xb387b873b863b263726381638063b3729071869061947683b2637263906380637063b37290718690648076b37683b263726380637063b3729362713292719071869076b37683b26380637063b3729071869076b3b263726390638063b3729362713270329271907181307683b2637263b372713286907683b263726390638063b37286907683b26372638063936292718690b376768372638063869076839063806390718690706393629271907176839183906370639362906265326032))).map Grid.toRows)
private def box12112_5_gram432_run0 : Option (Grid 12) := box12112_5_gram432_run0Rows.map Grid.ofRows
private theorem box12112_5_gram432_run0_eq : (box12112_5_gram431_left.bind (run row12112Orientation.signs 32 0xb387b873b863b263726381638063b3729071869061947683b2637263906380637063b37290718690648076b37683b263726380637063b3729362713292719071869076b37683b26380637063b3729071869076b3b263726390638063b3729362713270329271907181307683b2637263b372713286907683b263726390638063b37286907683b26372638063936292718690b376768372638063869076839063806390718690706393629271907176839183906370639362906265326032)) = box12112_5_gram432_run0 := by decide +kernel

private def box12112_5_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram432_run0.bind (run row12112Orientation.signs 32 0xb387b873b863b263726381638063b3729071869061947683b2637263906380637063b37290718690648076b37683b263726380637063b3729362713292719071869076b37683b26380637063b3729071869076b3b263726390638063b3729362713270329271907181307683b2637263b372713286907683b26372639063))).map Grid.toRows)
private def box12112_5_gram432_run32 : Option (Grid 12) := box12112_5_gram432_run32Rows.map Grid.ofRows
private theorem box12112_5_gram432_run32_eq : (box12112_5_gram432_run0.bind (run row12112Orientation.signs 32 0xb387b873b863b263726381638063b3729071869061947683b2637263906380637063b37290718690648076b37683b263726380637063b3729362713292719071869076b37683b26380637063b3729071869076b3b263726390638063b3729362713270329271907181307683b2637263b372713286907683b26372639063)) = box12112_5_gram432_run32 := by decide +kernel

private def box12112_5_gram432_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram432_run32.bind (run row12112Orientation.signs 31 0xb387b873b863b263726381638063b3729071869061947683b2637263906380637063b37290718690648076b37683b263726380637063b372936271329271))).map Grid.toRows)
private def box12112_5_gram432_run64 : Option (Grid 12) := box12112_5_gram432_run64Rows.map Grid.ofRows
private theorem box12112_5_gram432_run64_eq : (box12112_5_gram432_run32.bind (run row12112Orientation.signs 31 0xb387b873b863b263726381638063b3729071869061947683b2637263906380637063b37290718690648076b37683b263726380637063b372936271329271)) = box12112_5_gram432_run64 := by decide +kernel

private theorem box12112_5_gram432_run : box12112_5_gram431_left.bind (run row12112Orientation.signs 95 0xb387b873b863b263726381638063b3729071869061947683b2637263906380637063b37290718690648076b37683b263726380637063b3729362713292719071869076b37683b26380637063b3729071869076b3b263726390638063b3729362713270329271907181307683b2637263b372713286907683b263726390638063b37286907683b26372638063936292718690b376768372638063869076839063806390718690706393629271907176839183906370639362906265326032) = box12112_5_gram432_run64 :=
  run_from_eq row12112Orientation.signs 32 63 0xb387b873b863b263726381638063b3729071869061947683b2637263906380637063b37290718690648076b37683b263726380637063b3729362713292719071869076b37683b26380637063b3729071869076b3b263726390638063b3729362713270329271907181307683b2637263b372713286907683b263726390638063b37286907683b26372638063936292718690b376768372638063869076839063806390718690706393629271907176839183906370639362906265326032 box12112_5_gram432_run0_eq (run_from_eq row12112Orientation.signs 32 31 0xb387b873b863b263726381638063b3729071869061947683b2637263906380637063b37290718690648076b37683b263726380637063b3729362713292719071869076b37683b26380637063b3729071869076b3b263726390638063b3729362713270329271907181307683b2637263b372713286907683b26372639063 box12112_5_gram432_run32_eq (box12112_5_gram432_run64_eq))

private def box12112_5_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram432_run64 0 0 2 8 (-98805576993545) false).map Grid.toRows)
private def box12112_5_gram432_left : Option (Grid 12) := box12112_5_gram432_leftRows.map Grid.ofRows
private theorem box12112_5_gram432_left_eq : splitChild? row12112Orientation.signs box12112_5_gram432_run64 0 0 2 8 (-98805576993545) false = box12112_5_gram432_left := by decide +kernel

private def box12112_5_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram432_run64 0 0 2 8 (-98805576993545) true).map Grid.toRows)
private def box12112_5_gram432_right : Option (Grid 12) := box12112_5_gram432_rightRows.map Grid.ofRows
private theorem box12112_5_gram432_right_eq : splitChild? row12112Orientation.signs box12112_5_gram432_run64 0 0 2 8 (-98805576993545) true = box12112_5_gram432_right := by decide +kernel

private def box12112_5_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram432_left.bind (run row12112Orientation.signs 22 0xa1b2b1a2a1525132a2b1a251512051ba5386b1a5a1949183b563b263658251825082b1728632813271328690))).map Grid.toRows)
private def box12112_5_gram433_run0 : Option (Grid 12) := box12112_5_gram433_run0Rows.map Grid.ofRows
private theorem box12112_5_gram433_run0_eq : (box12112_5_gram432_left.bind (run row12112Orientation.signs 22 0xa1b2b1a2a1525132a2b1a251512051ba5386b1a5a1949183b563b263658251825082b1728632813271328690)) = box12112_5_gram433_run0 := by decide +kernel

private theorem box12112_5_gram433_run : box12112_5_gram432_left.bind (run row12112Orientation.signs 22 0xa1b2b1a2a1525132a2b1a251512051ba5386b1a5a1949183b563b263658251825082b1728632813271328690) = box12112_5_gram433_run0 :=
  box12112_5_gram433_run0_eq

def box12112_5_gram433 : Tree 12 := .close 22 0xa1b2b1a2a1525132a2b1a251512051ba5386b1a5a1949183b563b263658251825082b1728632813271328690
private theorem box12112_5_gram433_checked : box12112_5_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram432_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram433_run (by decide +kernel)

private def box12112_5_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram432_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5636582538291825182b17286328132))).map Grid.toRows)
private def box12112_5_gram434_run0 : Option (Grid 12) := box12112_5_gram434_run0Rows.map Grid.ofRows
private theorem box12112_5_gram434_run0_eq : (box12112_5_gram432_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5636582538291825182b17286328132)) = box12112_5_gram434_run0 := by decide +kernel

private theorem box12112_5_gram434_run : box12112_5_gram432_right.bind (run row12112Orientation.signs 10 0xb1a5a194b5636582538291825182b17286328132) = box12112_5_gram434_run0 :=
  box12112_5_gram434_run0_eq

def box12112_5_gram434 : Tree 12 := .close 10 0xb1a5a194b5636582538291825182b17286328132
private theorem box12112_5_gram434_checked : box12112_5_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram432_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram434_run (by decide +kernel)

def box12112_5_gram432 : Tree 12 := .split 95 0xb387b873b863b263726381638063b3729071869061947683b2637263906380637063b37290718690648076b37683b263726380637063b3729362713292719071869076b37683b26380637063b3729071869076b3b263726390638063b3729362713270329271907181307683b2637263b372713286907683b263726390638063b37286907683b26372638063936292718690b376768372638063869076839063806390718690706393629271907176839183906370639362906265326032 2 8 (-98805576993545) box12112_5_gram433 box12112_5_gram434
private theorem box12112_5_gram432_checked : box12112_5_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram431_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram432_run box12112_5_gram432_left_eq box12112_5_gram432_right_eq box12112_5_gram433_checked box12112_5_gram434_checked

private def box12112_5_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram431_right.bind (run row12112Orientation.signs 32 0x7683b263726380637063b372907186907132907176b37683b263726380637063b3727132869076b37683b26372638063b372907186907683b26372638063b372713286907683b2637263b372907186907683b2638063b37271328690b263726380638690b376768380638690806390718690706390717683918370639362906265326032))).map Grid.toRows)
private def box12112_5_gram435_run0 : Option (Grid 12) := box12112_5_gram435_run0Rows.map Grid.ofRows
private theorem box12112_5_gram435_run0_eq : (box12112_5_gram431_right.bind (run row12112Orientation.signs 32 0x7683b263726380637063b372907186907132907176b37683b263726380637063b3727132869076b37683b26372638063b372907186907683b26372638063b372713286907683b2637263b372907186907683b2638063b37271328690b263726380638690b376768380638690806390718690706390717683918370639362906265326032)) = box12112_5_gram435_run0 := by decide +kernel

private def box12112_5_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram435_run0.bind (run row12112Orientation.signs 32 0x7683b263726380637063b372907186907132907176b37683b263726380637063b3727132869076b37683b26372638063b372907186907683b26372638063b37271328690))).map Grid.toRows)
private def box12112_5_gram435_run32 : Option (Grid 12) := box12112_5_gram435_run32Rows.map Grid.ofRows
private theorem box12112_5_gram435_run32_eq : (box12112_5_gram435_run0.bind (run row12112Orientation.signs 32 0x7683b263726380637063b372907186907132907176b37683b263726380637063b3727132869076b37683b26372638063b372907186907683b26372638063b37271328690)) = box12112_5_gram435_run32 := by decide +kernel

private def box12112_5_gram435_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram435_run32.bind (run row12112Orientation.signs 2 0x7683b263))).map Grid.toRows)
private def box12112_5_gram435_run64 : Option (Grid 12) := box12112_5_gram435_run64Rows.map Grid.ofRows
private theorem box12112_5_gram435_run64_eq : (box12112_5_gram435_run32.bind (run row12112Orientation.signs 2 0x7683b263)) = box12112_5_gram435_run64 := by decide +kernel

private theorem box12112_5_gram435_run : box12112_5_gram431_right.bind (run row12112Orientation.signs 66 0x7683b263726380637063b372907186907132907176b37683b263726380637063b3727132869076b37683b26372638063b372907186907683b26372638063b372713286907683b2637263b372907186907683b2638063b37271328690b263726380638690b376768380638690806390718690706390717683918370639362906265326032) = box12112_5_gram435_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x7683b263726380637063b372907186907132907176b37683b263726380637063b3727132869076b37683b26372638063b372907186907683b26372638063b372713286907683b2637263b372907186907683b2638063b37271328690b263726380638690b376768380638690806390718690706390717683918370639362906265326032 box12112_5_gram435_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x7683b263726380637063b372907186907132907176b37683b263726380637063b3727132869076b37683b26372638063b372907186907683b26372638063b37271328690 box12112_5_gram435_run32_eq (box12112_5_gram435_run64_eq))

private def box12112_5_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram435_run64 0 0 2 8 (-98805576993545) false).map Grid.toRows)
private def box12112_5_gram435_left : Option (Grid 12) := box12112_5_gram435_leftRows.map Grid.ofRows
private theorem box12112_5_gram435_left_eq : splitChild? row12112Orientation.signs box12112_5_gram435_run64 0 0 2 8 (-98805576993545) false = box12112_5_gram435_left := by decide +kernel

private def box12112_5_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram435_run64 0 0 2 8 (-98805576993545) true).map Grid.toRows)
private def box12112_5_gram435_right : Option (Grid 12) := box12112_5_gram435_rightRows.map Grid.ofRows
private theorem box12112_5_gram435_right_eq : splitChild? row12112Orientation.signs box12112_5_gram435_run64 0 0 2 8 (-98805576993545) true = box12112_5_gram435_right := by decide +kernel

private def box12112_5_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram435_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563a9826582b372b1727132a2b19271a251869051205386b1a5a194728391837183b563b26372638063658290825082b372b17293628632813271329271907186908130))).map Grid.toRows)
private def box12112_5_gram436_run0 : Option (Grid 12) := box12112_5_gram436_run0Rows.map Grid.ofRows
private theorem box12112_5_gram436_run0_eq : (box12112_5_gram435_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563a9826582b372b1727132a2b19271a251869051205386b1a5a194728391837183b563b26372638063658290825082b372b17293628632813271329271907186908130)) = box12112_5_gram436_run0 := by decide +kernel

private def box12112_5_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram436_run0.bind (run row12112Orientation.signs 4 0xb1a5a194b563a982))).map Grid.toRows)
private def box12112_5_gram436_run32 : Option (Grid 12) := box12112_5_gram436_run32Rows.map Grid.ofRows
private theorem box12112_5_gram436_run32_eq : (box12112_5_gram436_run0.bind (run row12112Orientation.signs 4 0xb1a5a194b563a982)) = box12112_5_gram436_run32 := by decide +kernel

private theorem box12112_5_gram436_run : box12112_5_gram435_left.bind (run row12112Orientation.signs 36 0xb1a5a194b563a9826582b372b1727132a2b19271a251869051205386b1a5a194728391837183b563b26372638063658290825082b372b17293628632813271329271907186908130) = box12112_5_gram436_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a5a194b563a9826582b372b1727132a2b19271a251869051205386b1a5a194728391837183b563b26372638063658290825082b372b17293628632813271329271907186908130 box12112_5_gram436_run0_eq (box12112_5_gram436_run32_eq)

def box12112_5_gram436 : Tree 12 := .close 36 0xb1a5a194b563a9826582b372b1727132a2b19271a251869051205386b1a5a194728391837183b563b26372638063658290825082b372b17293628632813271329271907186908130
private theorem box12112_5_gram436_checked : box12112_5_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram435_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram436_run (by decide +kernel)

private def box12112_5_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram435_right.bind (run row12112Orientation.signs 9 0xb1a5a194b563658291825182b17286328132))).map Grid.toRows)
private def box12112_5_gram437_run0 : Option (Grid 12) := box12112_5_gram437_run0Rows.map Grid.ofRows
private theorem box12112_5_gram437_run0_eq : (box12112_5_gram435_right.bind (run row12112Orientation.signs 9 0xb1a5a194b563658291825182b17286328132)) = box12112_5_gram437_run0 := by decide +kernel

private theorem box12112_5_gram437_run : box12112_5_gram435_right.bind (run row12112Orientation.signs 9 0xb1a5a194b563658291825182b17286328132) = box12112_5_gram437_run0 :=
  box12112_5_gram437_run0_eq

def box12112_5_gram437 : Tree 12 := .close 9 0xb1a5a194b563658291825182b17286328132
private theorem box12112_5_gram437_checked : box12112_5_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram435_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram437_run (by decide +kernel)

def box12112_5_gram435 : Tree 12 := .split 66 0x7683b263726380637063b372907186907132907176b37683b263726380637063b3727132869076b37683b26372638063b372907186907683b26372638063b372713286907683b2637263b372907186907683b2638063b37271328690b263726380638690b376768380638690806390718690706390717683918370639362906265326032 2 8 (-98805576993545) box12112_5_gram436 box12112_5_gram437
private theorem box12112_5_gram435_checked : box12112_5_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram431_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram435_run box12112_5_gram435_left_eq box12112_5_gram435_right_eq box12112_5_gram436_checked box12112_5_gram437_checked

def box12112_5_gram431 : Tree 12 := .split 3 0x768372838132 3 6 (23545753902577) box12112_5_gram432 box12112_5_gram435
private theorem box12112_5_gram431_checked : box12112_5_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram430_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram431_run box12112_5_gram431_left_eq box12112_5_gram431_right_eq box12112_5_gram432_checked box12112_5_gram435_checked

private def box12112_5_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram430_right.bind (run row12112Orientation.signs 30 0xb273b321b1a5a194b563b26391626532b1329271b38753866194b873b8636480b3879286b873b8638063b37286326532728353829182518286528132))).map Grid.toRows)
private def box12112_5_gram438_run0 : Option (Grid 12) := box12112_5_gram438_run0Rows.map Grid.ofRows
private theorem box12112_5_gram438_run0_eq : (box12112_5_gram430_right.bind (run row12112Orientation.signs 30 0xb273b321b1a5a194b563b26391626532b1329271b38753866194b873b8636480b3879286b873b8638063b37286326532728353829182518286528132)) = box12112_5_gram438_run0 := by decide +kernel

private theorem box12112_5_gram438_run : box12112_5_gram430_right.bind (run row12112Orientation.signs 30 0xb273b321b1a5a194b563b26391626532b1329271b38753866194b873b8636480b3879286b873b8638063b37286326532728353829182518286528132) = box12112_5_gram438_run0 :=
  box12112_5_gram438_run0_eq

def box12112_5_gram438 : Tree 12 := .close 30 0xb273b321b1a5a194b563b26391626532b1329271b38753866194b873b8636480b3879286b873b8638063b37286326532728353829182518286528132
private theorem box12112_5_gram438_checked : box12112_5_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram430_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram438_run (by decide +kernel)

def box12112_5_gram430 : Tree 12 := .split 5 0xb263b162613260326130 2 8 (-87017731008460) box12112_5_gram431 box12112_5_gram438
private theorem box12112_5_gram430_checked : box12112_5_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram429_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram430_run box12112_5_gram430_left_eq box12112_5_gram430_right_eq box12112_5_gram431_checked box12112_5_gram438_checked

private def box12112_5_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram429_right.bind (run row12112Orientation.signs 12 0x8690907170639021768391639362b1629062613260326130))).map Grid.toRows)
private def box12112_5_gram439_run0 : Option (Grid 12) := box12112_5_gram439_run0Rows.map Grid.ofRows
private theorem box12112_5_gram439_run0_eq : (box12112_5_gram429_right.bind (run row12112Orientation.signs 12 0x8690907170639021768391639362b1629062613260326130)) = box12112_5_gram439_run0 := by decide +kernel

private theorem box12112_5_gram439_run : box12112_5_gram429_right.bind (run row12112Orientation.signs 12 0x8690907170639021768391639362b1629062613260326130) = box12112_5_gram439_run0 :=
  box12112_5_gram439_run0_eq

private def box12112_5_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram439_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram439_left : Option (Grid 12) := box12112_5_gram439_leftRows.map Grid.ofRows
private theorem box12112_5_gram439_left_eq : splitChild? row12112Orientation.signs box12112_5_gram439_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram439_left := by decide +kernel

private def box12112_5_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram439_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram439_right : Option (Grid 12) := box12112_5_gram439_rightRows.map Grid.ofRows
private theorem box12112_5_gram439_right_eq : splitChild? row12112Orientation.signs box12112_5_gram439_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram439_right := by decide +kernel

private def box12112_5_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram439_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_5_gram440_run0 : Option (Grid 12) := box12112_5_gram440_run0Rows.map Grid.ofRows
private theorem box12112_5_gram440_run0_eq : (box12112_5_gram439_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_5_gram440_run0 := by decide +kernel

private theorem box12112_5_gram440_run : box12112_5_gram439_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_5_gram440_run0 :=
  box12112_5_gram440_run0_eq

private def box12112_5_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram440_run0 0 0 3 6 (47725812163475) false).map Grid.toRows)
private def box12112_5_gram440_left : Option (Grid 12) := box12112_5_gram440_leftRows.map Grid.ofRows
private theorem box12112_5_gram440_left_eq : splitChild? row12112Orientation.signs box12112_5_gram440_run0 0 0 3 6 (47725812163475) false = box12112_5_gram440_left := by decide +kernel

private def box12112_5_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram440_run0 0 0 3 6 (47725812163475) true).map Grid.toRows)
private def box12112_5_gram440_right : Option (Grid 12) := box12112_5_gram440_rightRows.map Grid.ofRows
private theorem box12112_5_gram440_right_eq : splitChild? row12112Orientation.signs box12112_5_gram440_run0 0 0 3 6 (47725812163475) true = box12112_5_gram440_right := by decide +kernel

private def box12112_5_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram440_left.bind (run row12112Orientation.signs 32 0x7683b2638063b37271328690b263726380637063b37290717683b263b37271328690b263726380637683869080638690b376768380639071869080637063907186907683706391629062653261326032))).map Grid.toRows)
private def box12112_5_gram441_run0 : Option (Grid 12) := box12112_5_gram441_run0Rows.map Grid.ofRows
private theorem box12112_5_gram441_run0_eq : (box12112_5_gram440_left.bind (run row12112Orientation.signs 32 0x7683b2638063b37271328690b263726380637063b37290717683b263b37271328690b263726380637683869080638690b376768380639071869080637063907186907683706391629062653261326032)) = box12112_5_gram441_run0 := by decide +kernel

private def box12112_5_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram441_run0.bind (run row12112Orientation.signs 8 0x7683b2638063b37271328690b2637263))).map Grid.toRows)
private def box12112_5_gram441_run32 : Option (Grid 12) := box12112_5_gram441_run32Rows.map Grid.ofRows
private theorem box12112_5_gram441_run32_eq : (box12112_5_gram441_run0.bind (run row12112Orientation.signs 8 0x7683b2638063b37271328690b2637263)) = box12112_5_gram441_run32 := by decide +kernel

private theorem box12112_5_gram441_run : box12112_5_gram440_left.bind (run row12112Orientation.signs 40 0x7683b2638063b37271328690b263726380637063b37290717683b263b37271328690b263726380637683869080638690b376768380639071869080637063907186907683706391629062653261326032) = box12112_5_gram441_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x7683b2638063b37271328690b263726380637063b37290717683b263b37271328690b263726380637683869080638690b376768380639071869080637063907186907683706391629062653261326032 box12112_5_gram441_run0_eq (box12112_5_gram441_run32_eq)

private def box12112_5_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram441_run32 0 0 2 8 (-98805576993545) false).map Grid.toRows)
private def box12112_5_gram441_left : Option (Grid 12) := box12112_5_gram441_leftRows.map Grid.ofRows
private theorem box12112_5_gram441_left_eq : splitChild? row12112Orientation.signs box12112_5_gram441_run32 0 0 2 8 (-98805576993545) false = box12112_5_gram441_left := by decide +kernel

private def box12112_5_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram441_run32 0 0 2 8 (-98805576993545) true).map Grid.toRows)
private def box12112_5_gram441_right : Option (Grid 12) := box12112_5_gram441_rightRows.map Grid.ofRows
private theorem box12112_5_gram441_right_eq : splitChild? row12112Orientation.signs box12112_5_gram441_run32 0 0 2 8 (-98805576993545) true = box12112_5_gram441_right := by decide +kernel

private def box12112_5_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram441_left.bind (run row12112Orientation.signs 30 0xa1b2b1a2a152a2b1a251512051bab1a5b563b26365825082b372b17286905120a194728391837183b2637263806390825082b3728132907186908130))).map Grid.toRows)
private def box12112_5_gram442_run0 : Option (Grid 12) := box12112_5_gram442_run0Rows.map Grid.ofRows
private theorem box12112_5_gram442_run0_eq : (box12112_5_gram441_left.bind (run row12112Orientation.signs 30 0xa1b2b1a2a152a2b1a251512051bab1a5b563b26365825082b372b17286905120a194728391837183b2637263806390825082b3728132907186908130)) = box12112_5_gram442_run0 := by decide +kernel

private theorem box12112_5_gram442_run : box12112_5_gram441_left.bind (run row12112Orientation.signs 30 0xa1b2b1a2a152a2b1a251512051bab1a5b563b26365825082b372b17286905120a194728391837183b2637263806390825082b3728132907186908130) = box12112_5_gram442_run0 :=
  box12112_5_gram442_run0_eq

def box12112_5_gram442 : Tree 12 := .close 30 0xa1b2b1a2a152a2b1a251512051bab1a5b563b26365825082b372b17286905120a194728391837183b2637263806390825082b3728132907186908130
private theorem box12112_5_gram442_checked : box12112_5_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram441_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram442_run (by decide +kernel)

private def box12112_5_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram441_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372b1728632813271327280))).map Grid.toRows)
private def box12112_5_gram443_run0 : Option (Grid 12) := box12112_5_gram443_run0Rows.map Grid.ofRows
private theorem box12112_5_gram443_run0_eq : (box12112_5_gram441_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372b1728632813271327280)) = box12112_5_gram443_run0 := by decide +kernel

private theorem box12112_5_gram443_run : box12112_5_gram441_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372b1728632813271327280) = box12112_5_gram443_run0 :=
  box12112_5_gram443_run0_eq

def box12112_5_gram443 : Tree 12 := .close 13 0xb1a5a194b5636582538291825182b372b1728632813271327280
private theorem box12112_5_gram443_checked : box12112_5_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram441_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram443_run (by decide +kernel)

def box12112_5_gram441 : Tree 12 := .split 40 0x7683b2638063b37271328690b263726380637063b37290717683b263b37271328690b263726380637683869080638690b376768380639071869080637063907186907683706391629062653261326032 2 8 (-98805576993545) box12112_5_gram442 box12112_5_gram443
private theorem box12112_5_gram441_checked : box12112_5_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram440_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram441_run box12112_5_gram441_left_eq box12112_5_gram441_right_eq box12112_5_gram442_checked box12112_5_gram443_checked

private def box12112_5_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram440_right.bind (run row12112Orientation.signs 18 0x632161946432432142104296648080634031869043919071706393629162906261326032))).map Grid.toRows)
private def box12112_5_gram444_run0 : Option (Grid 12) := box12112_5_gram444_run0Rows.map Grid.ofRows
private theorem box12112_5_gram444_run0_eq : (box12112_5_gram440_right.bind (run row12112Orientation.signs 18 0x632161946432432142104296648080634031869043919071706393629162906261326032)) = box12112_5_gram444_run0 := by decide +kernel

private theorem box12112_5_gram444_run : box12112_5_gram440_right.bind (run row12112Orientation.signs 18 0x632161946432432142104296648080634031869043919071706393629162906261326032) = box12112_5_gram444_run0 :=
  box12112_5_gram444_run0_eq

def box12112_5_gram444 : Tree 12 := .close 18 0x632161946432432142104296648080634031869043919071706393629162906261326032
private theorem box12112_5_gram444_checked : box12112_5_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram440_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram444_run (by decide +kernel)

def box12112_5_gram440 : Tree 12 := .split 2 0x92717283 3 6 (47725812163475) box12112_5_gram441 box12112_5_gram444
private theorem box12112_5_gram440_checked : box12112_5_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram439_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram440_run box12112_5_gram440_left_eq box12112_5_gram440_right_eq box12112_5_gram441_checked box12112_5_gram444_checked

private def box12112_5_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram439_right.bind (run row12112Orientation.signs 14 0x91848163618291628132846192866183826381636382618286328132))).map Grid.toRows)
private def box12112_5_gram445_run0 : Option (Grid 12) := box12112_5_gram445_run0Rows.map Grid.ofRows
private theorem box12112_5_gram445_run0_eq : (box12112_5_gram439_right.bind (run row12112Orientation.signs 14 0x91848163618291628132846192866183826381636382618286328132)) = box12112_5_gram445_run0 := by decide +kernel

private theorem box12112_5_gram445_run : box12112_5_gram439_right.bind (run row12112Orientation.signs 14 0x91848163618291628132846192866183826381636382618286328132) = box12112_5_gram445_run0 :=
  box12112_5_gram445_run0_eq

def box12112_5_gram445 : Tree 12 := .close 14 0x91848163618291628132846192866183826381636382618286328132
private theorem box12112_5_gram445_checked : box12112_5_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram439_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram445_run (by decide +kernel)

def box12112_5_gram439 : Tree 12 := .split 12 0x8690907170639021768391639362b1629062613260326130 2 8 (-87017731008460) box12112_5_gram440 box12112_5_gram445
private theorem box12112_5_gram439_checked : box12112_5_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram429_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram439_run box12112_5_gram439_left_eq box12112_5_gram439_right_eq box12112_5_gram440_checked box12112_5_gram445_checked

def box12112_5_gram429 : Tree 12 := .split 2 0x92717283 3 6 (35635783033026) box12112_5_gram430 box12112_5_gram439
private theorem box12112_5_gram429_checked : box12112_5_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram428_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram429_run box12112_5_gram429_left_eq box12112_5_gram429_right_eq box12112_5_gram430_checked box12112_5_gram439_checked

private def box12112_5_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram428_right.bind (run row12112Orientation.signs 4 0x8263638286328652))).map Grid.toRows)
private def box12112_5_gram446_run0 : Option (Grid 12) := box12112_5_gram446_run0Rows.map Grid.ofRows
private theorem box12112_5_gram446_run0_eq : (box12112_5_gram428_right.bind (run row12112Orientation.signs 4 0x8263638286328652)) = box12112_5_gram446_run0 := by decide +kernel

private theorem box12112_5_gram446_run : box12112_5_gram428_right.bind (run row12112Orientation.signs 4 0x8263638286328652) = box12112_5_gram446_run0 :=
  box12112_5_gram446_run0_eq

def box12112_5_gram446 : Tree 12 := .close 4 0x8263638286328652
private theorem box12112_5_gram446_checked : box12112_5_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram428_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram446_run (by decide +kernel)

def box12112_5_gram428 : Tree 12 := .split 4 0x5132512050626032 2 8 (-63442039038289) box12112_5_gram429 box12112_5_gram446
private theorem box12112_5_gram428_checked : box12112_5_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram427_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram428_run box12112_5_gram428_left_eq box12112_5_gram428_right_eq box12112_5_gram429_checked box12112_5_gram446_checked

private def box12112_5_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram427_right.bind (run row12112Orientation.signs 16 0x9162917090219062513292715120826572637063506286526532613260326130))).map Grid.toRows)
private def box12112_5_gram447_run0 : Option (Grid 12) := box12112_5_gram447_run0Rows.map Grid.ofRows
private theorem box12112_5_gram447_run0_eq : (box12112_5_gram427_right.bind (run row12112Orientation.signs 16 0x9162917090219062513292715120826572637063506286526532613260326130)) = box12112_5_gram447_run0 := by decide +kernel

private theorem box12112_5_gram447_run : box12112_5_gram427_right.bind (run row12112Orientation.signs 16 0x9162917090219062513292715120826572637063506286526532613260326130) = box12112_5_gram447_run0 :=
  box12112_5_gram447_run0_eq

private def box12112_5_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram447_run0 0 0 2 8 (-73193501535113) false).map Grid.toRows)
private def box12112_5_gram447_left : Option (Grid 12) := box12112_5_gram447_leftRows.map Grid.ofRows
private theorem box12112_5_gram447_left_eq : splitChild? row12112Orientation.signs box12112_5_gram447_run0 0 0 2 8 (-73193501535113) false = box12112_5_gram447_left := by decide +kernel

private def box12112_5_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram447_run0 0 0 2 8 (-73193501535113) true).map Grid.toRows)
private def box12112_5_gram447_right : Option (Grid 12) := box12112_5_gram447_rightRows.map Grid.ofRows
private theorem box12112_5_gram447_right_eq : splitChild? row12112Orientation.signs box12112_5_gram447_run0 0 0 2 8 (-73193501535113) true = box12112_5_gram447_right := by decide +kernel

private def box12112_5_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram447_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283))).map Grid.toRows)
private def box12112_5_gram448_run0 : Option (Grid 12) := box12112_5_gram448_run0Rows.map Grid.ofRows
private theorem box12112_5_gram448_run0_eq : (box12112_5_gram447_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283)) = box12112_5_gram448_run0 := by decide +kernel

private theorem box12112_5_gram448_run : box12112_5_gram447_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283) = box12112_5_gram448_run0 :=
  box12112_5_gram448_run0_eq

private def box12112_5_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram448_run0 0 0 3 6 (83995899554822) false).map Grid.toRows)
private def box12112_5_gram448_left : Option (Grid 12) := box12112_5_gram448_leftRows.map Grid.ofRows
private theorem box12112_5_gram448_left_eq : splitChild? row12112Orientation.signs box12112_5_gram448_run0 0 0 3 6 (83995899554822) false = box12112_5_gram448_left := by decide +kernel

private def box12112_5_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram448_run0 0 0 3 6 (83995899554822) true).map Grid.toRows)
private def box12112_5_gram448_right : Option (Grid 12) := box12112_5_gram448_rightRows.map Grid.ofRows
private theorem box12112_5_gram448_right_eq : splitChild? row12112Orientation.signs box12112_5_gram448_run0 0 0 3 6 (83995899554822) true = box12112_5_gram448_right := by decide +kernel

private def box12112_5_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram448_left.bind (run row12112Orientation.signs 31 0x71b2b142b432b261426164214321423043104296409661946430b17290714031432172637063b1324391b120b1a4a1947683b263b0639362916261326032))).map Grid.toRows)
private def box12112_5_gram449_run0 : Option (Grid 12) := box12112_5_gram449_run0Rows.map Grid.ofRows
private theorem box12112_5_gram449_run0_eq : (box12112_5_gram448_left.bind (run row12112Orientation.signs 31 0x71b2b142b432b261426164214321423043104296409661946430b17290714031432172637063b1324391b120b1a4a1947683b263b0639362916261326032)) = box12112_5_gram449_run0 := by decide +kernel

private theorem box12112_5_gram449_run : box12112_5_gram448_left.bind (run row12112Orientation.signs 31 0x71b2b142b432b261426164214321423043104296409661946430b17290714031432172637063b1324391b120b1a4a1947683b263b0639362916261326032) = box12112_5_gram449_run0 :=
  box12112_5_gram449_run0_eq

def box12112_5_gram449 : Tree 12 := .close 31 0x71b2b142b432b261426164214321423043104296409661946430b17290714031432172637063b1324391b120b1a4a1947683b263b0639362916261326032
private theorem box12112_5_gram449_checked : box12112_5_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram448_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram449_run (by decide +kernel)

private def box12112_5_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram448_right.bind (run row12112Orientation.signs 32 0xb241b4214296b1a4b172b4326432432142304296b263b37240314321643042304210b263403143217280b3877285b87372637063b36243917521b120a1947683b2637263b063936291626132))).map Grid.toRows)
private def box12112_5_gram450_run0 : Option (Grid 12) := box12112_5_gram450_run0Rows.map Grid.ofRows
private theorem box12112_5_gram450_run0_eq : (box12112_5_gram448_right.bind (run row12112Orientation.signs 32 0xb241b4214296b1a4b172b4326432432142304296b263b37240314321643042304210b263403143217280b3877285b87372637063b36243917521b120a1947683b2637263b063936291626132)) = box12112_5_gram450_run0 := by decide +kernel

private def box12112_5_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram450_run0.bind (run row12112Orientation.signs 6 0xb241b4214296b1a4b172b432))).map Grid.toRows)
private def box12112_5_gram450_run32 : Option (Grid 12) := box12112_5_gram450_run32Rows.map Grid.ofRows
private theorem box12112_5_gram450_run32_eq : (box12112_5_gram450_run0.bind (run row12112Orientation.signs 6 0xb241b4214296b1a4b172b432)) = box12112_5_gram450_run32 := by decide +kernel

private theorem box12112_5_gram450_run : box12112_5_gram448_right.bind (run row12112Orientation.signs 38 0xb241b4214296b1a4b172b4326432432142304296b263b37240314321643042304210b263403143217280b3877285b87372637063b36243917521b120a1947683b2637263b063936291626132) = box12112_5_gram450_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb241b4214296b1a4b172b4326432432142304296b263b37240314321643042304210b263403143217280b3877285b87372637063b36243917521b120a1947683b2637263b063936291626132 box12112_5_gram450_run0_eq (box12112_5_gram450_run32_eq)

def box12112_5_gram450 : Tree 12 := .close 38 0xb241b4214296b1a4b172b4326432432142304296b263b37240314321643042304210b263403143217280b3877285b87372637063b36243917521b120a1947683b2637263b063936291626132
private theorem box12112_5_gram450_checked : box12112_5_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram448_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram450_run (by decide +kernel)

def box12112_5_gram448 : Tree 12 := .split 6 0x421040314391936292717283 3 6 (83995899554822) box12112_5_gram449 box12112_5_gram450
private theorem box12112_5_gram448_checked : box12112_5_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram447_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram448_run box12112_5_gram448_left_eq box12112_5_gram448_right_eq box12112_5_gram449_checked box12112_5_gram450_checked

private def box12112_5_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram447_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_5_gram451_run0 : Option (Grid 12) := box12112_5_gram451_run0Rows.map Grid.ofRows
private theorem box12112_5_gram451_run0_eq : (box12112_5_gram447_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_5_gram451_run0 := by decide +kernel

private theorem box12112_5_gram451_run : box12112_5_gram447_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_5_gram451_run0 :=
  box12112_5_gram451_run0_eq

def box12112_5_gram451 : Tree 12 := .close 2 0x86328620
private theorem box12112_5_gram451_checked : box12112_5_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram447_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram451_run (by decide +kernel)

def box12112_5_gram447 : Tree 12 := .split 16 0x9162917090219062513292715120826572637063506286526532613260326130 2 8 (-73193501535113) box12112_5_gram448 box12112_5_gram451
private theorem box12112_5_gram447_checked : box12112_5_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram427_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram447_run box12112_5_gram447_left_eq box12112_5_gram447_right_eq box12112_5_gram448_checked box12112_5_gram451_checked

def box12112_5_gram427 : Tree 12 := .split 14 0x32108652653221303210213032102130321021303210425372302130 3 6 (59815841293924) box12112_5_gram428 box12112_5_gram447
theorem box12112_5_gram427_checked : box12112_5_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram395_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram427_run box12112_5_gram427_left_eq box12112_5_gram427_right_eq box12112_5_gram428_checked box12112_5_gram447_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
