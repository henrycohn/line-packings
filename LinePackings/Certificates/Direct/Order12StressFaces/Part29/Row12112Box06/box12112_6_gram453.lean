module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_6_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram419_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213061203210425372302130))).map Grid.toRows)
private def box12112_6_gram453_run0 : Option (Grid 12) := box12112_6_gram453_run0Rows.map Grid.ofRows
private theorem box12112_6_gram453_run0_eq : (box12112_6_gram419_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213061203210425372302130)) = box12112_6_gram453_run0 := by decide +kernel

private theorem box12112_6_gram453_run : box12112_6_gram419_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213061203210425372302130) = box12112_6_gram453_run0 :=
  box12112_6_gram453_run0_eq

private def box12112_6_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram453_run0 0 0 3 6 (60163015743189) false).map Grid.toRows)
private def box12112_6_gram453_left : Option (Grid 12) := box12112_6_gram453_leftRows.map Grid.ofRows
private theorem box12112_6_gram453_left_eq : splitChild? row12112Orientation.signs box12112_6_gram453_run0 0 0 3 6 (60163015743189) false = box12112_6_gram453_left := by decide +kernel

private def box12112_6_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram453_run0 0 0 3 6 (60163015743189) true).map Grid.toRows)
private def box12112_6_gram453_right : Option (Grid 12) := box12112_6_gram453_rightRows.map Grid.ofRows
private theorem box12112_6_gram453_right_eq : splitChild? row12112Orientation.signs box12112_6_gram453_run0 0 0 3 6 (60163015743189) true = box12112_6_gram453_right := by decide +kernel

private def box12112_6_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram453_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032))).map Grid.toRows)
private def box12112_6_gram454_run0 : Option (Grid 12) := box12112_6_gram454_run0Rows.map Grid.ofRows
private theorem box12112_6_gram454_run0_eq : (box12112_6_gram453_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032)) = box12112_6_gram454_run0 := by decide +kernel

private theorem box12112_6_gram454_run : box12112_6_gram453_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032) = box12112_6_gram454_run0 :=
  box12112_6_gram454_run0_eq

private def box12112_6_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram454_run0 0 0 2 8 (-63891426070676) false).map Grid.toRows)
private def box12112_6_gram454_left : Option (Grid 12) := box12112_6_gram454_leftRows.map Grid.ofRows
private theorem box12112_6_gram454_left_eq : splitChild? row12112Orientation.signs box12112_6_gram454_run0 0 0 2 8 (-63891426070676) false = box12112_6_gram454_left := by decide +kernel

private def box12112_6_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram454_run0 0 0 2 8 (-63891426070676) true).map Grid.toRows)
private def box12112_6_gram454_right : Option (Grid 12) := box12112_6_gram454_rightRows.map Grid.ofRows
private theorem box12112_6_gram454_right_eq : splitChild? row12112Orientation.signs box12112_6_gram454_run0 0 0 2 8 (-63891426070676) true = box12112_6_gram454_right := by decide +kernel

private def box12112_6_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram454_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_6_gram455_run0 : Option (Grid 12) := box12112_6_gram455_run0Rows.map Grid.ofRows
private theorem box12112_6_gram455_run0_eq : (box12112_6_gram454_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_6_gram455_run0 := by decide +kernel

private theorem box12112_6_gram455_run : box12112_6_gram454_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_6_gram455_run0 :=
  box12112_6_gram455_run0_eq

private def box12112_6_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram455_run0 0 0 3 6 (36010033564924) false).map Grid.toRows)
private def box12112_6_gram455_left : Option (Grid 12) := box12112_6_gram455_leftRows.map Grid.ofRows
private theorem box12112_6_gram455_left_eq : splitChild? row12112Orientation.signs box12112_6_gram455_run0 0 0 3 6 (36010033564924) false = box12112_6_gram455_left := by decide +kernel

private def box12112_6_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram455_run0 0 0 3 6 (36010033564924) true).map Grid.toRows)
private def box12112_6_gram455_right : Option (Grid 12) := box12112_6_gram455_rightRows.map Grid.ofRows
private theorem box12112_6_gram455_right_eq : splitChild? row12112Orientation.signs box12112_6_gram455_run0 0 0 3 6 (36010033564924) true = box12112_6_gram455_right := by decide +kernel

private def box12112_6_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram455_left.bind (run row12112Orientation.signs 4 0xb263b16261326130))).map Grid.toRows)
private def box12112_6_gram456_run0 : Option (Grid 12) := box12112_6_gram456_run0Rows.map Grid.ofRows
private theorem box12112_6_gram456_run0_eq : (box12112_6_gram455_left.bind (run row12112Orientation.signs 4 0xb263b16261326130)) = box12112_6_gram456_run0 := by decide +kernel

private theorem box12112_6_gram456_run : box12112_6_gram455_left.bind (run row12112Orientation.signs 4 0xb263b16261326130) = box12112_6_gram456_run0 :=
  box12112_6_gram456_run0_eq

private def box12112_6_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram456_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram456_left : Option (Grid 12) := box12112_6_gram456_leftRows.map Grid.ofRows
private theorem box12112_6_gram456_left_eq : splitChild? row12112Orientation.signs box12112_6_gram456_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram456_left := by decide +kernel

private def box12112_6_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram456_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram456_right : Option (Grid 12) := box12112_6_gram456_rightRows.map Grid.ofRows
private theorem box12112_6_gram456_right_eq : splitChild? row12112Orientation.signs box12112_6_gram456_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram456_right := by decide +kernel

private def box12112_6_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram456_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_6_gram457_run0 : Option (Grid 12) := box12112_6_gram457_run0Rows.map Grid.ofRows
private theorem box12112_6_gram457_run0_eq : (box12112_6_gram456_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_6_gram457_run0 := by decide +kernel

private theorem box12112_6_gram457_run : box12112_6_gram456_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_6_gram457_run0 :=
  box12112_6_gram457_run0_eq

private def box12112_6_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram457_run0 0 0 3 6 (23933542475792) false).map Grid.toRows)
private def box12112_6_gram457_left : Option (Grid 12) := box12112_6_gram457_leftRows.map Grid.ofRows
private theorem box12112_6_gram457_left_eq : splitChild? row12112Orientation.signs box12112_6_gram457_run0 0 0 3 6 (23933542475792) false = box12112_6_gram457_left := by decide +kernel

private def box12112_6_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram457_run0 0 0 3 6 (23933542475792) true).map Grid.toRows)
private def box12112_6_gram457_right : Option (Grid 12) := box12112_6_gram457_rightRows.map Grid.ofRows
private theorem box12112_6_gram457_right_eq : splitChild? row12112Orientation.signs box12112_6_gram457_run0 0 0 3 6 (23933542475792) true = box12112_6_gram457_right := by decide +kernel

private def box12112_6_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram457_left.bind (run row12112Orientation.signs 32 0x7683b2637263906380637063b3729071869076b37683b263726380637063b3729362713292719071869076b37683b2637263906380637063b372869076b37683b263b37293627132927190718690b263726390638063b372936271329271907186907683b2637263b3727132907186907683b263726380638690b3767683718390638063869081308063936292718690806390718690906370639071768391837063936290628632763265326032))).map Grid.toRows)
private def box12112_6_gram458_run0 : Option (Grid 12) := box12112_6_gram458_run0Rows.map Grid.ofRows
private theorem box12112_6_gram458_run0_eq : (box12112_6_gram457_left.bind (run row12112Orientation.signs 32 0x7683b2637263906380637063b3729071869076b37683b263726380637063b3729362713292719071869076b37683b2637263906380637063b372869076b37683b263b37293627132927190718690b263726390638063b372936271329271907186907683b2637263b3727132907186907683b263726380638690b3767683718390638063869081308063936292718690806390718690906370639071768391837063936290628632763265326032)) = box12112_6_gram458_run0 := by decide +kernel

private def box12112_6_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram458_run0.bind (run row12112Orientation.signs 32 0x7683b2637263906380637063b3729071869076b37683b263726380637063b3729362713292719071869076b37683b2637263906380637063b372869076b37683b263b37293627132927190718690b263726390638063b372936271329271907186907683b2637263b37271329071))).map Grid.toRows)
private def box12112_6_gram458_run32 : Option (Grid 12) := box12112_6_gram458_run32Rows.map Grid.ofRows
private theorem box12112_6_gram458_run32_eq : (box12112_6_gram458_run0.bind (run row12112Orientation.signs 32 0x7683b2637263906380637063b3729071869076b37683b263726380637063b3729362713292719071869076b37683b2637263906380637063b372869076b37683b263b37293627132927190718690b263726390638063b372936271329271907186907683b2637263b37271329071)) = box12112_6_gram458_run32 := by decide +kernel

private def box12112_6_gram458_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram458_run32.bind (run row12112Orientation.signs 23 0x7683b2637263906380637063b3729071869076b37683b263726380637063b3729362713292719071869076b37683))).map Grid.toRows)
private def box12112_6_gram458_run64 : Option (Grid 12) := box12112_6_gram458_run64Rows.map Grid.ofRows
private theorem box12112_6_gram458_run64_eq : (box12112_6_gram458_run32.bind (run row12112Orientation.signs 23 0x7683b2637263906380637063b3729071869076b37683b263726380637063b3729362713292719071869076b37683)) = box12112_6_gram458_run64 := by decide +kernel

private theorem box12112_6_gram458_run : box12112_6_gram457_left.bind (run row12112Orientation.signs 87 0x7683b2637263906380637063b3729071869076b37683b263726380637063b3729362713292719071869076b37683b2637263906380637063b372869076b37683b263b37293627132927190718690b263726390638063b372936271329271907186907683b2637263b3727132907186907683b263726380638690b3767683718390638063869081308063936292718690806390718690906370639071768391837063936290628632763265326032) = box12112_6_gram458_run64 :=
  run_from_eq row12112Orientation.signs 32 55 0x7683b2637263906380637063b3729071869076b37683b263726380637063b3729362713292719071869076b37683b2637263906380637063b372869076b37683b263b37293627132927190718690b263726390638063b372936271329271907186907683b2637263b3727132907186907683b263726380638690b3767683718390638063869081308063936292718690806390718690906370639071768391837063936290628632763265326032 box12112_6_gram458_run0_eq (run_from_eq row12112Orientation.signs 32 23 0x7683b2637263906380637063b3729071869076b37683b263726380637063b3729362713292719071869076b37683b2637263906380637063b372869076b37683b263b37293627132927190718690b263726390638063b372936271329271907186907683b2637263b37271329071 box12112_6_gram458_run32_eq (box12112_6_gram458_run64_eq))

private def box12112_6_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram458_run64 0 0 2 8 (-99188796756202) false).map Grid.toRows)
private def box12112_6_gram458_left : Option (Grid 12) := box12112_6_gram458_leftRows.map Grid.ofRows
private theorem box12112_6_gram458_left_eq : splitChild? row12112Orientation.signs box12112_6_gram458_run64 0 0 2 8 (-99188796756202) false = box12112_6_gram458_left := by decide +kernel

private def box12112_6_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram458_run64 0 0 2 8 (-99188796756202) true).map Grid.toRows)
private def box12112_6_gram458_right : Option (Grid 12) := box12112_6_gram458_rightRows.map Grid.ofRows
private theorem box12112_6_gram458_right_eq : splitChild? row12112Orientation.signs box12112_6_gram458_run64 0 0 2 8 (-99188796756202) true = box12112_6_gram458_right := by decide +kernel

private def box12112_6_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram458_left.bind (run row12112Orientation.signs 32 0x935151ba5386b1a59183b563869295826582b372b17293627132927186905120538692869065a194728391837183b26372638063958265825082b3729562863281329271907186908130))).map Grid.toRows)
private def box12112_6_gram459_run0 : Option (Grid 12) := box12112_6_gram459_run0Rows.map Grid.ofRows
private theorem box12112_6_gram459_run0_eq : (box12112_6_gram458_left.bind (run row12112Orientation.signs 32 0x935151ba5386b1a59183b563869295826582b372b17293627132927186905120538692869065a194728391837183b26372638063958265825082b3729562863281329271907186908130)) = box12112_6_gram459_run0 := by decide +kernel

private def box12112_6_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram459_run0.bind (run row12112Orientation.signs 5 0x935151ba5386b1a59183))).map Grid.toRows)
private def box12112_6_gram459_run32 : Option (Grid 12) := box12112_6_gram459_run32Rows.map Grid.ofRows
private theorem box12112_6_gram459_run32_eq : (box12112_6_gram459_run0.bind (run row12112Orientation.signs 5 0x935151ba5386b1a59183)) = box12112_6_gram459_run32 := by decide +kernel

private theorem box12112_6_gram459_run : box12112_6_gram458_left.bind (run row12112Orientation.signs 37 0x935151ba5386b1a59183b563869295826582b372b17293627132927186905120538692869065a194728391837183b26372638063958265825082b3729562863281329271907186908130) = box12112_6_gram459_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x935151ba5386b1a59183b563869295826582b372b17293627132927186905120538692869065a194728391837183b26372638063958265825082b3729562863281329271907186908130 box12112_6_gram459_run0_eq (box12112_6_gram459_run32_eq)

def box12112_6_gram459 : Tree 12 := .close 37 0x935151ba5386b1a59183b563869295826582b372b17293627132927186905120538692869065a194728391837183b26372638063958265825082b3729562863281329271907186908130
private theorem box12112_6_gram459_checked : box12112_6_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram458_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram459_run (by decide +kernel)

private def box12112_6_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram458_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b5636582918251828132))).map Grid.toRows)
private def box12112_6_gram460_run0 : Option (Grid 12) := box12112_6_gram460_run0Rows.map Grid.ofRows
private theorem box12112_6_gram460_run0_eq : (box12112_6_gram458_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b5636582918251828132)) = box12112_6_gram460_run0 := by decide +kernel

private theorem box12112_6_gram460_run : box12112_6_gram458_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b5636582918251828132) = box12112_6_gram460_run0 :=
  box12112_6_gram460_run0_eq

def box12112_6_gram460 : Tree 12 := .close 8 0x21b7b1a5a194b5636582918251828132
private theorem box12112_6_gram460_checked : box12112_6_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram458_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram460_run (by decide +kernel)

def box12112_6_gram458 : Tree 12 := .split 87 0x7683b2637263906380637063b3729071869076b37683b263726380637063b3729362713292719071869076b37683b2637263906380637063b372869076b37683b263b37293627132927190718690b263726390638063b372936271329271907186907683b2637263b3727132907186907683b263726380638690b3767683718390638063869081308063936292718690806390718690906370639071768391837063936290628632763265326032 2 8 (-99188796756202) box12112_6_gram459 box12112_6_gram460
private theorem box12112_6_gram458_checked : box12112_6_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram457_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram458_run box12112_6_gram458_left_eq box12112_6_gram458_right_eq box12112_6_gram459_checked box12112_6_gram460_checked

private def box12112_6_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram457_right.bind (run row12112Orientation.signs 30 0x7683b26372638063b37286907683b2638063b37290718690b263b3727132726380637683b26386908063869090717063768391839362906265326032))).map Grid.toRows)
private def box12112_6_gram461_run0 : Option (Grid 12) := box12112_6_gram461_run0Rows.map Grid.ofRows
private theorem box12112_6_gram461_run0_eq : (box12112_6_gram457_right.bind (run row12112Orientation.signs 30 0x7683b26372638063b37286907683b2638063b37290718690b263b3727132726380637683b26386908063869090717063768391839362906265326032)) = box12112_6_gram461_run0 := by decide +kernel

private theorem box12112_6_gram461_run : box12112_6_gram457_right.bind (run row12112Orientation.signs 30 0x7683b26372638063b37286907683b2638063b37290718690b263b3727132726380637683b26386908063869090717063768391839362906265326032) = box12112_6_gram461_run0 :=
  box12112_6_gram461_run0_eq

private def box12112_6_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram461_run0 0 0 2 8 (-99188796756202) false).map Grid.toRows)
private def box12112_6_gram461_left : Option (Grid 12) := box12112_6_gram461_leftRows.map Grid.ofRows
private theorem box12112_6_gram461_left_eq : splitChild? row12112Orientation.signs box12112_6_gram461_run0 0 0 2 8 (-99188796756202) false = box12112_6_gram461_left := by decide +kernel

private def box12112_6_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram461_run0 0 0 2 8 (-99188796756202) true).map Grid.toRows)
private def box12112_6_gram461_right : Option (Grid 12) := box12112_6_gram461_rightRows.map Grid.ofRows
private theorem box12112_6_gram461_right_eq : splitChild? row12112Orientation.signs box12112_6_gram461_run0 0 0 2 8 (-99188796756202) true = box12112_6_gram461_right := by decide +kernel

private def box12112_6_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram461_left.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a251512051bab1a5b563b26365825082b372b172869051205386a194728391837183b2637263806365825082b3728632813286908130))).map Grid.toRows)
private def box12112_6_gram462_run0 : Option (Grid 12) := box12112_6_gram462_run0Rows.map Grid.ofRows
private theorem box12112_6_gram462_run0_eq : (box12112_6_gram461_left.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a251512051bab1a5b563b26365825082b372b172869051205386a194728391837183b2637263806365825082b3728632813286908130)) = box12112_6_gram462_run0 := by decide +kernel

private theorem box12112_6_gram462_run : box12112_6_gram461_left.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a251512051bab1a5b563b26365825082b372b172869051205386a194728391837183b2637263806365825082b3728632813286908130) = box12112_6_gram462_run0 :=
  box12112_6_gram462_run0_eq

def box12112_6_gram462 : Tree 12 := .close 30 0xb1a2a152a2b1a251512051bab1a5b563b26365825082b372b172869051205386a194728391837183b2637263806365825082b3728632813286908130
private theorem box12112_6_gram462_checked : box12112_6_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram461_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram462_run (by decide +kernel)

private def box12112_6_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram461_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a194b563b2636582538291825182b3728132))).map Grid.toRows)
private def box12112_6_gram463_run0 : Option (Grid 12) := box12112_6_gram463_run0Rows.map Grid.ofRows
private theorem box12112_6_gram463_run0_eq : (box12112_6_gram461_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a194b563b2636582538291825182b3728132)) = box12112_6_gram463_run0 := by decide +kernel

private theorem box12112_6_gram463_run : box12112_6_gram461_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a194b563b2636582538291825182b3728132) = box12112_6_gram463_run0 :=
  box12112_6_gram463_run0_eq

def box12112_6_gram463 : Tree 12 := .close 11 0x21b7b1a5a194b563b2636582538291825182b3728132
private theorem box12112_6_gram463_checked : box12112_6_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram461_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram463_run (by decide +kernel)

def box12112_6_gram461 : Tree 12 := .split 30 0x7683b26372638063b37286907683b2638063b37290718690b263b3727132726380637683b26386908063869090717063768391839362906265326032 2 8 (-99188796756202) box12112_6_gram462 box12112_6_gram463
private theorem box12112_6_gram461_checked : box12112_6_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram457_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram461_run box12112_6_gram461_left_eq box12112_6_gram461_right_eq box12112_6_gram462_checked box12112_6_gram463_checked

def box12112_6_gram457 : Tree 12 := .split 2 0x72838132 3 6 (23933542475792) box12112_6_gram458 box12112_6_gram461
private theorem box12112_6_gram457_checked : box12112_6_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram456_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram457_run box12112_6_gram457_left_eq box12112_6_gram457_right_eq box12112_6_gram458_checked box12112_6_gram461_checked

private def box12112_6_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram456_right.bind (run row12112Orientation.signs 32 0x61a4a6b3a653a352a1526532a320a2b8a0b8b387a3b65386a8b5b873b563b263b8326532b032b387b873b863b263b063a052a251b3875386a194b873b8639182508265326480b38753869286b873b8638063b372863265327283518286528132))).map Grid.toRows)
private def box12112_6_gram464_run0 : Option (Grid 12) := box12112_6_gram464_run0Rows.map Grid.ofRows
private theorem box12112_6_gram464_run0_eq : (box12112_6_gram456_right.bind (run row12112Orientation.signs 32 0x61a4a6b3a653a352a1526532a320a2b8a0b8b387a3b65386a8b5b873b563b263b8326532b032b387b873b863b263b063a052a251b3875386a194b873b8639182508265326480b38753869286b873b8638063b372863265327283518286528132)) = box12112_6_gram464_run0 := by decide +kernel

private def box12112_6_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram464_run0.bind (run row12112Orientation.signs 16 0x61a4a6b3a653a352a1526532a320a2b8a0b8b387a3b65386a8b5b873b563b263))).map Grid.toRows)
private def box12112_6_gram464_run32 : Option (Grid 12) := box12112_6_gram464_run32Rows.map Grid.ofRows
private theorem box12112_6_gram464_run32_eq : (box12112_6_gram464_run0.bind (run row12112Orientation.signs 16 0x61a4a6b3a653a352a1526532a320a2b8a0b8b387a3b65386a8b5b873b563b263)) = box12112_6_gram464_run32 := by decide +kernel

private theorem box12112_6_gram464_run : box12112_6_gram456_right.bind (run row12112Orientation.signs 48 0x61a4a6b3a653a352a1526532a320a2b8a0b8b387a3b65386a8b5b873b563b263b8326532b032b387b873b863b263b063a052a251b3875386a194b873b8639182508265326480b38753869286b873b8638063b372863265327283518286528132) = box12112_6_gram464_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x61a4a6b3a653a352a1526532a320a2b8a0b8b387a3b65386a8b5b873b563b263b8326532b032b387b873b863b263b063a052a251b3875386a194b873b8639182508265326480b38753869286b873b8638063b372863265327283518286528132 box12112_6_gram464_run0_eq (box12112_6_gram464_run32_eq)

def box12112_6_gram464 : Tree 12 := .close 48 0x61a4a6b3a653a352a1526532a320a2b8a0b8b387a3b65386a8b5b873b563b263b8326532b032b387b873b863b263b063a052a251b3875386a194b873b8639182508265326480b38753869286b873b8638063b372863265327283518286528132
private theorem box12112_6_gram464_checked : box12112_6_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram456_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram464_run (by decide +kernel)

def box12112_6_gram456 : Tree 12 := .split 4 0xb263b16261326130 2 8 (-87423006527693) box12112_6_gram457 box12112_6_gram464
private theorem box12112_6_gram456_checked : box12112_6_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram455_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram456_run box12112_6_gram456_left_eq box12112_6_gram456_right_eq box12112_6_gram457_checked box12112_6_gram464_checked

private def box12112_6_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram455_right.bind (run row12112Orientation.signs 8 0x7683916291639362b162653261326130))).map Grid.toRows)
private def box12112_6_gram465_run0 : Option (Grid 12) := box12112_6_gram465_run0Rows.map Grid.ofRows
private theorem box12112_6_gram465_run0_eq : (box12112_6_gram455_right.bind (run row12112Orientation.signs 8 0x7683916291639362b162653261326130)) = box12112_6_gram465_run0 := by decide +kernel

private theorem box12112_6_gram465_run : box12112_6_gram455_right.bind (run row12112Orientation.signs 8 0x7683916291639362b162653261326130) = box12112_6_gram465_run0 :=
  box12112_6_gram465_run0_eq

private def box12112_6_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram465_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram465_left : Option (Grid 12) := box12112_6_gram465_leftRows.map Grid.ofRows
private theorem box12112_6_gram465_left_eq : splitChild? row12112Orientation.signs box12112_6_gram465_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram465_left := by decide +kernel

private def box12112_6_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram465_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram465_right : Option (Grid 12) := box12112_6_gram465_rightRows.map Grid.ofRows
private theorem box12112_6_gram465_right_eq : splitChild? row12112Orientation.signs box12112_6_gram465_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram465_right := by decide +kernel

private def box12112_6_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram465_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_6_gram466_run0 : Option (Grid 12) := box12112_6_gram466_run0Rows.map Grid.ofRows
private theorem box12112_6_gram466_run0_eq : (box12112_6_gram465_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_6_gram466_run0 := by decide +kernel

private theorem box12112_6_gram466_run : box12112_6_gram465_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_6_gram466_run0 :=
  box12112_6_gram466_run0_eq

private def box12112_6_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram466_run0 0 0 3 6 (48086524654056) false).map Grid.toRows)
private def box12112_6_gram466_left : Option (Grid 12) := box12112_6_gram466_leftRows.map Grid.ofRows
private theorem box12112_6_gram466_left_eq : splitChild? row12112Orientation.signs box12112_6_gram466_run0 0 0 3 6 (48086524654056) false = box12112_6_gram466_left := by decide +kernel

private def box12112_6_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram466_run0 0 0 3 6 (48086524654056) true).map Grid.toRows)
private def box12112_6_gram466_right : Option (Grid 12) := box12112_6_gram466_rightRows.map Grid.ofRows
private theorem box12112_6_gram466_right_eq : splitChild? row12112Orientation.signs box12112_6_gram466_run0 0 0 3 6 (48086524654056) true = box12112_6_gram466_right := by decide +kernel

private def box12112_6_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram466_left.bind (run row12112Orientation.signs 32 0x7683b2638063b37290718690b26372638063b3727132907186907683b26372638063b372713286907683b263726380638690b37676838063869080638690806390718690706390717683706391629062653261326032))).map Grid.toRows)
private def box12112_6_gram467_run0 : Option (Grid 12) := box12112_6_gram467_run0Rows.map Grid.ofRows
private theorem box12112_6_gram467_run0_eq : (box12112_6_gram466_left.bind (run row12112Orientation.signs 32 0x7683b2638063b37290718690b26372638063b3727132907186907683b26372638063b372713286907683b263726380638690b37676838063869080638690806390718690706390717683706391629062653261326032)) = box12112_6_gram467_run0 := by decide +kernel

private def box12112_6_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram467_run0.bind (run row12112Orientation.signs 11 0x7683b2638063b37290718690b26372638063b3727132))).map Grid.toRows)
private def box12112_6_gram467_run32 : Option (Grid 12) := box12112_6_gram467_run32Rows.map Grid.ofRows
private theorem box12112_6_gram467_run32_eq : (box12112_6_gram467_run0.bind (run row12112Orientation.signs 11 0x7683b2638063b37290718690b26372638063b3727132)) = box12112_6_gram467_run32 := by decide +kernel

private theorem box12112_6_gram467_run : box12112_6_gram466_left.bind (run row12112Orientation.signs 43 0x7683b2638063b37290718690b26372638063b3727132907186907683b26372638063b372713286907683b263726380638690b37676838063869080638690806390718690706390717683706391629062653261326032) = box12112_6_gram467_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x7683b2638063b37290718690b26372638063b3727132907186907683b26372638063b372713286907683b263726380638690b37676838063869080638690806390718690706390717683706391629062653261326032 box12112_6_gram467_run0_eq (box12112_6_gram467_run32_eq)

private def box12112_6_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram467_run32 0 0 2 8 (-99188796756202) false).map Grid.toRows)
private def box12112_6_gram467_left : Option (Grid 12) := box12112_6_gram467_leftRows.map Grid.ofRows
private theorem box12112_6_gram467_left_eq : splitChild? row12112Orientation.signs box12112_6_gram467_run32 0 0 2 8 (-99188796756202) false = box12112_6_gram467_left := by decide +kernel

private def box12112_6_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram467_run32 0 0 2 8 (-99188796756202) true).map Grid.toRows)
private def box12112_6_gram467_right : Option (Grid 12) := box12112_6_gram467_rightRows.map Grid.ofRows
private theorem box12112_6_gram467_right_eq : splitChild? row12112Orientation.signs box12112_6_gram467_run32 0 0 2 8 (-99188796756202) true = box12112_6_gram467_right := by decide +kernel

private def box12112_6_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram467_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a251512051bab1a5a194b563b263a98265825082b372b172a152a2b19271a25186905120b1a57183b563b2637263806365825082b372b1729071869081305120a1947683728391837183b2637263806390825082b3729362813286908130))).map Grid.toRows)
private def box12112_6_gram468_run0 : Option (Grid 12) := box12112_6_gram468_run0Rows.map Grid.ofRows
private theorem box12112_6_gram468_run0_eq : (box12112_6_gram467_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a251512051bab1a5a194b563b263a98265825082b372b172a152a2b19271a25186905120b1a57183b563b2637263806365825082b372b1729071869081305120a1947683728391837183b2637263806390825082b3729362813286908130)) = box12112_6_gram468_run0 := by decide +kernel

private def box12112_6_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram468_run0.bind (run row12112Orientation.signs 19 0xa1b2b1a2a152a2b1a251512051bab1a5a194b563b263a98265825082b372b172a152a2b19271))).map Grid.toRows)
private def box12112_6_gram468_run32 : Option (Grid 12) := box12112_6_gram468_run32Rows.map Grid.ofRows
private theorem box12112_6_gram468_run32_eq : (box12112_6_gram468_run0.bind (run row12112Orientation.signs 19 0xa1b2b1a2a152a2b1a251512051bab1a5a194b563b263a98265825082b372b172a152a2b19271)) = box12112_6_gram468_run32 := by decide +kernel

private theorem box12112_6_gram468_run : box12112_6_gram467_left.bind (run row12112Orientation.signs 51 0xa1b2b1a2a152a2b1a251512051bab1a5a194b563b263a98265825082b372b172a152a2b19271a25186905120b1a57183b563b2637263806365825082b372b1729071869081305120a1947683728391837183b2637263806390825082b3729362813286908130) = box12112_6_gram468_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xa1b2b1a2a152a2b1a251512051bab1a5a194b563b263a98265825082b372b172a152a2b19271a25186905120b1a57183b563b2637263806365825082b372b1729071869081305120a1947683728391837183b2637263806390825082b3729362813286908130 box12112_6_gram468_run0_eq (box12112_6_gram468_run32_eq)

def box12112_6_gram468 : Tree 12 := .close 51 0xa1b2b1a2a152a2b1a251512051bab1a5a194b563b263a98265825082b372b172a152a2b19271a25186905120b1a57183b563b2637263806365825082b372b1729071869081305120a1947683728391837183b2637263806390825082b3729362813286908130
private theorem box12112_6_gram468_checked : box12112_6_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram467_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram468_run (by decide +kernel)

private def box12112_6_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram467_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a19472837183b56351828132))).map Grid.toRows)
private def box12112_6_gram469_run0 : Option (Grid 12) := box12112_6_gram469_run0Rows.map Grid.ofRows
private theorem box12112_6_gram469_run0_eq : (box12112_6_gram467_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a19472837183b56351828132)) = box12112_6_gram469_run0 := by decide +kernel

private theorem box12112_6_gram469_run : box12112_6_gram467_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a19472837183b56351828132) = box12112_6_gram469_run0 :=
  box12112_6_gram469_run0_eq

def box12112_6_gram469 : Tree 12 := .close 8 0x21b7b1a5a19472837183b56351828132
private theorem box12112_6_gram469_checked : box12112_6_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram467_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram469_run (by decide +kernel)

def box12112_6_gram467 : Tree 12 := .split 43 0x7683b2638063b37290718690b26372638063b3727132907186907683b26372638063b372713286907683b263726380638690b37676838063869080638690806390718690706390717683706391629062653261326032 2 8 (-99188796756202) box12112_6_gram468 box12112_6_gram469
private theorem box12112_6_gram467_checked : box12112_6_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram466_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram467_run box12112_6_gram467_left_eq box12112_6_gram467_right_eq box12112_6_gram468_checked box12112_6_gram469_checked

private def box12112_6_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram466_right.bind (run row12112Orientation.signs 22 0x3061619464324321421042964031648080634391403186909362439192719071706393629162906261326032))).map Grid.toRows)
private def box12112_6_gram470_run0 : Option (Grid 12) := box12112_6_gram470_run0Rows.map Grid.ofRows
private theorem box12112_6_gram470_run0_eq : (box12112_6_gram466_right.bind (run row12112Orientation.signs 22 0x3061619464324321421042964031648080634391403186909362439192719071706393629162906261326032)) = box12112_6_gram470_run0 := by decide +kernel

private theorem box12112_6_gram470_run : box12112_6_gram466_right.bind (run row12112Orientation.signs 22 0x3061619464324321421042964031648080634391403186909362439192719071706393629162906261326032) = box12112_6_gram470_run0 :=
  box12112_6_gram470_run0_eq

def box12112_6_gram470 : Tree 12 := .close 22 0x3061619464324321421042964031648080634391403186909362439192719071706393629162906261326032
private theorem box12112_6_gram470_checked : box12112_6_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram466_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram470_run (by decide +kernel)

def box12112_6_gram466 : Tree 12 := .split 2 0x92717283 3 6 (48086524654056) box12112_6_gram467 box12112_6_gram470
private theorem box12112_6_gram466_checked : box12112_6_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram465_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram466_run box12112_6_gram466_left_eq box12112_6_gram466_right_eq box12112_6_gram467_checked box12112_6_gram470_checked

private def box12112_6_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram465_right.bind (run row12112Orientation.signs 12 0x619491846483863243818461862161838163618286528132))).map Grid.toRows)
private def box12112_6_gram471_run0 : Option (Grid 12) := box12112_6_gram471_run0Rows.map Grid.ofRows
private theorem box12112_6_gram471_run0_eq : (box12112_6_gram465_right.bind (run row12112Orientation.signs 12 0x619491846483863243818461862161838163618286528132)) = box12112_6_gram471_run0 := by decide +kernel

private theorem box12112_6_gram471_run : box12112_6_gram465_right.bind (run row12112Orientation.signs 12 0x619491846483863243818461862161838163618286528132) = box12112_6_gram471_run0 :=
  box12112_6_gram471_run0_eq

def box12112_6_gram471 : Tree 12 := .close 12 0x619491846483863243818461862161838163618286528132
private theorem box12112_6_gram471_checked : box12112_6_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram465_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram471_run (by decide +kernel)

def box12112_6_gram465 : Tree 12 := .split 8 0x7683916291639362b162653261326130 2 8 (-87423006527693) box12112_6_gram466 box12112_6_gram471
private theorem box12112_6_gram465_checked : box12112_6_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram455_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram465_run box12112_6_gram465_left_eq box12112_6_gram465_right_eq box12112_6_gram466_checked box12112_6_gram471_checked

def box12112_6_gram455 : Tree 12 := .split 2 0x92717283 3 6 (36010033564924) box12112_6_gram456 box12112_6_gram465
private theorem box12112_6_gram455_checked : box12112_6_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram454_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram455_run box12112_6_gram455_left_eq box12112_6_gram455_right_eq box12112_6_gram456_checked box12112_6_gram465_checked

private def box12112_6_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram454_right.bind (run row12112Orientation.signs 14 0x71547483548274814381752184214285728371838163618286528132))).map Grid.toRows)
private def box12112_6_gram472_run0 : Option (Grid 12) := box12112_6_gram472_run0Rows.map Grid.ofRows
private theorem box12112_6_gram472_run0_eq : (box12112_6_gram454_right.bind (run row12112Orientation.signs 14 0x71547483548274814381752184214285728371838163618286528132)) = box12112_6_gram472_run0 := by decide +kernel

private theorem box12112_6_gram472_run : box12112_6_gram454_right.bind (run row12112Orientation.signs 14 0x71547483548274814381752184214285728371838163618286528132) = box12112_6_gram472_run0 :=
  box12112_6_gram472_run0_eq

def box12112_6_gram472 : Tree 12 := .close 14 0x71547483548274814381752184214285728371838163618286528132
private theorem box12112_6_gram472_checked : box12112_6_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram454_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram472_run (by decide +kernel)

def box12112_6_gram454 : Tree 12 := .split 6 0x513251205063865265326032 2 8 (-63891426070676) box12112_6_gram455 box12112_6_gram472
private theorem box12112_6_gram454_checked : box12112_6_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram453_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram454_run box12112_6_gram454_left_eq box12112_6_gram454_right_eq box12112_6_gram455_checked box12112_6_gram472_checked

private def box12112_6_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram453_right.bind (run row12112Orientation.signs 12 0x916291709021906292718265726370638652653261326032))).map Grid.toRows)
private def box12112_6_gram473_run0 : Option (Grid 12) := box12112_6_gram473_run0Rows.map Grid.ofRows
private theorem box12112_6_gram473_run0_eq : (box12112_6_gram453_right.bind (run row12112Orientation.signs 12 0x916291709021906292718265726370638652653261326032)) = box12112_6_gram473_run0 := by decide +kernel

private theorem box12112_6_gram473_run : box12112_6_gram453_right.bind (run row12112Orientation.signs 12 0x916291709021906292718265726370638652653261326032) = box12112_6_gram473_run0 :=
  box12112_6_gram473_run0_eq

private def box12112_6_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram473_run0 0 0 2 8 (-73064328850213) false).map Grid.toRows)
private def box12112_6_gram473_left : Option (Grid 12) := box12112_6_gram473_leftRows.map Grid.ofRows
private theorem box12112_6_gram473_left_eq : splitChild? row12112Orientation.signs box12112_6_gram473_run0 0 0 2 8 (-73064328850213) false = box12112_6_gram473_left := by decide +kernel

private def box12112_6_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram473_run0 0 0 2 8 (-73064328850213) true).map Grid.toRows)
private def box12112_6_gram473_right : Option (Grid 12) := box12112_6_gram473_rightRows.map Grid.ofRows
private theorem box12112_6_gram473_right_eq : splitChild? row12112Orientation.signs box12112_6_gram473_run0 0 0 2 8 (-73064328850213) true = box12112_6_gram473_right := by decide +kernel

private def box12112_6_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram473_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283))).map Grid.toRows)
private def box12112_6_gram474_run0 : Option (Grid 12) := box12112_6_gram474_run0Rows.map Grid.ofRows
private theorem box12112_6_gram474_run0_eq : (box12112_6_gram473_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283)) = box12112_6_gram474_run0 := by decide +kernel

private theorem box12112_6_gram474_run : box12112_6_gram473_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283) = box12112_6_gram474_run0 :=
  box12112_6_gram474_run0_eq

private def box12112_6_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram474_run0 0 0 3 6 (84315997921454) false).map Grid.toRows)
private def box12112_6_gram474_left : Option (Grid 12) := box12112_6_gram474_leftRows.map Grid.ofRows
private theorem box12112_6_gram474_left_eq : splitChild? row12112Orientation.signs box12112_6_gram474_run0 0 0 3 6 (84315997921454) false = box12112_6_gram474_left := by decide +kernel

private def box12112_6_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram474_run0 0 0 3 6 (84315997921454) true).map Grid.toRows)
private def box12112_6_gram474_right : Option (Grid 12) := box12112_6_gram474_rightRows.map Grid.ofRows
private theorem box12112_6_gram474_right_eq : splitChild? row12112Orientation.signs box12112_6_gram474_run0 0 0 3 6 (84315997921454) true = box12112_6_gram474_right := by decide +kernel

private def box12112_6_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram474_left.bind (run row12112Orientation.signs 32 0x71b2b142b432b26142616421432142304296409661944031432164304230421040314321b172b13243919071b120b1a4a194b2637263b06370639362916261326032))).map Grid.toRows)
private def box12112_6_gram475_run0 : Option (Grid 12) := box12112_6_gram475_run0Rows.map Grid.ofRows
private theorem box12112_6_gram475_run0_eq : (box12112_6_gram474_left.bind (run row12112Orientation.signs 32 0x71b2b142b432b26142616421432142304296409661944031432164304230421040314321b172b13243919071b120b1a4a194b2637263b06370639362916261326032)) = box12112_6_gram475_run0 := by decide +kernel

private def box12112_6_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram475_run0.bind (run row12112Orientation.signs 1 0x71b2))).map Grid.toRows)
private def box12112_6_gram475_run32 : Option (Grid 12) := box12112_6_gram475_run32Rows.map Grid.ofRows
private theorem box12112_6_gram475_run32_eq : (box12112_6_gram475_run0.bind (run row12112Orientation.signs 1 0x71b2)) = box12112_6_gram475_run32 := by decide +kernel

private theorem box12112_6_gram475_run : box12112_6_gram474_left.bind (run row12112Orientation.signs 33 0x71b2b142b432b26142616421432142304296409661944031432164304230421040314321b172b13243919071b120b1a4a194b2637263b06370639362916261326032) = box12112_6_gram475_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x71b2b142b432b26142616421432142304296409661944031432164304230421040314321b172b13243919071b120b1a4a194b2637263b06370639362916261326032 box12112_6_gram475_run0_eq (box12112_6_gram475_run32_eq)

def box12112_6_gram475 : Tree 12 := .close 33 0x71b2b142b432b26142616421432142304296409661944031432164304230421040314321b172b13243919071b120b1a4a194b2637263b06370639362916261326032
private theorem box12112_6_gram475_checked : box12112_6_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram474_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram475_run (by decide +kernel)

private def box12112_6_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram474_right.bind (run row12112Orientation.signs 32 0xb142b43242616421432142304296b1a46194b372b17264324031432142304296b263b3724031432164304210b263b37240314321728072857563b263726370634391b120a1947683b06393629162653261326032))).map Grid.toRows)
private def box12112_6_gram476_run0 : Option (Grid 12) := box12112_6_gram476_run0Rows.map Grid.ofRows
private theorem box12112_6_gram476_run0_eq : (box12112_6_gram474_right.bind (run row12112Orientation.signs 32 0xb142b43242616421432142304296b1a46194b372b17264324031432142304296b263b3724031432164304210b263b37240314321728072857563b263726370634391b120a1947683b06393629162653261326032)) = box12112_6_gram476_run0 := by decide +kernel

private def box12112_6_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram476_run0.bind (run row12112Orientation.signs 10 0xb142b43242616421432142304296b1a46194b372))).map Grid.toRows)
private def box12112_6_gram476_run32 : Option (Grid 12) := box12112_6_gram476_run32Rows.map Grid.ofRows
private theorem box12112_6_gram476_run32_eq : (box12112_6_gram476_run0.bind (run row12112Orientation.signs 10 0xb142b43242616421432142304296b1a46194b372)) = box12112_6_gram476_run32 := by decide +kernel

private theorem box12112_6_gram476_run : box12112_6_gram474_right.bind (run row12112Orientation.signs 42 0xb142b43242616421432142304296b1a46194b372b17264324031432142304296b263b3724031432164304210b263b37240314321728072857563b263726370634391b120a1947683b06393629162653261326032) = box12112_6_gram476_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb142b43242616421432142304296b1a46194b372b17264324031432142304296b263b3724031432164304210b263b37240314321728072857563b263726370634391b120a1947683b06393629162653261326032 box12112_6_gram476_run0_eq (box12112_6_gram476_run32_eq)

def box12112_6_gram476 : Tree 12 := .close 42 0xb142b43242616421432142304296b1a46194b372b17264324031432142304296b263b3724031432164304210b263b37240314321728072857563b263726370634391b120a1947683b06393629162653261326032
private theorem box12112_6_gram476_checked : box12112_6_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram474_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram476_run (by decide +kernel)

def box12112_6_gram474 : Tree 12 := .split 6 0x421040314391936292717283 3 6 (84315997921454) box12112_6_gram475 box12112_6_gram476
private theorem box12112_6_gram474_checked : box12112_6_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram473_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram474_run box12112_6_gram474_left_eq box12112_6_gram474_right_eq box12112_6_gram475_checked box12112_6_gram476_checked

private def box12112_6_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram473_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_6_gram477_run0 : Option (Grid 12) := box12112_6_gram477_run0Rows.map Grid.ofRows
private theorem box12112_6_gram477_run0_eq : (box12112_6_gram473_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_6_gram477_run0 := by decide +kernel

private theorem box12112_6_gram477_run : box12112_6_gram473_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_6_gram477_run0 :=
  box12112_6_gram477_run0_eq

def box12112_6_gram477 : Tree 12 := .close 2 0x86328620
private theorem box12112_6_gram477_checked : box12112_6_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram473_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram477_run (by decide +kernel)

def box12112_6_gram473 : Tree 12 := .split 12 0x916291709021906292718265726370638652653261326032 2 8 (-73064328850213) box12112_6_gram474 box12112_6_gram477
private theorem box12112_6_gram473_checked : box12112_6_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram453_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram473_run box12112_6_gram473_left_eq box12112_6_gram473_right_eq box12112_6_gram474_checked box12112_6_gram477_checked

def box12112_6_gram453 : Tree 12 := .split 15 0x213042103210213032102130321021303210213061203210425372302130 3 6 (60163015743189) box12112_6_gram454 box12112_6_gram473
theorem box12112_6_gram453_checked : box12112_6_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram419_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram453_run box12112_6_gram453_left_eq box12112_6_gram453_right_eq box12112_6_gram454_checked box12112_6_gram473_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
