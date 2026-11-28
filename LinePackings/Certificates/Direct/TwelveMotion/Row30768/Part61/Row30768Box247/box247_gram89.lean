module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

/-! # Motion replay on coherence interval 247
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box247_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram69_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351))).map Grid.toRows)
private def box247_gram89_run0 : Option (Grid 12) := box247_gram89_run0Rows.map Grid.ofRows
private theorem box247_gram89_run0_eq : (box247_gram69_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351)) = box247_gram89_run0 := by decide +kernel

private theorem box247_gram89_run : box247_gram69_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351) = box247_gram89_run0 :=
  box247_gram89_run0_eq

private def box247_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram89_run0 0 0 1 3 (50780305950504) false).map Grid.toRows)
private def box247_gram89_left : Option (Grid 12) := box247_gram89_leftRows.map Grid.ofRows
private theorem box247_gram89_left_eq : splitChild? (encodedSigns sides) box247_gram89_run0 0 0 1 3 (50780305950504) false = box247_gram89_left := by decide +kernel

private def box247_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram89_run0 0 0 1 3 (50780305950504) true).map Grid.toRows)
private def box247_gram89_right : Option (Grid 12) := box247_gram89_rightRows.map Grid.ofRows
private theorem box247_gram89_right_eq : splitChild? (encodedSigns sides) box247_gram89_run0 0 0 1 3 (50780305950504) true = box247_gram89_right := by decide +kernel

private def box247_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram89_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a573958195a5747154879391737153a74397437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box247_gram90_run0 : Option (Grid 12) := box247_gram90_run0Rows.map Grid.ofRows
private theorem box247_gram90_run0_eq : (box247_gram89_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a573958195a5747154879391737153a74397437082638173514351a731873175316531a13073104310)) = box247_gram90_run0 := by decide +kernel

private theorem box247_gram90_run : box247_gram89_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a573958195a5747154879391737153a74397437082638173514351a731873175316531a13073104310) = box247_gram90_run0 :=
  box247_gram90_run0_eq

def box247_gram90 : Tree 12 := .close 27 0x87628731863176313170731063a573958195a5747154879391737153a74397437082638173514351a731873175316531a13073104310
private theorem box247_gram90_checked : box247_gram90.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram89_left = true :=
  Tree.checkToFrom_close_eq box247_gram90_run (by decide +kernel)

private def box247_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram89_right.bind (run (encodedSigns sides) 7 0x5041a73140316310739460814351))).map Grid.toRows)
private def box247_gram91_run0 : Option (Grid 12) := box247_gram91_run0Rows.map Grid.ofRows
private theorem box247_gram91_run0_eq : (box247_gram89_right.bind (run (encodedSigns sides) 7 0x5041a73140316310739460814351)) = box247_gram91_run0 := by decide +kernel

private theorem box247_gram91_run : box247_gram89_right.bind (run (encodedSigns sides) 7 0x5041a73140316310739460814351) = box247_gram91_run0 :=
  box247_gram91_run0_eq

private def box247_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram91_run0 0 0 3 5 (-82029097574227) false).map Grid.toRows)
private def box247_gram91_left : Option (Grid 12) := box247_gram91_leftRows.map Grid.ofRows
private theorem box247_gram91_left_eq : splitChild? (encodedSigns sides) box247_gram91_run0 0 0 3 5 (-82029097574227) false = box247_gram91_left := by decide +kernel

private def box247_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram91_run0 0 0 3 5 (-82029097574227) true).map Grid.toRows)
private def box247_gram91_right : Option (Grid 12) := box247_gram91_rightRows.map Grid.ofRows
private theorem box247_gram91_right_eq : splitChild? (encodedSigns sides) box247_gram91_run0 0 0 3 5 (-82029097574227) true = box247_gram91_right := by decide +kernel

private def box247_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram91_left.bind (run (encodedSigns sides) 18 0x87937394715463816081945175317590a18681959083a8539853a15391538053a1434351))).map Grid.toRows)
private def box247_gram92_run0 : Option (Grid 12) := box247_gram92_run0Rows.map Grid.ofRows
private theorem box247_gram92_run0_eq : (box247_gram91_left.bind (run (encodedSigns sides) 18 0x87937394715463816081945175317590a18681959083a8539853a15391538053a1434351)) = box247_gram92_run0 := by decide +kernel

private theorem box247_gram92_run : box247_gram91_left.bind (run (encodedSigns sides) 18 0x87937394715463816081945175317590a18681959083a8539853a15391538053a1434351) = box247_gram92_run0 :=
  box247_gram92_run0_eq

private def box247_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram92_run0 0 0 1 3 (61185420458373) false).map Grid.toRows)
private def box247_gram92_left : Option (Grid 12) := box247_gram92_leftRows.map Grid.ofRows
private theorem box247_gram92_left_eq : splitChild? (encodedSigns sides) box247_gram92_run0 0 0 1 3 (61185420458373) false = box247_gram92_left := by decide +kernel

private def box247_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram92_run0 0 0 1 3 (61185420458373) true).map Grid.toRows)
private def box247_gram92_right : Option (Grid 12) := box247_gram92_rightRows.map Grid.ofRows
private theorem box247_gram92_right_eq : splitChild? (encodedSigns sides) box247_gram92_run0 0 0 1 3 (61185420458373) true = box247_gram92_right := by decide +kernel

private def box247_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram92_left.bind (run (encodedSigns sides) 32 0x514343a15361435165a8a186318663a58195a574a893a953a1538672a73187317631753165319170a1868195a98573a463a47394a574715491739153a1437082867263814351a731873176317531643173106310))).map Grid.toRows)
private def box247_gram93_run0 : Option (Grid 12) := box247_gram93_run0Rows.map Grid.ofRows
private theorem box247_gram93_run0_eq : (box247_gram92_left.bind (run (encodedSigns sides) 32 0x514343a15361435165a8a186318663a58195a574a893a953a1538672a73187317631753165319170a1868195a98573a463a47394a574715491739153a1437082867263814351a731873176317531643173106310)) = box247_gram93_run0 := by decide +kernel

private def box247_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram93_run0.bind (run (encodedSigns sides) 10 0x514343a15361435165a8a186318663a58195a574))).map Grid.toRows)
private def box247_gram93_run32 : Option (Grid 12) := box247_gram93_run32Rows.map Grid.ofRows
private theorem box247_gram93_run32_eq : (box247_gram93_run0.bind (run (encodedSigns sides) 10 0x514343a15361435165a8a186318663a58195a574)) = box247_gram93_run32 := by decide +kernel

private theorem box247_gram93_run : box247_gram92_left.bind (run (encodedSigns sides) 42 0x514343a15361435165a8a186318663a58195a574a893a953a1538672a73187317631753165319170a1868195a98573a463a47394a574715491739153a1437082867263814351a731873176317531643173106310) = box247_gram93_run32 :=
  run_from_eq (encodedSigns sides) 32 10 0x514343a15361435165a8a186318663a58195a574a893a953a1538672a73187317631753165319170a1868195a98573a463a47394a574715491739153a1437082867263814351a731873176317531643173106310 box247_gram93_run0_eq (box247_gram93_run32_eq)

def box247_gram93 : Tree 12 := .close 42 0x514343a15361435165a8a186318663a58195a574a893a953a1538672a73187317631753165319170a1868195a98573a463a47394a574715491739153a1437082867263814351a731873176317531643173106310
private theorem box247_gram93_checked : box247_gram93.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram92_left = true :=
  Tree.checkToFrom_close_eq box247_gram93_run (by decide +kernel)

private def box247_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram92_right.bind (run (encodedSigns sides) 32 0x9863985386726381534187ba96ba76baa6b8b8a643a6b86563a4b8939683a953a64386726381873176316531643143a68195b36573a463a4a574715491a386726381a73187317631753165316431b5707310b3a965a843a6a1868195b06573a463a4a5747154a8939173a953a153708286726381a73187317631753165316431b570731043a6a1868195a98563a4b094a5747154917370828672a7318731763175316431a186819573a463a47394715491538053a14343517531643150316310))).map Grid.toRows)
private def box247_gram94_run0 : Option (Grid 12) := box247_gram94_run0Rows.map Grid.ofRows
private theorem box247_gram94_run0_eq : (box247_gram92_right.bind (run (encodedSigns sides) 32 0x9863985386726381534187ba96ba76baa6b8b8a643a6b86563a4b8939683a953a64386726381873176316531643143a68195b36573a463a4a574715491a386726381a73187317631753165316431b5707310b3a965a843a6a1868195b06573a463a4a5747154a8939173a953a153708286726381a73187317631753165316431b570731043a6a1868195a98563a4b094a5747154917370828672a7318731763175316431a186819573a463a47394715491538053a14343517531643150316310)) = box247_gram94_run0 := by decide +kernel

private def box247_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram94_run0.bind (run (encodedSigns sides) 32 0x9863985386726381534187ba96ba76baa6b8b8a643a6b86563a4b8939683a953a64386726381873176316531643143a68195b36573a463a4a574715491a386726381a73187317631753165316431b5707310b3a965a843a6a1868195b06573a463a4a5747154a8939173a953a153708286726381a73187317631753165316431))).map Grid.toRows)
private def box247_gram94_run32 : Option (Grid 12) := box247_gram94_run32Rows.map Grid.ofRows
private theorem box247_gram94_run32_eq : (box247_gram94_run0.bind (run (encodedSigns sides) 32 0x9863985386726381534187ba96ba76baa6b8b8a643a6b86563a4b8939683a953a64386726381873176316531643143a68195b36573a463a4a574715491a386726381a73187317631753165316431b5707310b3a965a843a6a1868195b06573a463a4a5747154a8939173a953a153708286726381a73187317631753165316431)) = box247_gram94_run32 := by decide +kernel

private def box247_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram94_run32.bind (run (encodedSigns sides) 32 0x9863985386726381534187ba96ba76baa6b8b8a643a6b86563a4b8939683a953a64386726381873176316531643143a68195b36573a463a4a574715491a38672))).map Grid.toRows)
private def box247_gram94_run64 : Option (Grid 12) := box247_gram94_run64Rows.map Grid.ofRows
private theorem box247_gram94_run64_eq : (box247_gram94_run32.bind (run (encodedSigns sides) 32 0x9863985386726381534187ba96ba76baa6b8b8a643a6b86563a4b8939683a953a64386726381873176316531643143a68195b36573a463a4a574715491a38672)) = box247_gram94_run64 := by decide +kernel

private theorem box247_gram94_run : box247_gram92_right.bind (run (encodedSigns sides) 96 0x9863985386726381534187ba96ba76baa6b8b8a643a6b86563a4b8939683a953a64386726381873176316531643143a68195b36573a463a4a574715491a386726381a73187317631753165316431b5707310b3a965a843a6a1868195b06573a463a4a5747154a8939173a953a153708286726381a73187317631753165316431b570731043a6a1868195a98563a4b094a5747154917370828672a7318731763175316431a186819573a463a47394715491538053a14343517531643150316310) = box247_gram94_run64 :=
  run_from_eq (encodedSigns sides) 32 64 0x9863985386726381534187ba96ba76baa6b8b8a643a6b86563a4b8939683a953a64386726381873176316531643143a68195b36573a463a4a574715491a386726381a73187317631753165316431b5707310b3a965a843a6a1868195b06573a463a4a5747154a8939173a953a153708286726381a73187317631753165316431b570731043a6a1868195a98563a4b094a5747154917370828672a7318731763175316431a186819573a463a47394715491538053a14343517531643150316310 box247_gram94_run0_eq (run_from_eq (encodedSigns sides) 32 32 0x9863985386726381534187ba96ba76baa6b8b8a643a6b86563a4b8939683a953a64386726381873176316531643143a68195b36573a463a4a574715491a386726381a73187317631753165316431b5707310b3a965a843a6a1868195b06573a463a4a5747154a8939173a953a153708286726381a73187317631753165316431 box247_gram94_run32_eq (box247_gram94_run64_eq))

def box247_gram94 : Tree 12 := .close 96 0x9863985386726381534187ba96ba76baa6b8b8a643a6b86563a4b8939683a953a64386726381873176316531643143a68195b36573a463a4a574715491a386726381a73187317631753165316431b5707310b3a965a843a6a1868195b06573a463a4a5747154a8939173a953a153708286726381a73187317631753165316431b570731043a6a1868195a98563a4b094a5747154917370828672a7318731763175316431a186819573a463a47394715491538053a14343517531643150316310
private theorem box247_gram94_checked : box247_gram94.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram92_right = true :=
  Tree.checkToFrom_close_eq box247_gram94_run (by decide +kernel)

def box247_gram92 : Tree 12 := .split 18 0x87937394715463816081945175317590a18681959083a8539853a15391538053a1434351 1 3 (61185420458373) box247_gram93 box247_gram94
private theorem box247_gram92_checked : box247_gram92.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram91_left = true :=
  Tree.checkToFrom_split_eq box247_gram92_run box247_gram92_left_eq box247_gram92_right_eq box247_gram93_checked box247_gram94_checked

private def box247_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram91_right.bind (run (encodedSigns sides) 32 0x43a6438686a563a563858465a5746583867287a186a175a1638164517631653165a8a18663a58195a574715491a3a893a793a953a15386728731763175316531759063a5a9857394a57471549083805394515041a7317531653140317590a186819573a463a4739471549083a8539853a1539153805343517531))).map Grid.toRows)
private def box247_gram95_run0 : Option (Grid 12) := box247_gram95_run0Rows.map Grid.ofRows
private theorem box247_gram95_run0_eq : (box247_gram91_right.bind (run (encodedSigns sides) 32 0x43a6438686a563a563858465a5746583867287a186a175a1638164517631653165a8a18663a58195a574715491a3a893a793a953a15386728731763175316531759063a5a9857394a57471549083805394515041a7317531653140317590a186819573a463a4739471549083a8539853a1539153805343517531)) = box247_gram95_run0 := by decide +kernel

private def box247_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram95_run0.bind (run (encodedSigns sides) 29 0x43a6438686a563a563858465a5746583867287a186a175a1638164517631653165a8a18663a58195a574715491a3a893a793a953a15386728731))).map Grid.toRows)
private def box247_gram95_run32 : Option (Grid 12) := box247_gram95_run32Rows.map Grid.ofRows
private theorem box247_gram95_run32_eq : (box247_gram95_run0.bind (run (encodedSigns sides) 29 0x43a6438686a563a563858465a5746583867287a186a175a1638164517631653165a8a18663a58195a574715491a3a893a793a953a15386728731)) = box247_gram95_run32 := by decide +kernel

private theorem box247_gram95_run : box247_gram91_right.bind (run (encodedSigns sides) 61 0x43a6438686a563a563858465a5746583867287a186a175a1638164517631653165a8a18663a58195a574715491a3a893a793a953a15386728731763175316531759063a5a9857394a57471549083805394515041a7317531653140317590a186819573a463a4739471549083a8539853a1539153805343517531) = box247_gram95_run32 :=
  run_from_eq (encodedSigns sides) 32 29 0x43a6438686a563a563858465a5746583867287a186a175a1638164517631653165a8a18663a58195a574715491a3a893a793a953a15386728731763175316531759063a5a9857394a57471549083805394515041a7317531653140317590a186819573a463a4739471549083a8539853a1539153805343517531 box247_gram95_run0_eq (box247_gram95_run32_eq)

def box247_gram95 : Tree 12 := .close 61 0x43a6438686a563a563858465a5746583867287a186a175a1638164517631653165a8a18663a58195a574715491a3a893a793a953a15386728731763175316531759063a5a9857394a57471549083805394515041a7317531653140317590a186819573a463a4739471549083a8539853a1539153805343517531
private theorem box247_gram95_checked : box247_gram95.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram91_right = true :=
  Tree.checkToFrom_close_eq box247_gram95_run (by decide +kernel)

def box247_gram91 : Tree 12 := .split 7 0x5041a73140316310739460814351 3 5 (-82029097574227) box247_gram92 box247_gram95
private theorem box247_gram91_checked : box247_gram91.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram89_right = true :=
  Tree.checkToFrom_split_eq box247_gram91_run box247_gram91_left_eq box247_gram91_right_eq box247_gram92_checked box247_gram95_checked

def box247_gram89 : Tree 12 := .split 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351 1 3 (50780305950504) box247_gram90 box247_gram91
theorem box247_gram89_checked : box247_gram89.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram69_right = true :=
  Tree.checkToFrom_split_eq box247_gram89_run box247_gram89_left_eq box247_gram89_right_eq box247_gram90_checked box247_gram91_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
