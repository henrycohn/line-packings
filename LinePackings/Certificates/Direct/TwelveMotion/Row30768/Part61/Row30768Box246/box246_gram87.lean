module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.Bounds

/-! # Motion replay on coherence interval 246
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box246_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351))).map Grid.toRows)
private def box246_gram87_run0 : Option (Grid 12) := box246_gram87_run0Rows.map Grid.ofRows
private theorem box246_gram87_run0_eq : (box246_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351)) = box246_gram87_run0 := by decide +kernel

private theorem box246_gram87_run : box246_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351) = box246_gram87_run0 :=
  box246_gram87_run0_eq

private def box246_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram87_run0 0 0 1 3 (50728880513712) false).map Grid.toRows)
private def box246_gram87_left : Option (Grid 12) := box246_gram87_leftRows.map Grid.ofRows
private theorem box246_gram87_left_eq : splitChild? (encodedSigns sides) box246_gram87_run0 0 0 1 3 (50728880513712) false = box246_gram87_left := by decide +kernel

private def box246_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram87_run0 0 0 1 3 (50728880513712) true).map Grid.toRows)
private def box246_gram87_right : Option (Grid 12) := box246_gram87_rightRows.map Grid.ofRows
private theorem box246_gram87_right_eq : splitChild? (encodedSigns sides) box246_gram87_run0 0 0 1 3 (50728880513712) true = box246_gram87_right := by decide +kernel

private def box246_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram87_left.bind (run (encodedSigns sides) 28 0x87628731863176313170731063a573958195a5747154879391737153a74397437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box246_gram88_run0 : Option (Grid 12) := box246_gram88_run0Rows.map Grid.ofRows
private theorem box246_gram88_run0_eq : (box246_gram87_left.bind (run (encodedSigns sides) 28 0x87628731863176313170731063a573958195a5747154879391737153a74397437082638173514351a7318731753165318031a13073104310)) = box246_gram88_run0 := by decide +kernel

private theorem box246_gram88_run : box246_gram87_left.bind (run (encodedSigns sides) 28 0x87628731863176313170731063a573958195a5747154879391737153a74397437082638173514351a7318731753165318031a13073104310) = box246_gram88_run0 :=
  box246_gram88_run0_eq

def box246_gram88 : Tree 12 := .close 28 0x87628731863176313170731063a573958195a5747154879391737153a74397437082638173514351a7318731753165318031a13073104310
private theorem box246_gram88_checked : box246_gram88.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram87_left = true :=
  Tree.checkToFrom_close_eq box246_gram88_run (by decide +kernel)

private def box246_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram87_right.bind (run (encodedSigns sides) 5 0xa7316310739460814351))).map Grid.toRows)
private def box246_gram89_run0 : Option (Grid 12) := box246_gram89_run0Rows.map Grid.ofRows
private theorem box246_gram89_run0_eq : (box246_gram87_right.bind (run (encodedSigns sides) 5 0xa7316310739460814351)) = box246_gram89_run0 := by decide +kernel

private theorem box246_gram89_run : box246_gram87_right.bind (run (encodedSigns sides) 5 0xa7316310739460814351) = box246_gram89_run0 :=
  box246_gram89_run0_eq

private def box246_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram89_run0 0 0 3 5 (-82020127468342) false).map Grid.toRows)
private def box246_gram89_left : Option (Grid 12) := box246_gram89_leftRows.map Grid.ofRows
private theorem box246_gram89_left_eq : splitChild? (encodedSigns sides) box246_gram89_run0 0 0 3 5 (-82020127468342) false = box246_gram89_left := by decide +kernel

private def box246_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram89_run0 0 0 3 5 (-82020127468342) true).map Grid.toRows)
private def box246_gram89_right : Option (Grid 12) := box246_gram89_rightRows.map Grid.ofRows
private theorem box246_gram89_right_eq : splitChild? (encodedSigns sides) box246_gram89_run0 0 0 3 5 (-82020127468342) true = box246_gram89_right := by decide +kernel

private def box246_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram89_left.bind (run (encodedSigns sides) 16 0x739471546381608194517531a186819573a4a8539853a15391538053a1434351))).map Grid.toRows)
private def box246_gram90_run0 : Option (Grid 12) := box246_gram90_run0Rows.map Grid.ofRows
private theorem box246_gram90_run0_eq : (box246_gram89_left.bind (run (encodedSigns sides) 16 0x739471546381608194517531a186819573a4a8539853a15391538053a1434351)) = box246_gram90_run0 := by decide +kernel

private theorem box246_gram90_run : box246_gram89_left.bind (run (encodedSigns sides) 16 0x739471546381608194517531a186819573a4a8539853a15391538053a1434351) = box246_gram90_run0 :=
  box246_gram90_run0_eq

private def box246_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram90_run0 0 0 1 3 (61141845037956) false).map Grid.toRows)
private def box246_gram90_left : Option (Grid 12) := box246_gram90_leftRows.map Grid.ofRows
private theorem box246_gram90_left_eq : splitChild? (encodedSigns sides) box246_gram90_run0 0 0 1 3 (61141845037956) false = box246_gram90_left := by decide +kernel

private def box246_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram90_run0 0 0 1 3 (61141845037956) true).map Grid.toRows)
private def box246_gram90_right : Option (Grid 12) := box246_gram90_rightRows.map Grid.ofRows
private theorem box246_gram90_right_eq : splitChild? (encodedSigns sides) box246_gram90_run0 0 0 1 3 (61141845037956) true = box246_gram90_right := by decide +kernel

private def box246_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram90_left.bind (run (encodedSigns sides) 32 0x514343a15361435165a8a186318663a58195a574a893a953a1538672a731873176317531653175909170a1868195a98573a463a47394a57471549083917391538053a143708263814351a7318731753164318031503173106310))).map Grid.toRows)
private def box246_gram91_run0 : Option (Grid 12) := box246_gram91_run0Rows.map Grid.ofRows
private theorem box246_gram91_run0_eq : (box246_gram90_left.bind (run (encodedSigns sides) 32 0x514343a15361435165a8a186318663a58195a574a893a953a1538672a731873176317531653175909170a1868195a98573a463a47394a57471549083917391538053a143708263814351a7318731753164318031503173106310)) = box246_gram91_run0 := by decide +kernel

private def box246_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram91_run0.bind (run (encodedSigns sides) 13 0x514343a15361435165a8a186318663a58195a574a893a953a153))).map Grid.toRows)
private def box246_gram91_run32 : Option (Grid 12) := box246_gram91_run32Rows.map Grid.ofRows
private theorem box246_gram91_run32_eq : (box246_gram91_run0.bind (run (encodedSigns sides) 13 0x514343a15361435165a8a186318663a58195a574a893a953a153)) = box246_gram91_run32 := by decide +kernel

private theorem box246_gram91_run : box246_gram90_left.bind (run (encodedSigns sides) 45 0x514343a15361435165a8a186318663a58195a574a893a953a1538672a731873176317531653175909170a1868195a98573a463a47394a57471549083917391538053a143708263814351a7318731753164318031503173106310) = box246_gram91_run32 :=
  run_from_eq (encodedSigns sides) 32 13 0x514343a15361435165a8a186318663a58195a574a893a953a1538672a731873176317531653175909170a1868195a98573a463a47394a57471549083917391538053a143708263814351a7318731753164318031503173106310 box246_gram91_run0_eq (box246_gram91_run32_eq)

def box246_gram91 : Tree 12 := .close 45 0x514343a15361435165a8a186318663a58195a574a893a953a1538672a731873176317531653175909170a1868195a98573a463a47394a57471549083917391538053a143708263814351a7318731753164318031503173106310
private theorem box246_gram91_checked : box246_gram91.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram90_left = true :=
  Tree.checkToFrom_close_eq box246_gram91_run (by decide +kernel)

private def box246_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram90_right.bind (run (encodedSigns sides) 32 0x50a9a9b6a5749683a953a053a643867263815041a73187317631753164314031731043a6819573a463a4a574715491a3a953a1437082867263818731763175316431731043a6a186819573a463a4a5747154a8939173a953708286726381a7318731763175316431731043a6a1868195a98563a4a5747154917370828672a73187317631753164317590819573a463a473947154908391538053a14343517531643150316310))).map Grid.toRows)
private def box246_gram92_run0 : Option (Grid 12) := box246_gram92_run0Rows.map Grid.ofRows
private theorem box246_gram92_run0_eq : (box246_gram90_right.bind (run (encodedSigns sides) 32 0x50a9a9b6a5749683a953a053a643867263815041a73187317631753164314031731043a6819573a463a4a574715491a3a953a1437082867263818731763175316431731043a6a186819573a463a4a5747154a8939173a953708286726381a7318731763175316431731043a6a1868195a98563a4a5747154917370828672a73187317631753164317590819573a463a473947154908391538053a14343517531643150316310)) = box246_gram92_run0 := by decide +kernel

private def box246_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram92_run0.bind (run (encodedSigns sides) 32 0x50a9a9b6a5749683a953a053a643867263815041a73187317631753164314031731043a6819573a463a4a574715491a3a953a1437082867263818731763175316431731043a6a186819573a463a4a5747154a8939173a953708286726381a731873176317531))).map Grid.toRows)
private def box246_gram92_run32 : Option (Grid 12) := box246_gram92_run32Rows.map Grid.ofRows
private theorem box246_gram92_run32_eq : (box246_gram92_run0.bind (run (encodedSigns sides) 32 0x50a9a9b6a5749683a953a053a643867263815041a73187317631753164314031731043a6819573a463a4a574715491a3a953a1437082867263818731763175316431731043a6a186819573a463a4a5747154a8939173a953708286726381a731873176317531)) = box246_gram92_run32 := by decide +kernel

private def box246_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram92_run32.bind (run (encodedSigns sides) 19 0x50a9a9b6a5749683a953a053a643867263815041a73187317631753164314031731043a68195))).map Grid.toRows)
private def box246_gram92_run64 : Option (Grid 12) := box246_gram92_run64Rows.map Grid.ofRows
private theorem box246_gram92_run64_eq : (box246_gram92_run32.bind (run (encodedSigns sides) 19 0x50a9a9b6a5749683a953a053a643867263815041a73187317631753164314031731043a68195)) = box246_gram92_run64 := by decide +kernel

private theorem box246_gram92_run : box246_gram90_right.bind (run (encodedSigns sides) 83 0x50a9a9b6a5749683a953a053a643867263815041a73187317631753164314031731043a6819573a463a4a574715491a3a953a1437082867263818731763175316431731043a6a186819573a463a4a5747154a8939173a953708286726381a7318731763175316431731043a6a1868195a98563a4a5747154917370828672a73187317631753164317590819573a463a473947154908391538053a14343517531643150316310) = box246_gram92_run64 :=
  run_from_eq (encodedSigns sides) 32 51 0x50a9a9b6a5749683a953a053a643867263815041a73187317631753164314031731043a6819573a463a4a574715491a3a953a1437082867263818731763175316431731043a6a186819573a463a4a5747154a8939173a953708286726381a7318731763175316431731043a6a1868195a98563a4a5747154917370828672a73187317631753164317590819573a463a473947154908391538053a14343517531643150316310 box246_gram92_run0_eq (run_from_eq (encodedSigns sides) 32 19 0x50a9a9b6a5749683a953a053a643867263815041a73187317631753164314031731043a6819573a463a4a574715491a3a953a1437082867263818731763175316431731043a6a186819573a463a4a5747154a8939173a953708286726381a731873176317531 box246_gram92_run32_eq (box246_gram92_run64_eq))

def box246_gram92 : Tree 12 := .close 83 0x50a9a9b6a5749683a953a053a643867263815041a73187317631753164314031731043a6819573a463a4a574715491a3a953a1437082867263818731763175316431731043a6a186819573a463a4a5747154a8939173a953708286726381a7318731763175316431731043a6a1868195a98563a4a5747154917370828672a73187317631753164317590819573a463a473947154908391538053a14343517531643150316310
private theorem box246_gram92_checked : box246_gram92.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram90_right = true :=
  Tree.checkToFrom_close_eq box246_gram92_run (by decide +kernel)

def box246_gram90 : Tree 12 := .split 16 0x739471546381608194517531a186819573a4a8539853a15391538053a1434351 1 3 (61141845037956) box246_gram91 box246_gram92
private theorem box246_gram90_checked : box246_gram90.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram89_left = true :=
  Tree.checkToFrom_split_eq box246_gram90_run box246_gram90_left_eq box246_gram90_right_eq box246_gram91_checked box246_gram92_checked

private def box246_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram89_right.bind (run (encodedSigns sides) 32 0xb1a6b186a18686a58195a6859185b865a57491a3a89365838163a953867287a186a175a1638176316531b570b8a9a18663a58195b094a57491a3b893a893a7938793a953a15370828672873176317531653163a5a574715494515041a7317531653140317590a1868195a98573a463a4b394739471549083a8539853a1539153805343517531))).map Grid.toRows)
private def box246_gram93_run0 : Option (Grid 12) := box246_gram93_run0Rows.map Grid.ofRows
private theorem box246_gram93_run0_eq : (box246_gram89_right.bind (run (encodedSigns sides) 32 0xb1a6b186a18686a58195a6859185b865a57491a3a89365838163a953867287a186a175a1638176316531b570b8a9a18663a58195b094a57491a3b893a893a7938793a953a15370828672873176317531653163a5a574715494515041a7317531653140317590a1868195a98573a463a4b394739471549083a8539853a1539153805343517531)) = box246_gram93_run0 := by decide +kernel

private def box246_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram93_run0.bind (run (encodedSigns sides) 32 0xb1a6b186a18686a58195a6859185b865a57491a3a89365838163a953867287a186a175a1638176316531b570b8a9a18663a58195b094a57491a3b893a893a7938793a953a153))).map Grid.toRows)
private def box246_gram93_run32 : Option (Grid 12) := box246_gram93_run32Rows.map Grid.ofRows
private theorem box246_gram93_run32_eq : (box246_gram93_run0.bind (run (encodedSigns sides) 32 0xb1a6b186a18686a58195a6859185b865a57491a3a89365838163a953867287a186a175a1638176316531b570b8a9a18663a58195b094a57491a3b893a893a7938793a953a153)) = box246_gram93_run32 := by decide +kernel

private def box246_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram93_run32.bind (run (encodedSigns sides) 3 0xb1a6b186a186))).map Grid.toRows)
private def box246_gram93_run64 : Option (Grid 12) := box246_gram93_run64Rows.map Grid.ofRows
private theorem box246_gram93_run64_eq : (box246_gram93_run32.bind (run (encodedSigns sides) 3 0xb1a6b186a186)) = box246_gram93_run64 := by decide +kernel

private theorem box246_gram93_run : box246_gram89_right.bind (run (encodedSigns sides) 67 0xb1a6b186a18686a58195a6859185b865a57491a3a89365838163a953867287a186a175a1638176316531b570b8a9a18663a58195b094a57491a3b893a893a7938793a953a15370828672873176317531653163a5a574715494515041a7317531653140317590a1868195a98573a463a4b394739471549083a8539853a1539153805343517531) = box246_gram93_run64 :=
  run_from_eq (encodedSigns sides) 32 35 0xb1a6b186a18686a58195a6859185b865a57491a3a89365838163a953867287a186a175a1638176316531b570b8a9a18663a58195b094a57491a3b893a893a7938793a953a15370828672873176317531653163a5a574715494515041a7317531653140317590a1868195a98573a463a4b394739471549083a8539853a1539153805343517531 box246_gram93_run0_eq (run_from_eq (encodedSigns sides) 32 3 0xb1a6b186a18686a58195a6859185b865a57491a3a89365838163a953867287a186a175a1638176316531b570b8a9a18663a58195b094a57491a3b893a893a7938793a953a153 box246_gram93_run32_eq (box246_gram93_run64_eq))

def box246_gram93 : Tree 12 := .close 67 0xb1a6b186a18686a58195a6859185b865a57491a3a89365838163a953867287a186a175a1638176316531b570b8a9a18663a58195b094a57491a3b893a893a7938793a953a15370828672873176317531653163a5a574715494515041a7317531653140317590a1868195a98573a463a4b394739471549083a8539853a1539153805343517531
private theorem box246_gram93_checked : box246_gram93.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram89_right = true :=
  Tree.checkToFrom_close_eq box246_gram93_run (by decide +kernel)

def box246_gram89 : Tree 12 := .split 5 0xa7316310739460814351 3 5 (-82020127468342) box246_gram90 box246_gram93
private theorem box246_gram89_checked : box246_gram89.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram87_right = true :=
  Tree.checkToFrom_split_eq box246_gram89_run box246_gram89_left_eq box246_gram89_right_eq box246_gram90_checked box246_gram93_checked

def box246_gram87 : Tree 12 := .split 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351 1 3 (50728880513712) box246_gram88 box246_gram89
theorem box246_gram87_checked : box246_gram87.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram67_right = true :=
  Tree.checkToFrom_split_eq box246_gram87_run box246_gram87_left_eq box246_gram87_right_eq box246_gram88_checked box246_gram89_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
