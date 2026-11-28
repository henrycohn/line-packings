module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box241.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box241.Bounds

/-! # Motion replay on coherence interval 241
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box241_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351))).map Grid.toRows)
private def box241_gram87_run0 : Option (Grid 12) := box241_gram87_run0Rows.map Grid.ofRows
private theorem box241_gram87_run0_eq : (box241_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351)) = box241_gram87_run0 := by decide +kernel

private theorem box241_gram87_run : box241_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351) = box241_gram87_run0 :=
  box241_gram87_run0_eq

private def box241_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram87_run0 0 0 1 3 (50471746366036) false).map Grid.toRows)
private def box241_gram87_left : Option (Grid 12) := box241_gram87_leftRows.map Grid.ofRows
private theorem box241_gram87_left_eq : splitChild? (encodedSigns sides) box241_gram87_run0 0 0 1 3 (50471746366036) false = box241_gram87_left := by decide +kernel

private def box241_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram87_run0 0 0 1 3 (50471746366036) true).map Grid.toRows)
private def box241_gram87_right : Option (Grid 12) := box241_gram87_rightRows.map Grid.ofRows
private theorem box241_gram87_right_eq : splitChild? (encodedSigns sides) box241_gram87_run0 0 0 1 3 (50471746366036) true = box241_gram87_right := by decide +kernel

private def box241_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram87_left.bind (run (encodedSigns sides) 28 0x87628731863176313170731063a581957394a574715487939473917397537153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box241_gram88_run0 : Option (Grid 12) := box241_gram88_run0Rows.map Grid.ofRows
private theorem box241_gram88_run0_eq : (box241_gram87_left.bind (run (encodedSigns sides) 28 0x87628731863176313170731063a581957394a574715487939473917397537153a7437082638173514351a731873175316531a13073104310)) = box241_gram88_run0 := by decide +kernel

private theorem box241_gram88_run : box241_gram87_left.bind (run (encodedSigns sides) 28 0x87628731863176313170731063a581957394a574715487939473917397537153a7437082638173514351a731873175316531a13073104310) = box241_gram88_run0 :=
  box241_gram88_run0_eq

def box241_gram88 : Tree 12 := .close 28 0x87628731863176313170731063a581957394a574715487939473917397537153a7437082638173514351a731873175316531a13073104310
private theorem box241_gram88_checked : box241_gram88.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram87_left = true :=
  Tree.checkToFrom_close_eq box241_gram88_run (by decide +kernel)

private def box241_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram87_right.bind (run (encodedSigns sides) 5 0x5041a731403173944351))).map Grid.toRows)
private def box241_gram89_run0 : Option (Grid 12) := box241_gram89_run0Rows.map Grid.ofRows
private theorem box241_gram89_run0_eq : (box241_gram87_right.bind (run (encodedSigns sides) 5 0x5041a731403173944351)) = box241_gram89_run0 := by decide +kernel

private theorem box241_gram89_run : box241_gram87_right.bind (run (encodedSigns sides) 5 0x5041a731403173944351) = box241_gram89_run0 :=
  box241_gram89_run0_eq

private def box241_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram89_run0 0 0 3 5 (-81975072256618) false).map Grid.toRows)
private def box241_gram89_left : Option (Grid 12) := box241_gram89_leftRows.map Grid.ofRows
private theorem box241_gram89_left_eq : splitChild? (encodedSigns sides) box241_gram89_run0 0 0 3 5 (-81975072256618) false = box241_gram89_left := by decide +kernel

private def box241_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram89_run0 0 0 3 5 (-81975072256618) true).map Grid.toRows)
private def box241_gram89_right : Option (Grid 12) := box241_gram89_rightRows.map Grid.ofRows
private theorem box241_gram89_right_eq : splitChild? (encodedSigns sides) box241_gram89_run0 0 0 3 5 (-81975072256618) true = box241_gram89_right := by decide +kernel

private def box241_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram89_left.bind (run (encodedSigns sides) 32 0x8793a153708263816081873181957394a5749451a73175319170a1868195739471547082945187317531917071547082873175317590819573a49083a8539853a15391538053a1434351))).map Grid.toRows)
private def box241_gram90_run0 : Option (Grid 12) := box241_gram90_run0Rows.map Grid.ofRows
private theorem box241_gram90_run0_eq : (box241_gram89_left.bind (run (encodedSigns sides) 32 0x8793a153708263816081873181957394a5749451a73175319170a1868195739471547082945187317531917071547082873175317590819573a49083a8539853a15391538053a1434351)) = box241_gram90_run0 := by decide +kernel

private def box241_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram90_run0.bind (run (encodedSigns sides) 5 0x8793a153708263816081))).map Grid.toRows)
private def box241_gram90_run32 : Option (Grid 12) := box241_gram90_run32Rows.map Grid.ofRows
private theorem box241_gram90_run32_eq : (box241_gram90_run0.bind (run (encodedSigns sides) 5 0x8793a153708263816081)) = box241_gram90_run32 := by decide +kernel

private theorem box241_gram90_run : box241_gram89_left.bind (run (encodedSigns sides) 37 0x8793a153708263816081873181957394a5749451a73175319170a1868195739471547082945187317531917071547082873175317590819573a49083a8539853a15391538053a1434351) = box241_gram90_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0x8793a153708263816081873181957394a5749451a73175319170a1868195739471547082945187317531917071547082873175317590819573a49083a8539853a15391538053a1434351 box241_gram90_run0_eq (box241_gram90_run32_eq)

private def box241_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram90_run32 0 0 1 3 (60923903231355) false).map Grid.toRows)
private def box241_gram90_left : Option (Grid 12) := box241_gram90_leftRows.map Grid.ofRows
private theorem box241_gram90_left_eq : splitChild? (encodedSigns sides) box241_gram90_run32 0 0 1 3 (60923903231355) false = box241_gram90_left := by decide +kernel

private def box241_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram90_run32 0 0 1 3 (60923903231355) true).map Grid.toRows)
private def box241_gram90_right : Option (Grid 12) := box241_gram90_rightRows.map Grid.ofRows
private theorem box241_gram90_right_eq : splitChild? (encodedSigns sides) box241_gram90_run32 0 0 1 3 (60923903231355) true = box241_gram90_right := by decide +kernel

private def box241_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram90_left.bind (run (encodedSigns sides) 32 0x50a9a9b6a685a574a8939683a95386726381a7318731763175316531a0317590a1868195a98573a463a47394a5747154908391538053a1438672638143515041a731873176317531643180314031917073106310))).map Grid.toRows)
private def box241_gram91_run0 : Option (Grid 12) := box241_gram91_run0Rows.map Grid.ofRows
private theorem box241_gram91_run0_eq : (box241_gram90_left.bind (run (encodedSigns sides) 32 0x50a9a9b6a685a574a8939683a95386726381a7318731763175316531a0317590a1868195a98573a463a47394a5747154908391538053a1438672638143515041a731873176317531643180314031917073106310)) = box241_gram91_run0 := by decide +kernel

private def box241_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram91_run0.bind (run (encodedSigns sides) 10 0x50a9a9b6a685a574a8939683a95386726381a731))).map Grid.toRows)
private def box241_gram91_run32 : Option (Grid 12) := box241_gram91_run32Rows.map Grid.ofRows
private theorem box241_gram91_run32_eq : (box241_gram91_run0.bind (run (encodedSigns sides) 10 0x50a9a9b6a685a574a8939683a95386726381a731)) = box241_gram91_run32 := by decide +kernel

private theorem box241_gram91_run : box241_gram90_left.bind (run (encodedSigns sides) 42 0x50a9a9b6a685a574a8939683a95386726381a7318731763175316531a0317590a1868195a98573a463a47394a5747154908391538053a1438672638143515041a731873176317531643180314031917073106310) = box241_gram91_run32 :=
  run_from_eq (encodedSigns sides) 32 10 0x50a9a9b6a685a574a8939683a95386726381a7318731763175316531a0317590a1868195a98573a463a47394a5747154908391538053a1438672638143515041a731873176317531643180314031917073106310 box241_gram91_run0_eq (box241_gram91_run32_eq)

def box241_gram91 : Tree 12 := .close 42 0x50a9a9b6a685a574a8939683a95386726381a7318731763175316531a0317590a1868195a98573a463a47394a5747154908391538053a1438672638143515041a731873176317531643180314031917073106310
private theorem box241_gram91_checked : box241_gram91.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram90_left = true :=
  Tree.checkToFrom_close_eq box241_gram91_run (by decide +kernel)

private def box241_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram90_right.bind (run (encodedSigns sides) 32 0xb864b4a3b8939853867287b1b381b871b86153418731643176bab1a8b8a643a6b1868195b865846573a463a491a3b893a643a143867263816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574b893a8939173a953a0537082867263815041a73187317631653164314031b570731043a68195a985b06563a4a5747154917370828672a73187317631753165316431b570819573a463a4b3947394b094715491538053a143435175316431603150316310))).map Grid.toRows)
private def box241_gram92_run0 : Option (Grid 12) := box241_gram92_run0Rows.map Grid.ofRows
private theorem box241_gram92_run0_eq : (box241_gram90_right.bind (run (encodedSigns sides) 32 0xb864b4a3b8939853867287b1b381b871b86153418731643176bab1a8b8a643a6b1868195b865846573a463a491a3b893a643a143867263816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574b893a8939173a953a0537082867263815041a73187317631653164314031b570731043a68195a985b06563a4a5747154917370828672a73187317631753165316431b570819573a463a4b3947394b094715491538053a143435175316431603150316310)) = box241_gram92_run0 := by decide +kernel

private def box241_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram92_run0.bind (run (encodedSigns sides) 32 0xb864b4a3b8939853867287b1b381b871b86153418731643176bab1a8b8a643a6b1868195b865846573a463a491a3b893a643a143867263816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574b893a8939173a953a0537082867263815041a73187317631653164314031b570731043a6))).map Grid.toRows)
private def box241_gram92_run32 : Option (Grid 12) := box241_gram92_run32Rows.map Grid.ofRows
private theorem box241_gram92_run32_eq : (box241_gram92_run0.bind (run (encodedSigns sides) 32 0xb864b4a3b8939853867287b1b381b871b86153418731643176bab1a8b8a643a6b1868195b865846573a463a491a3b893a643a143867263816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574b893a8939173a953a0537082867263815041a73187317631653164314031b570731043a6)) = box241_gram92_run32 := by decide +kernel

private def box241_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram92_run32.bind (run (encodedSigns sides) 32 0xb864b4a3b8939853867287b1b381b871b86153418731643176bab1a8b8a643a6b1868195b865846573a463a491a3b893a643a143867263816451873176316531))).map Grid.toRows)
private def box241_gram92_run64 : Option (Grid 12) := box241_gram92_run64Rows.map Grid.ofRows
private theorem box241_gram92_run64_eq : (box241_gram92_run32.bind (run (encodedSigns sides) 32 0xb864b4a3b8939853867287b1b381b871b86153418731643176bab1a8b8a643a6b1868195b865846573a463a491a3b893a643a143867263816451873176316531)) = box241_gram92_run64 := by decide +kernel

private theorem box241_gram92_run : box241_gram90_right.bind (run (encodedSigns sides) 96 0xb864b4a3b8939853867287b1b381b871b86153418731643176bab1a8b8a643a6b1868195b865846573a463a491a3b893a643a143867263816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574b893a8939173a953a0537082867263815041a73187317631653164314031b570731043a68195a985b06563a4a5747154917370828672a73187317631753165316431b570819573a463a4b3947394b094715491538053a143435175316431603150316310) = box241_gram92_run64 :=
  run_from_eq (encodedSigns sides) 32 64 0xb864b4a3b8939853867287b1b381b871b86153418731643176bab1a8b8a643a6b1868195b865846573a463a491a3b893a643a143867263816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574b893a8939173a953a0537082867263815041a73187317631653164314031b570731043a68195a985b06563a4a5747154917370828672a73187317631753165316431b570819573a463a4b3947394b094715491538053a143435175316431603150316310 box241_gram92_run0_eq (run_from_eq (encodedSigns sides) 32 32 0xb864b4a3b8939853867287b1b381b871b86153418731643176bab1a8b8a643a6b1868195b865846573a463a491a3b893a643a143867263816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574b893a8939173a953a0537082867263815041a73187317631653164314031b570731043a6 box241_gram92_run32_eq (box241_gram92_run64_eq))

def box241_gram92 : Tree 12 := .close 96 0xb864b4a3b8939853867287b1b381b871b86153418731643176bab1a8b8a643a6b1868195b865846573a463a491a3b893a643a143867263816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574b893a8939173a953a0537082867263815041a73187317631653164314031b570731043a68195a985b06563a4a5747154917370828672a73187317631753165316431b570819573a463a4b3947394b094715491538053a143435175316431603150316310
private theorem box241_gram92_checked : box241_gram92.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram90_right = true :=
  Tree.checkToFrom_close_eq box241_gram92_run (by decide +kernel)

def box241_gram90 : Tree 12 := .split 37 0x8793a153708263816081873181957394a5749451a73175319170a1868195739471547082945187317531917071547082873175317590819573a49083a8539853a15391538053a1434351 1 3 (60923903231355) box241_gram91 box241_gram92
private theorem box241_gram90_checked : box241_gram90.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram89_left = true :=
  Tree.checkToFrom_split_eq box241_gram90_run box241_gram90_left_eq box241_gram90_right_eq box241_gram91_checked box241_gram92_checked

private def box241_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram89_right.bind (run (encodedSigns sides) 32 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653163a5a5747154a731753165316310a18660a58195a98573a463a47394a57471549853a1539153a053a143435175316531))).map Grid.toRows)
private def box241_gram93_run0 : Option (Grid 12) := box241_gram93_run0Rows.map Grid.ofRows
private theorem box241_gram93_run0_eq : (box241_gram89_right.bind (run (encodedSigns sides) 32 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653163a5a5747154a731753165316310a18660a58195a98573a463a47394a57471549853a1539153a053a143435175316531)) = box241_gram93_run0 := by decide +kernel

private def box241_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram93_run0.bind (run (encodedSigns sides) 21 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a793))).map Grid.toRows)
private def box241_gram93_run32 : Option (Grid 12) := box241_gram93_run32Rows.map Grid.ofRows
private theorem box241_gram93_run32_eq : (box241_gram93_run0.bind (run (encodedSigns sides) 21 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a793)) = box241_gram93_run32 := by decide +kernel

private theorem box241_gram93_run : box241_gram89_right.bind (run (encodedSigns sides) 53 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653163a5a5747154a731753165316310a18660a58195a98573a463a47394a57471549853a1539153a053a143435175316531) = box241_gram93_run32 :=
  run_from_eq (encodedSigns sides) 32 21 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653163a5a5747154a731753165316310a18660a58195a98573a463a47394a57471549853a1539153a053a143435175316531 box241_gram93_run0_eq (box241_gram93_run32_eq)

def box241_gram93 : Tree 12 := .close 53 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653163a5a5747154a731753165316310a18660a58195a98573a463a47394a57471549853a1539153a053a143435175316531
private theorem box241_gram93_checked : box241_gram93.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram89_right = true :=
  Tree.checkToFrom_close_eq box241_gram93_run (by decide +kernel)

def box241_gram89 : Tree 12 := .split 5 0x5041a731403173944351 3 5 (-81975072256618) box241_gram90 box241_gram93
private theorem box241_gram89_checked : box241_gram89.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram87_right = true :=
  Tree.checkToFrom_split_eq box241_gram89_run box241_gram89_left_eq box241_gram89_right_eq box241_gram90_checked box241_gram93_checked

def box241_gram87 : Tree 12 := .split 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351 1 3 (50471746366036) box241_gram88 box241_gram89
theorem box241_gram87_checked : box241_gram87.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram67_right = true :=
  Tree.checkToFrom_split_eq box241_gram87_run box241_gram87_left_eq box241_gram87_right_eq box241_gram88_checked box241_gram89_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
