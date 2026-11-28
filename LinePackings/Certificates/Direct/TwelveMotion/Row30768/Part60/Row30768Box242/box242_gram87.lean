module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box242.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box242.Bounds

/-! # Motion replay on coherence interval 242
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box242_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351))).map Grid.toRows)
private def box242_gram87_run0 : Option (Grid 12) := box242_gram87_run0Rows.map Grid.ofRows
private theorem box242_gram87_run0_eq : (box242_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351)) = box242_gram87_run0 := by decide +kernel

private theorem box242_gram87_run : box242_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351) = box242_gram87_run0 :=
  box242_gram87_run0_eq

private def box242_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram87_run0 0 0 1 3 (50523174091685) false).map Grid.toRows)
private def box242_gram87_left : Option (Grid 12) := box242_gram87_leftRows.map Grid.ofRows
private theorem box242_gram87_left_eq : splitChild? (encodedSigns sides) box242_gram87_run0 0 0 1 3 (50523174091685) false = box242_gram87_left := by decide +kernel

private def box242_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram87_run0 0 0 1 3 (50523174091685) true).map Grid.toRows)
private def box242_gram87_right : Option (Grid 12) := box242_gram87_rightRows.map Grid.ofRows
private theorem box242_gram87_right_eq : splitChild? (encodedSigns sides) box242_gram87_run0 0 0 1 3 (50523174091685) true = box242_gram87_right := by decide +kernel

private def box242_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram87_left.bind (run (encodedSigns sides) 26 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box242_gram88_run0 : Option (Grid 12) := box242_gram88_run0Rows.map Grid.ofRows
private theorem box242_gram88_run0_eq : (box242_gram87_left.bind (run (encodedSigns sides) 26 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310)) = box242_gram88_run0 := by decide +kernel

private theorem box242_gram88_run : box242_gram87_left.bind (run (encodedSigns sides) 26 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310) = box242_gram88_run0 :=
  box242_gram88_run0_eq

def box242_gram88 : Tree 12 := .close 26 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310
private theorem box242_gram88_checked : box242_gram88.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram87_left = true :=
  Tree.checkToFrom_close_eq box242_gram88_run (by decide +kernel)

private def box242_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram87_right.bind (run (encodedSigns sides) 7 0xa731a9507394a053504140314351))).map Grid.toRows)
private def box242_gram89_run0 : Option (Grid 12) := box242_gram89_run0Rows.map Grid.ofRows
private theorem box242_gram89_run0_eq : (box242_gram87_right.bind (run (encodedSigns sides) 7 0xa731a9507394a053504140314351)) = box242_gram89_run0 := by decide +kernel

private theorem box242_gram89_run : box242_gram87_right.bind (run (encodedSigns sides) 7 0xa731a9507394a053504140314351) = box242_gram89_run0 :=
  box242_gram89_run0_eq

private def box242_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram89_run0 0 0 3 5 (-81984110551640) false).map Grid.toRows)
private def box242_gram89_left : Option (Grid 12) := box242_gram89_leftRows.map Grid.ofRows
private theorem box242_gram89_left_eq : splitChild? (encodedSigns sides) box242_gram89_run0 0 0 3 5 (-81984110551640) false = box242_gram89_left := by decide +kernel

private def box242_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram89_run0 0 0 3 5 (-81984110551640) true).map Grid.toRows)
private def box242_gram89_right : Option (Grid 12) := box242_gram89_rightRows.map Grid.ofRows
private theorem box242_gram89_right_eq : splitChild? (encodedSigns sides) box242_gram89_run0 0 0 3 5 (-81984110551640) true = box242_gram89_right := by decide +kernel

private def box242_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram89_left.bind (run (encodedSigns sides) 32 0x8793a15370826381608187318195a5747154a7319170a186819573947082945187317531917071547082873175317590819573a4a8939083a9539853a15391538053a1434351))).map Grid.toRows)
private def box242_gram90_run0 : Option (Grid 12) := box242_gram90_run0Rows.map Grid.ofRows
private theorem box242_gram90_run0_eq : (box242_gram89_left.bind (run (encodedSigns sides) 32 0x8793a15370826381608187318195a5747154a7319170a186819573947082945187317531917071547082873175317590819573a4a8939083a9539853a15391538053a1434351)) = box242_gram90_run0 := by decide +kernel

private def box242_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram90_run0.bind (run (encodedSigns sides) 3 0x8793a1537082))).map Grid.toRows)
private def box242_gram90_run32 : Option (Grid 12) := box242_gram90_run32Rows.map Grid.ofRows
private theorem box242_gram90_run32_eq : (box242_gram90_run0.bind (run (encodedSigns sides) 3 0x8793a1537082)) = box242_gram90_run32 := by decide +kernel

private theorem box242_gram90_run : box242_gram89_left.bind (run (encodedSigns sides) 35 0x8793a15370826381608187318195a5747154a7319170a186819573947082945187317531917071547082873175317590819573a4a8939083a9539853a15391538053a1434351) = box242_gram90_run32 :=
  run_from_eq (encodedSigns sides) 32 3 0x8793a15370826381608187318195a5747154a7319170a186819573947082945187317531917071547082873175317590819573a4a8939083a9539853a15391538053a1434351 box242_gram90_run0_eq (box242_gram90_run32_eq)

private def box242_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram90_run32 0 0 1 3 (60967500171371) false).map Grid.toRows)
private def box242_gram90_left : Option (Grid 12) := box242_gram90_leftRows.map Grid.ofRows
private theorem box242_gram90_left_eq : splitChild? (encodedSigns sides) box242_gram90_run32 0 0 1 3 (60967500171371) false = box242_gram90_left := by decide +kernel

private def box242_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram90_run32 0 0 1 3 (60967500171371) true).map Grid.toRows)
private def box242_gram90_right : Option (Grid 12) := box242_gram90_rightRows.map Grid.ofRows
private theorem box242_gram90_right_eq : splitChild? (encodedSigns sides) box242_gram90_run32 0 0 1 3 (60967500171371) true = box242_gram90_right := by decide +kernel

private def box242_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram90_left.bind (run (encodedSigns sides) 32 0x653165a85386318686a563a58195a574a8936583a95386726381a731873176317531653175909170a186819573a463a47394a5747154908391538053a14370828672638143515041a731873176317531643180314031917073106310))).map Grid.toRows)
private def box242_gram91_run0 : Option (Grid 12) := box242_gram91_run0Rows.map Grid.ofRows
private theorem box242_gram91_run0_eq : (box242_gram90_left.bind (run (encodedSigns sides) 32 0x653165a85386318686a563a58195a574a8936583a95386726381a731873176317531653175909170a186819573a463a47394a5747154908391538053a14370828672638143515041a731873176317531643180314031917073106310)) = box242_gram91_run0 := by decide +kernel

private def box242_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram91_run0.bind (run (encodedSigns sides) 14 0x653165a85386318686a563a58195a574a8936583a95386726381a731))).map Grid.toRows)
private def box242_gram91_run32 : Option (Grid 12) := box242_gram91_run32Rows.map Grid.ofRows
private theorem box242_gram91_run32_eq : (box242_gram91_run0.bind (run (encodedSigns sides) 14 0x653165a85386318686a563a58195a574a8936583a95386726381a731)) = box242_gram91_run32 := by decide +kernel

private theorem box242_gram91_run : box242_gram90_left.bind (run (encodedSigns sides) 46 0x653165a85386318686a563a58195a574a8936583a95386726381a731873176317531653175909170a186819573a463a47394a5747154908391538053a14370828672638143515041a731873176317531643180314031917073106310) = box242_gram91_run32 :=
  run_from_eq (encodedSigns sides) 32 14 0x653165a85386318686a563a58195a574a8936583a95386726381a731873176317531653175909170a186819573a463a47394a5747154908391538053a14370828672638143515041a731873176317531643180314031917073106310 box242_gram91_run0_eq (box242_gram91_run32_eq)

def box242_gram91 : Tree 12 := .close 46 0x653165a85386318686a563a58195a574a8936583a95386726381a731873176317531653175909170a186819573a463a47394a5747154908391538053a14370828672638143515041a731873176317531643180314031917073106310
private theorem box242_gram91_checked : box242_gram91.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram90_left = true :=
  Tree.checkToFrom_close_eq box242_gram91_run (by decide +kernel)

private def box242_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram90_right.bind (run (encodedSigns sides) 32 0x96b4b4a3968398539453867287b1b3816381b871b8616451534187317631653176ba65a8b1a8b8a643a6b1868195b86573a463a491a3b893a1438672a68163816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574715491a3b893a893a953a053a1437082867263815041a7318731763175316531643160314031b5707310b3a965a843a6a1868195a98563a4b094a5747154a8939173a953708286729451a73187317631753164314031819573a463a47394a57491538053a1434351a731643150316310))).map Grid.toRows)
private def box242_gram92_run0 : Option (Grid 12) := box242_gram92_run0Rows.map Grid.ofRows
private theorem box242_gram92_run0_eq : (box242_gram90_right.bind (run (encodedSigns sides) 32 0x96b4b4a3968398539453867287b1b3816381b871b8616451534187317631653176ba65a8b1a8b8a643a6b1868195b86573a463a491a3b893a1438672a68163816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574715491a3b893a893a953a053a1437082867263815041a7318731763175316531643160314031b5707310b3a965a843a6a1868195a98563a4b094a5747154a8939173a953708286729451a73187317631753164314031819573a463a47394a57491538053a1434351a731643150316310)) = box242_gram92_run0 := by decide +kernel

private def box242_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram92_run0.bind (run (encodedSigns sides) 32 0x96b4b4a3968398539453867287b1b3816381b871b8616451534187317631653176ba65a8b1a8b8a643a6b1868195b86573a463a491a3b893a1438672a68163816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574715491a3b893a893a953a053a1437082867263815041a7318731763175316531643160314031b5707310b3a965a843a6))).map Grid.toRows)
private def box242_gram92_run32 : Option (Grid 12) := box242_gram92_run32Rows.map Grid.ofRows
private theorem box242_gram92_run32_eq : (box242_gram92_run0.bind (run (encodedSigns sides) 32 0x96b4b4a3968398539453867287b1b3816381b871b8616451534187317631653176ba65a8b1a8b8a643a6b1868195b86573a463a491a3b893a1438672a68163816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574715491a3b893a893a953a053a1437082867263815041a7318731763175316531643160314031b5707310b3a965a843a6)) = box242_gram92_run32 := by decide +kernel

private def box242_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram92_run32.bind (run (encodedSigns sides) 32 0x96b4b4a3968398539453867287b1b3816381b871b8616451534187317631653176ba65a8b1a8b8a643a6b1868195b86573a463a491a3b893a1438672a68163816451873176316531b5907310b8a9b3a9b0a965a8))).map Grid.toRows)
private def box242_gram92_run64 : Option (Grid 12) := box242_gram92_run64Rows.map Grid.ofRows
private theorem box242_gram92_run64_eq : (box242_gram92_run32.bind (run (encodedSigns sides) 32 0x96b4b4a3968398539453867287b1b3816381b871b8616451534187317631653176ba65a8b1a8b8a643a6b1868195b86573a463a491a3b893a1438672a68163816451873176316531b5907310b8a9b3a9b0a965a8)) = box242_gram92_run64 := by decide +kernel

private def box242_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram92_run64.bind (run (encodedSigns sides) 10 0x96b4b4a3968398539453867287b1b3816381b871))).map Grid.toRows)
private def box242_gram92_run96 : Option (Grid 12) := box242_gram92_run96Rows.map Grid.ofRows
private theorem box242_gram92_run96_eq : (box242_gram92_run64.bind (run (encodedSigns sides) 10 0x96b4b4a3968398539453867287b1b3816381b871)) = box242_gram92_run96 := by decide +kernel

private theorem box242_gram92_run : box242_gram90_right.bind (run (encodedSigns sides) 106 0x96b4b4a3968398539453867287b1b3816381b871b8616451534187317631653176ba65a8b1a8b8a643a6b1868195b86573a463a491a3b893a1438672a68163816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574715491a3b893a893a953a053a1437082867263815041a7318731763175316531643160314031b5707310b3a965a843a6a1868195a98563a4b094a5747154a8939173a953708286729451a73187317631753164314031819573a463a47394a57491538053a1434351a731643150316310) = box242_gram92_run96 :=
  run_from_eq (encodedSigns sides) 32 74 0x96b4b4a3968398539453867287b1b3816381b871b8616451534187317631653176ba65a8b1a8b8a643a6b1868195b86573a463a491a3b893a1438672a68163816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574715491a3b893a893a953a053a1437082867263815041a7318731763175316531643160314031b5707310b3a965a843a6a1868195a98563a4b094a5747154a8939173a953708286729451a73187317631753164314031819573a463a47394a57491538053a1434351a731643150316310 box242_gram92_run0_eq (run_from_eq (encodedSigns sides) 32 42 0x96b4b4a3968398539453867287b1b3816381b871b8616451534187317631653176ba65a8b1a8b8a643a6b1868195b86573a463a491a3b893a1438672a68163816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574715491a3b893a893a953a053a1437082867263815041a7318731763175316531643160314031b5707310b3a965a843a6 box242_gram92_run32_eq (run_from_eq (encodedSigns sides) 32 10 0x96b4b4a3968398539453867287b1b3816381b871b8616451534187317631653176ba65a8b1a8b8a643a6b1868195b86573a463a491a3b893a1438672a68163816451873176316531b5907310b8a9b3a9b0a965a8 box242_gram92_run64_eq (box242_gram92_run96_eq)))

def box242_gram92 : Tree 12 := .close 106 0x96b4b4a3968398539453867287b1b3816381b871b8616451534187317631653176ba65a8b1a8b8a643a6b1868195b86573a463a491a3b893a1438672a68163816451873176316531b5907310b8a9b3a9b0a965a843a6a1868195b365b06573a463a4a574715491a3b893a893a953a053a1437082867263815041a7318731763175316531643160314031b5707310b3a965a843a6a1868195a98563a4b094a5747154a8939173a953708286729451a73187317631753164314031819573a463a47394a57491538053a1434351a731643150316310
private theorem box242_gram92_checked : box242_gram92.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram90_right = true :=
  Tree.checkToFrom_close_eq box242_gram92_run (by decide +kernel)

def box242_gram90 : Tree 12 := .split 35 0x8793a15370826381608187318195a5747154a7319170a186819573947082945187317531917071547082873175317590819573a4a8939083a9539853a15391538053a1434351 1 3 (60967500171371) box242_gram91 box242_gram92
private theorem box242_gram90_checked : box242_gram90.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram89_left = true :=
  Tree.checkToFrom_split_eq box242_gram90_run box242_gram90_left_eq box242_gram90_right_eq box242_gram91_checked box242_gram92_checked

private def box242_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram89_right.bind (run (encodedSigns sides) 32 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953a153867276317531653163a5a5747154a73187317531653175906310a18660a5819573a463a47394a57471549083a853a1539153a0538053a143435175316531))).map Grid.toRows)
private def box242_gram93_run0 : Option (Grid 12) := box242_gram93_run0Rows.map Grid.ofRows
private theorem box242_gram93_run0_eq : (box242_gram89_right.bind (run (encodedSigns sides) 32 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953a153867276317531653163a5a5747154a73187317531653175906310a18660a5819573a463a47394a57471549083a853a1539153a0538053a143435175316531)) = box242_gram93_run0 := by decide +kernel

private def box242_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram93_run0.bind (run (encodedSigns sides) 23 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953))).map Grid.toRows)
private def box242_gram93_run32 : Option (Grid 12) := box242_gram93_run32Rows.map Grid.ofRows
private theorem box242_gram93_run32_eq : (box242_gram93_run0.bind (run (encodedSigns sides) 23 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953)) = box242_gram93_run32 := by decide +kernel

private theorem box242_gram93_run : box242_gram89_right.bind (run (encodedSigns sides) 55 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953a153867276317531653163a5a5747154a73187317531653175906310a18660a5819573a463a47394a57471549083a853a1539153a0538053a143435175316531) = box242_gram93_run32 :=
  run_from_eq (encodedSigns sides) 32 23 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953a153867276317531653163a5a5747154a73187317531653175906310a18660a5819573a463a47394a57471549083a853a1539153a0538053a143435175316531 box242_gram93_run0_eq (box242_gram93_run32_eq)

def box242_gram93 : Tree 12 := .close 55 0xa865a5646583867287a186a1a681638164517631653165a8a18686a563a58195a574715491a3a893a7938793a953a153867276317531653163a5a5747154a73187317531653175906310a18660a5819573a463a47394a57471549083a853a1539153a0538053a143435175316531
private theorem box242_gram93_checked : box242_gram93.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram89_right = true :=
  Tree.checkToFrom_close_eq box242_gram93_run (by decide +kernel)

def box242_gram89 : Tree 12 := .split 7 0xa731a9507394a053504140314351 3 5 (-81984110551640) box242_gram90 box242_gram93
private theorem box242_gram89_checked : box242_gram89.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram87_right = true :=
  Tree.checkToFrom_split_eq box242_gram89_run box242_gram89_left_eq box242_gram89_right_eq box242_gram90_checked box242_gram93_checked

def box242_gram87 : Tree 12 := .split 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351 1 3 (50523174091685) box242_gram88 box242_gram89
theorem box242_gram87_checked : box242_gram87.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram67_right = true :=
  Tree.checkToFrom_split_eq box242_gram87_run box242_gram87_left_eq box242_gram87_right_eq box242_gram88_checked box242_gram89_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
