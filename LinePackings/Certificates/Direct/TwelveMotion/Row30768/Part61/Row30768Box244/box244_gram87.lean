module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box244.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box244.Bounds

/-! # Motion replay on coherence interval 244
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box244_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351))).map Grid.toRows)
private def box244_gram87_run0 : Option (Grid 12) := box244_gram87_run0Rows.map Grid.ofRows
private theorem box244_gram87_run0_eq : (box244_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351)) = box244_gram87_run0 := by decide +kernel

private theorem box244_gram87_run : box244_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351) = box244_gram87_run0 :=
  box244_gram87_run0_eq

private def box244_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram87_run0 0 0 1 3 (50626028218199) false).map Grid.toRows)
private def box244_gram87_left : Option (Grid 12) := box244_gram87_leftRows.map Grid.ofRows
private theorem box244_gram87_left_eq : splitChild? (encodedSigns sides) box244_gram87_run0 0 0 1 3 (50626028218199) false = box244_gram87_left := by decide +kernel

private def box244_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram87_run0 0 0 1 3 (50626028218199) true).map Grid.toRows)
private def box244_gram87_right : Option (Grid 12) := box244_gram87_rightRows.map Grid.ofRows
private theorem box244_gram87_right_eq : splitChild? (encodedSigns sides) box244_gram87_run0 0 0 1 3 (50626028218199) true = box244_gram87_right := by decide +kernel

private def box244_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram87_left.bind (run (encodedSigns sides) 25 0x8762873186317631317063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box244_gram88_run0 : Option (Grid 12) := box244_gram88_run0Rows.map Grid.ofRows
private theorem box244_gram88_run0_eq : (box244_gram87_left.bind (run (encodedSigns sides) 25 0x8762873186317631317063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310)) = box244_gram88_run0 := by decide +kernel

private theorem box244_gram88_run : box244_gram87_left.bind (run (encodedSigns sides) 25 0x8762873186317631317063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310) = box244_gram88_run0 :=
  box244_gram88_run0_eq

def box244_gram88 : Tree 12 := .close 25 0x8762873186317631317063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310
private theorem box244_gram88_checked : box244_gram88.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram87_left = true :=
  Tree.checkToFrom_close_eq box244_gram88_run (by decide +kernel)

private def box244_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram87_right.bind (run (encodedSigns sides) 12 0x63106081a731759073947154908380535041753140314351))).map Grid.toRows)
private def box244_gram89_run0 : Option (Grid 12) := box244_gram89_run0Rows.map Grid.ofRows
private theorem box244_gram89_run0_eq : (box244_gram87_right.bind (run (encodedSigns sides) 12 0x63106081a731759073947154908380535041753140314351)) = box244_gram89_run0 := by decide +kernel

private theorem box244_gram89_run : box244_gram87_right.bind (run (encodedSigns sides) 12 0x63106081a731759073947154908380535041753140314351) = box244_gram89_run0 :=
  box244_gram89_run0_eq

private def box244_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram89_run0 0 0 3 5 (-82002146285602) false).map Grid.toRows)
private def box244_gram89_left : Option (Grid 12) := box244_gram89_leftRows.map Grid.ofRows
private theorem box244_gram89_left_eq : splitChild? (encodedSigns sides) box244_gram89_run0 0 0 3 5 (-82002146285602) false = box244_gram89_left := by decide +kernel

private def box244_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram89_run0 0 0 3 5 (-82002146285602) true).map Grid.toRows)
private def box244_gram89_right : Option (Grid 12) := box244_gram89_rightRows.map Grid.ofRows
private theorem box244_gram89_right_eq : splitChild? (encodedSigns sides) box244_gram89_run0 0 0 3 5 (-82002146285602) true = box244_gram89_right := by decide +kernel

private def box244_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram89_left.bind (run (encodedSigns sides) 16 0x7154708263816081873175317590819573a487939083985391538053a1434351))).map Grid.toRows)
private def box244_gram90_run0 : Option (Grid 12) := box244_gram90_run0Rows.map Grid.ofRows
private theorem box244_gram90_run0_eq : (box244_gram89_left.bind (run (encodedSigns sides) 16 0x7154708263816081873175317590819573a487939083985391538053a1434351)) = box244_gram90_run0 := by decide +kernel

private theorem box244_gram90_run : box244_gram89_left.bind (run (encodedSigns sides) 16 0x7154708263816081873175317590819573a487939083985391538053a1434351) = box244_gram90_run0 :=
  box244_gram90_run0_eq

private def box244_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram90_run0 0 0 1 3 (61054681212439) false).map Grid.toRows)
private def box244_gram90_left : Option (Grid 12) := box244_gram90_leftRows.map Grid.ofRows
private theorem box244_gram90_left_eq : splitChild? (encodedSigns sides) box244_gram90_run0 0 0 1 3 (61054681212439) false = box244_gram90_left := by decide +kernel

private def box244_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram90_run0 0 0 1 3 (61054681212439) true).map Grid.toRows)
private def box244_gram90_right : Option (Grid 12) := box244_gram90_rightRows.map Grid.ofRows
private theorem box244_gram90_right_eq : splitChild? (encodedSigns sides) box244_gram90_run0 0 0 1 3 (61054681212439) true = box244_gram90_right := by decide +kernel

private def box244_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram90_left.bind (run (encodedSigns sides) 32 0xa541a531a186318663a58195a574a893a953a1538672a731873176317531653191708195a98573a463a47394a57471549153a143708263814351a731873175316431917073106310))).map Grid.toRows)
private def box244_gram91_run0 : Option (Grid 12) := box244_gram91_run0Rows.map Grid.ofRows
private theorem box244_gram91_run0_eq : (box244_gram90_left.bind (run (encodedSigns sides) 32 0xa541a531a186318663a58195a574a893a953a1538672a731873176317531653191708195a98573a463a47394a57471549153a143708263814351a731873175316431917073106310)) = box244_gram91_run0 := by decide +kernel

private def box244_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram91_run0.bind (run (encodedSigns sides) 4 0xa541a531a1863186))).map Grid.toRows)
private def box244_gram91_run32 : Option (Grid 12) := box244_gram91_run32Rows.map Grid.ofRows
private theorem box244_gram91_run32_eq : (box244_gram91_run0.bind (run (encodedSigns sides) 4 0xa541a531a1863186)) = box244_gram91_run32 := by decide +kernel

private theorem box244_gram91_run : box244_gram90_left.bind (run (encodedSigns sides) 36 0xa541a531a186318663a58195a574a893a953a1538672a731873176317531653191708195a98573a463a47394a57471549153a143708263814351a731873175316431917073106310) = box244_gram91_run32 :=
  run_from_eq (encodedSigns sides) 32 4 0xa541a531a186318663a58195a574a893a953a1538672a731873176317531653191708195a98573a463a47394a57471549153a143708263814351a731873175316431917073106310 box244_gram91_run0_eq (box244_gram91_run32_eq)

def box244_gram91 : Tree 12 := .close 36 0xa541a531a186318663a58195a574a893a953a1538672a731873176317531653191708195a98573a463a47394a57471549153a143708263814351a731873175316431917073106310
private theorem box244_gram91_checked : box244_gram91.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram90_left = true :=
  Tree.checkToFrom_close_eq box244_gram91_run (by decide +kernel)

private def box244_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram90_right.bind (run (encodedSigns sides) 32 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a64386726381a54153418731763165316431b590731076ba43a6a1868195b365b06573a463a4715491a3a14370828672a68163815041a731873176317531653164314031b5907310b3a9b0a965a843a6a1868195b06573a463a4a5747154a8939173a953a053a143708286726381b0715041a731873176317531653164314031b570731043a68195a98563a4b094a5747154917370828672a7318731763175316431819573a463a473947154908391538053a1439451435175316431503191706310))).map Grid.toRows)
private def box244_gram92_run0 : Option (Grid 12) := box244_gram92_run0Rows.map Grid.ofRows
private theorem box244_gram92_run0_eq : (box244_gram90_right.bind (run (encodedSigns sides) 32 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a64386726381a54153418731763165316431b590731076ba43a6a1868195b365b06573a463a4715491a3a14370828672a68163815041a731873176317531653164314031b5907310b3a9b0a965a843a6a1868195b06573a463a4a5747154a8939173a953a053a143708286726381b0715041a731873176317531653164314031b570731043a68195a98563a4b094a5747154917370828672a7318731763175316431819573a463a473947154908391538053a1439451435175316431503191706310)) = box244_gram92_run0 := by decide +kernel

private def box244_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram92_run0.bind (run (encodedSigns sides) 32 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a64386726381a54153418731763165316431b590731076ba43a6a1868195b365b06573a463a4715491a3a14370828672a68163815041a731873176317531653164314031b5907310b3a9b0a965a843a6a1868195b06573a463a4a5747154a8939173a953a053a143708286726381b0715041a731873176317531653164314031b570))).map Grid.toRows)
private def box244_gram92_run32 : Option (Grid 12) := box244_gram92_run32Rows.map Grid.ofRows
private theorem box244_gram92_run32_eq : (box244_gram92_run0.bind (run (encodedSigns sides) 32 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a64386726381a54153418731763165316431b590731076ba43a6a1868195b365b06573a463a4715491a3a14370828672a68163815041a731873176317531653164314031b5907310b3a9b0a965a843a6a1868195b06573a463a4a5747154a8939173a953a053a143708286726381b0715041a731873176317531653164314031b570)) = box244_gram92_run32 := by decide +kernel

private def box244_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram92_run32.bind (run (encodedSigns sides) 32 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a64386726381a54153418731763165316431b590731076ba43a6a1868195b365b06573a463a4715491a3a14370828672a68163815041a73187317631753165316431))).map Grid.toRows)
private def box244_gram92_run64 : Option (Grid 12) := box244_gram92_run64Rows.map Grid.ofRows
private theorem box244_gram92_run64_eq : (box244_gram92_run32.bind (run (encodedSigns sides) 32 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a64386726381a54153418731763165316431b590731076ba43a6a1868195b365b06573a463a4715491a3a14370828672a68163815041a73187317631753165316431)) = box244_gram92_run64 := by decide +kernel

private def box244_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram92_run64.bind (run (encodedSigns sides) 15 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a643))).map Grid.toRows)
private def box244_gram92_run96 : Option (Grid 12) := box244_gram92_run96Rows.map Grid.ofRows
private theorem box244_gram92_run96_eq : (box244_gram92_run64.bind (run (encodedSigns sides) 15 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a643)) = box244_gram92_run96 := by decide +kernel

private theorem box244_gram92_run : box244_gram90_right.bind (run (encodedSigns sides) 111 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a64386726381a54153418731763165316431b590731076ba43a6a1868195b365b06573a463a4715491a3a14370828672a68163815041a731873176317531653164314031b5907310b3a9b0a965a843a6a1868195b06573a463a4a5747154a8939173a953a053a143708286726381b0715041a731873176317531653164314031b570731043a68195a98563a4b094a5747154917370828672a7318731763175316431819573a463a473947154908391538053a1439451435175316431503191706310) = box244_gram92_run96 :=
  run_from_eq (encodedSigns sides) 32 79 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a64386726381a54153418731763165316431b590731076ba43a6a1868195b365b06573a463a4715491a3a14370828672a68163815041a731873176317531653164314031b5907310b3a9b0a965a843a6a1868195b06573a463a4a5747154a8939173a953a053a143708286726381b0715041a731873176317531653164314031b570731043a68195a98563a4b094a5747154917370828672a7318731763175316431819573a463a473947154908391538053a1439451435175316431503191706310 box244_gram92_run0_eq (run_from_eq (encodedSigns sides) 32 47 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a64386726381a54153418731763165316431b590731076ba43a6a1868195b365b06573a463a4715491a3a14370828672a68163815041a731873176317531653164314031b5907310b3a9b0a965a843a6a1868195b06573a463a4a5747154a8939173a953a053a143708286726381b0715041a731873176317531653164314031b570 box244_gram92_run32_eq (run_from_eq (encodedSigns sides) 32 15 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a64386726381a54153418731763165316431b590731076ba43a6a1868195b365b06573a463a4715491a3a14370828672a68163815041a73187317631753165316431 box244_gram92_run64_eq (box244_gram92_run96_eq)))

def box244_gram92 : Tree 12 := .close 111 0x43b6b4a64386b3a5a6856385846563a4a564b4a3a8936583a9539853a64386726381a54153418731763165316431b590731076ba43a6a1868195b365b06573a463a4715491a3a14370828672a68163815041a731873176317531653164314031b5907310b3a9b0a965a843a6a1868195b06573a463a4a5747154a8939173a953a053a143708286726381b0715041a731873176317531653164314031b570731043a68195a98563a4b094a5747154917370828672a7318731763175316431819573a463a473947154908391538053a1439451435175316431503191706310
private theorem box244_gram92_checked : box244_gram92.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram90_right = true :=
  Tree.checkToFrom_close_eq box244_gram92_run (by decide +kernel)

def box244_gram90 : Tree 12 := .split 16 0x7154708263816081873175317590819573a487939083985391538053a1434351 1 3 (61054681212439) box244_gram91 box244_gram92
private theorem box244_gram90_checked : box244_gram90.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram89_left = true :=
  Tree.checkToFrom_split_eq box244_gram90_run box244_gram90_left_eq box244_gram90_right_eq box244_gram91_checked box244_gram92_checked

private def box244_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram89_right.bind (run (encodedSigns sides) 32 0xa685a574a893a793a9539753867287a175a173a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731763175316531759063a5a9857394a57471549083805394515041a7317531653140317590a186819573a463a4739471549083a8539853a1539153805343517531))).map Grid.toRows)
private def box244_gram93_run0 : Option (Grid 12) := box244_gram93_run0Rows.map Grid.ofRows
private theorem box244_gram93_run0_eq : (box244_gram89_right.bind (run (encodedSigns sides) 32 0xa685a574a893a793a9539753867287a175a173a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731763175316531759063a5a9857394a57471549083805394515041a7317531653140317590a186819573a463a4739471549083a8539853a1539153805343517531)) = box244_gram93_run0 := by decide +kernel

private def box244_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram93_run0.bind (run (encodedSigns sides) 26 0xa685a574a893a793a9539753867287a175a173a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731))).map Grid.toRows)
private def box244_gram93_run32 : Option (Grid 12) := box244_gram93_run32Rows.map Grid.ofRows
private theorem box244_gram93_run32_eq : (box244_gram93_run0.bind (run (encodedSigns sides) 26 0xa685a574a893a793a9539753867287a175a173a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731)) = box244_gram93_run32 := by decide +kernel

private theorem box244_gram93_run : box244_gram89_right.bind (run (encodedSigns sides) 58 0xa685a574a893a793a9539753867287a175a173a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731763175316531759063a5a9857394a57471549083805394515041a7317531653140317590a186819573a463a4739471549083a8539853a1539153805343517531) = box244_gram93_run32 :=
  run_from_eq (encodedSigns sides) 32 26 0xa685a574a893a793a9539753867287a175a173a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731763175316531759063a5a9857394a57471549083805394515041a7317531653140317590a186819573a463a4739471549083a8539853a1539153805343517531 box244_gram93_run0_eq (box244_gram93_run32_eq)

def box244_gram93 : Tree 12 := .close 58 0xa685a574a893a793a9539753867287a175a173a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731763175316531759063a5a9857394a57471549083805394515041a7317531653140317590a186819573a463a4739471549083a8539853a1539153805343517531
private theorem box244_gram93_checked : box244_gram93.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram89_right = true :=
  Tree.checkToFrom_close_eq box244_gram93_run (by decide +kernel)

def box244_gram89 : Tree 12 := .split 12 0x63106081a731759073947154908380535041753140314351 3 5 (-82002146285602) box244_gram90 box244_gram93
private theorem box244_gram89_checked : box244_gram89.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram87_right = true :=
  Tree.checkToFrom_split_eq box244_gram89_run box244_gram89_left_eq box244_gram89_right_eq box244_gram90_checked box244_gram93_checked

def box244_gram87 : Tree 12 := .split 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351 1 3 (50626028218199) box244_gram88 box244_gram89
theorem box244_gram87_checked : box244_gram87.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram67_right = true :=
  Tree.checkToFrom_split_eq box244_gram87_run box244_gram87_left_eq box244_gram87_right_eq box244_gram88_checked box244_gram89_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
