module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box245.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box245.Bounds

/-! # Motion replay on coherence interval 245
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box245_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351))).map Grid.toRows)
private def box245_gram87_run0 : Option (Grid 12) := box245_gram87_run0Rows.map Grid.ofRows
private theorem box245_gram87_run0_eq : (box245_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351)) = box245_gram87_run0 := by decide +kernel

private theorem box245_gram87_run : box245_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351) = box245_gram87_run0 :=
  box245_gram87_run0_eq

private def box245_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram87_run0 0 0 1 3 (50677454599690) false).map Grid.toRows)
private def box245_gram87_left : Option (Grid 12) := box245_gram87_leftRows.map Grid.ofRows
private theorem box245_gram87_left_eq : splitChild? (encodedSigns sides) box245_gram87_run0 0 0 1 3 (50677454599690) false = box245_gram87_left := by decide +kernel

private def box245_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram87_run0 0 0 1 3 (50677454599690) true).map Grid.toRows)
private def box245_gram87_right : Option (Grid 12) := box245_gram87_rightRows.map Grid.ofRows
private theorem box245_gram87_right_eq : splitChild? (encodedSigns sides) box245_gram87_run0 0 0 1 3 (50677454599690) true = box245_gram87_right := by decide +kernel

private def box245_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram87_left.bind (run (encodedSigns sides) 25 0x8762873186317631317063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box245_gram88_run0 : Option (Grid 12) := box245_gram88_run0Rows.map Grid.ofRows
private theorem box245_gram88_run0_eq : (box245_gram87_left.bind (run (encodedSigns sides) 25 0x8762873186317631317063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310)) = box245_gram88_run0 := by decide +kernel

private theorem box245_gram88_run : box245_gram87_left.bind (run (encodedSigns sides) 25 0x8762873186317631317063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310) = box245_gram88_run0 :=
  box245_gram88_run0_eq

def box245_gram88 : Tree 12 := .close 25 0x8762873186317631317063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310
private theorem box245_gram88_checked : box245_gram88.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram87_left = true :=
  Tree.checkToFrom_close_eq box245_gram88_run (by decide +kernel)

private def box245_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram87_right.bind (run (encodedSigns sides) 7 0x5041a73140316310739460814351))).map Grid.toRows)
private def box245_gram89_run0 : Option (Grid 12) := box245_gram89_run0Rows.map Grid.ofRows
private theorem box245_gram89_run0_eq : (box245_gram87_right.bind (run (encodedSigns sides) 7 0x5041a73140316310739460814351)) = box245_gram89_run0 := by decide +kernel

private theorem box245_gram89_run : box245_gram87_right.bind (run (encodedSigns sides) 7 0x5041a73140316310739460814351) = box245_gram89_run0 :=
  box245_gram89_run0_eq

private def box245_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram89_run0 0 0 3 5 (-82011143701625) false).map Grid.toRows)
private def box245_gram89_left : Option (Grid 12) := box245_gram89_leftRows.map Grid.ofRows
private theorem box245_gram89_left_eq : splitChild? (encodedSigns sides) box245_gram89_run0 0 0 3 5 (-82011143701625) false = box245_gram89_left := by decide +kernel

private def box245_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram89_run0 0 0 3 5 (-82011143701625) true).map Grid.toRows)
private def box245_gram89_right : Option (Grid 12) := box245_gram89_rightRows.map Grid.ofRows
private theorem box245_gram89_right_eq : splitChild? (encodedSigns sides) box245_gram89_run0 0 0 3 5 (-82011143701625) true = box245_gram89_right := by decide +kernel

private def box245_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram89_left.bind (run (encodedSigns sides) 22 0xa18681957394715491707082638160819451873175318195759087939083a8539853a15391538053a1434351))).map Grid.toRows)
private def box245_gram90_run0 : Option (Grid 12) := box245_gram90_run0Rows.map Grid.ofRows
private theorem box245_gram90_run0_eq : (box245_gram89_left.bind (run (encodedSigns sides) 22 0xa18681957394715491707082638160819451873175318195759087939083a8539853a15391538053a1434351)) = box245_gram90_run0 := by decide +kernel

private theorem box245_gram90_run : box245_gram89_left.bind (run (encodedSigns sides) 22 0xa18681957394715491707082638160819451873175318195759087939083a8539853a15391538053a1434351) = box245_gram90_run0 :=
  box245_gram90_run0_eq

private def box245_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram90_run0 0 0 1 3 (61098265284432) false).map Grid.toRows)
private def box245_gram90_left : Option (Grid 12) := box245_gram90_leftRows.map Grid.ofRows
private theorem box245_gram90_left_eq : splitChild? (encodedSigns sides) box245_gram90_run0 0 0 1 3 (61098265284432) false = box245_gram90_left := by decide +kernel

private def box245_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram90_run0 0 0 1 3 (61098265284432) true).map Grid.toRows)
private def box245_gram90_right : Option (Grid 12) := box245_gram90_rightRows.map Grid.ofRows
private theorem box245_gram90_right_eq : splitChild? (encodedSigns sides) box245_gram90_run0 0 0 1 3 (61098265284432) true = box245_gram90_right := by decide +kernel

private def box245_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram90_left.bind (run (encodedSigns sides) 32 0xa541a531a186318663a58195a574a893a953a1538672a731873176317531653191708195a98573a463a47394a57471549153a143708263814351a73187317531643173106310))).map Grid.toRows)
private def box245_gram91_run0 : Option (Grid 12) := box245_gram91_run0Rows.map Grid.ofRows
private theorem box245_gram91_run0_eq : (box245_gram90_left.bind (run (encodedSigns sides) 32 0xa541a531a186318663a58195a574a893a953a1538672a731873176317531653191708195a98573a463a47394a57471549153a143708263814351a73187317531643173106310)) = box245_gram91_run0 := by decide +kernel

private def box245_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram91_run0.bind (run (encodedSigns sides) 3 0xa541a531a186))).map Grid.toRows)
private def box245_gram91_run32 : Option (Grid 12) := box245_gram91_run32Rows.map Grid.ofRows
private theorem box245_gram91_run32_eq : (box245_gram91_run0.bind (run (encodedSigns sides) 3 0xa541a531a186)) = box245_gram91_run32 := by decide +kernel

private theorem box245_gram91_run : box245_gram90_left.bind (run (encodedSigns sides) 35 0xa541a531a186318663a58195a574a893a953a1538672a731873176317531653191708195a98573a463a47394a57471549153a143708263814351a73187317531643173106310) = box245_gram91_run32 :=
  run_from_eq (encodedSigns sides) 32 3 0xa541a531a186318663a58195a574a893a953a1538672a731873176317531653191708195a98573a463a47394a57471549153a143708263814351a73187317531643173106310 box245_gram91_run0_eq (box245_gram91_run32_eq)

def box245_gram91 : Tree 12 := .close 35 0xa541a531a186318663a58195a574a893a953a1538672a731873176317531653191708195a98573a463a47394a57471549153a143708263814351a73187317531643173106310
private theorem box245_gram91_checked : box245_gram91.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram90_left = true :=
  Tree.checkToFrom_close_eq box245_gram91_run (by decide +kernel)

private def box245_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram90_right.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a643867263815341873176316431731043a6819573a463a4a57471549173708286726381a731873176317531643143a6a18673a463a486726381873176316431731043a68195a98563a471549173708286728731763175316431819573a463a47394715491538053a14343517531643150316310))).map Grid.toRows)
private def box245_gram92_run0 : Option (Grid 12) := box245_gram92_run0Rows.map Grid.ofRows
private theorem box245_gram92_run0_eq : (box245_gram90_right.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a643867263815341873176316431731043a6819573a463a4a57471549173708286726381a731873176317531643143a6a18673a463a486726381873176316431731043a68195a98563a471549173708286728731763175316431819573a463a47394715491538053a14343517531643150316310)) = box245_gram92_run0 := by decide +kernel

private def box245_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram92_run0.bind (run (encodedSigns sides) 30 0xa9b69683a9539853a643867263815341873176316431731043a6819573a463a4a57471549173708286726381a731873176317531643143a6a18673a4))).map Grid.toRows)
private def box245_gram92_run32 : Option (Grid 12) := box245_gram92_run32Rows.map Grid.ofRows
private theorem box245_gram92_run32_eq : (box245_gram92_run0.bind (run (encodedSigns sides) 30 0xa9b69683a9539853a643867263815341873176316431731043a6819573a463a4a57471549173708286726381a731873176317531643143a6a18673a4)) = box245_gram92_run32 := by decide +kernel

private theorem box245_gram92_run : box245_gram90_right.bind (run (encodedSigns sides) 62 0xa9b69683a9539853a643867263815341873176316431731043a6819573a463a4a57471549173708286726381a731873176317531643143a6a18673a463a486726381873176316431731043a68195a98563a471549173708286728731763175316431819573a463a47394715491538053a14343517531643150316310) = box245_gram92_run32 :=
  run_from_eq (encodedSigns sides) 32 30 0xa9b69683a9539853a643867263815341873176316431731043a6819573a463a4a57471549173708286726381a731873176317531643143a6a18673a463a486726381873176316431731043a68195a98563a471549173708286728731763175316431819573a463a47394715491538053a14343517531643150316310 box245_gram92_run0_eq (box245_gram92_run32_eq)

def box245_gram92 : Tree 12 := .close 62 0xa9b69683a9539853a643867263815341873176316431731043a6819573a463a4a57471549173708286726381a731873176317531643143a6a18673a463a486726381873176316431731043a68195a98563a471549173708286728731763175316431819573a463a47394715491538053a14343517531643150316310
private theorem box245_gram92_checked : box245_gram92.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram90_right = true :=
  Tree.checkToFrom_close_eq box245_gram92_run (by decide +kernel)

def box245_gram90 : Tree 12 := .split 22 0xa18681957394715491707082638160819451873175318195759087939083a8539853a15391538053a1434351 1 3 (61098265284432) box245_gram91 box245_gram92
private theorem box245_gram90_checked : box245_gram90.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram89_left = true :=
  Tree.checkToFrom_split_eq box245_gram90_run box245_gram90_left_eq box245_gram90_right_eq box245_gram91_checked box245_gram92_checked

private def box245_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram89_right.bind (run (encodedSigns sides) 32 0x318686a563a5819563859185a57491a3a893a7938163a9539753a153867287a175a173a1638176316531a18663a581957394a574715491a3a893a7938793a953a15386728731763175316531759063a5a57471549083805394515041a7317531653140317590a1868195a98573a463a4739471549083a8539853a1539153805343517531))).map Grid.toRows)
private def box245_gram93_run0 : Option (Grid 12) := box245_gram93_run0Rows.map Grid.ofRows
private theorem box245_gram93_run0_eq : (box245_gram89_right.bind (run (encodedSigns sides) 32 0x318686a563a5819563859185a57491a3a893a7938163a9539753a153867287a175a173a1638176316531a18663a581957394a574715491a3a893a7938793a953a15386728731763175316531759063a5a57471549083805394515041a7317531653140317590a1868195a98573a463a4739471549083a8539853a1539153805343517531)) = box245_gram93_run0 := by decide +kernel

private def box245_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram93_run0.bind (run (encodedSigns sides) 32 0x318686a563a5819563859185a57491a3a893a7938163a9539753a153867287a175a173a1638176316531a18663a581957394a574715491a3a893a7938793a953a1538672))).map Grid.toRows)
private def box245_gram93_run32 : Option (Grid 12) := box245_gram93_run32Rows.map Grid.ofRows
private theorem box245_gram93_run32_eq : (box245_gram93_run0.bind (run (encodedSigns sides) 32 0x318686a563a5819563859185a57491a3a893a7938163a9539753a153867287a175a173a1638176316531a18663a581957394a574715491a3a893a7938793a953a1538672)) = box245_gram93_run32 := by decide +kernel

private def box245_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram93_run32.bind (run (encodedSigns sides) 2 0x318686a5))).map Grid.toRows)
private def box245_gram93_run64 : Option (Grid 12) := box245_gram93_run64Rows.map Grid.ofRows
private theorem box245_gram93_run64_eq : (box245_gram93_run32.bind (run (encodedSigns sides) 2 0x318686a5)) = box245_gram93_run64 := by decide +kernel

private theorem box245_gram93_run : box245_gram89_right.bind (run (encodedSigns sides) 66 0x318686a563a5819563859185a57491a3a893a7938163a9539753a153867287a175a173a1638176316531a18663a581957394a574715491a3a893a7938793a953a15386728731763175316531759063a5a57471549083805394515041a7317531653140317590a1868195a98573a463a4739471549083a8539853a1539153805343517531) = box245_gram93_run64 :=
  run_from_eq (encodedSigns sides) 32 34 0x318686a563a5819563859185a57491a3a893a7938163a9539753a153867287a175a173a1638176316531a18663a581957394a574715491a3a893a7938793a953a15386728731763175316531759063a5a57471549083805394515041a7317531653140317590a1868195a98573a463a4739471549083a8539853a1539153805343517531 box245_gram93_run0_eq (run_from_eq (encodedSigns sides) 32 2 0x318686a563a5819563859185a57491a3a893a7938163a9539753a153867287a175a173a1638176316531a18663a581957394a574715491a3a893a7938793a953a1538672 box245_gram93_run32_eq (box245_gram93_run64_eq))

def box245_gram93 : Tree 12 := .close 66 0x318686a563a5819563859185a57491a3a893a7938163a9539753a153867287a175a173a1638176316531a18663a581957394a574715491a3a893a7938793a953a15386728731763175316531759063a5a57471549083805394515041a7317531653140317590a1868195a98573a463a4739471549083a8539853a1539153805343517531
private theorem box245_gram93_checked : box245_gram93.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram89_right = true :=
  Tree.checkToFrom_close_eq box245_gram93_run (by decide +kernel)

def box245_gram89 : Tree 12 := .split 7 0x5041a73140316310739460814351 3 5 (-82011143701625) box245_gram90 box245_gram93
private theorem box245_gram89_checked : box245_gram89.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram87_right = true :=
  Tree.checkToFrom_split_eq box245_gram89_run box245_gram89_left_eq box245_gram89_right_eq box245_gram90_checked box245_gram93_checked

def box245_gram87 : Tree 12 := .split 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351 1 3 (50677454599690) box245_gram88 box245_gram89
theorem box245_gram87_checked : box245_gram87.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram67_right = true :=
  Tree.checkToFrom_split_eq box245_gram87_run box245_gram87_left_eq box245_gram87_right_eq box245_gram88_checked box245_gram89_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
