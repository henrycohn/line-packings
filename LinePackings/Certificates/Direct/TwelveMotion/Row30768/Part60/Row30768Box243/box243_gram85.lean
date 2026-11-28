module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box243.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box243.Bounds

/-! # Motion replay on coherence interval 243
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box243_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram65_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351))).map Grid.toRows)
private def box243_gram85_run0 : Option (Grid 12) := box243_gram85_run0Rows.map Grid.ofRows
private theorem box243_gram85_run0_eq : (box243_gram65_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351)) = box243_gram85_run0 := by decide +kernel

private theorem box243_gram85_run : box243_gram65_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351) = box243_gram85_run0 :=
  box243_gram85_run0_eq

private def box243_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram85_run0 0 0 1 3 (50574601378963) false).map Grid.toRows)
private def box243_gram85_left : Option (Grid 12) := box243_gram85_leftRows.map Grid.ofRows
private theorem box243_gram85_left_eq : splitChild? (encodedSigns sides) box243_gram85_run0 0 0 1 3 (50574601378963) false = box243_gram85_left := by decide +kernel

private def box243_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram85_run0 0 0 1 3 (50574601378963) true).map Grid.toRows)
private def box243_gram85_right : Option (Grid 12) := box243_gram85_rightRows.map Grid.ofRows
private theorem box243_gram85_right_eq : splitChild? (encodedSigns sides) box243_gram85_run0 0 0 1 3 (50574601378963) true = box243_gram85_right := by decide +kernel

private def box243_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram85_left.bind (run (encodedSigns sides) 26 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box243_gram86_run0 : Option (Grid 12) := box243_gram86_run0Rows.map Grid.ofRows
private theorem box243_gram86_run0_eq : (box243_gram85_left.bind (run (encodedSigns sides) 26 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310)) = box243_gram86_run0 := by decide +kernel

private theorem box243_gram86_run : box243_gram85_left.bind (run (encodedSigns sides) 26 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310) = box243_gram86_run0 :=
  box243_gram86_run0_eq

def box243_gram86 : Tree 12 := .close 26 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a731873175316531a13073104310
private theorem box243_gram86_checked : box243_gram86.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram85_left = true :=
  Tree.checkToFrom_close_eq box243_gram86_run (by decide +kernel)

private def box243_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram85_right.bind (run (encodedSigns sides) 3 0xa73173944351))).map Grid.toRows)
private def box243_gram87_run0 : Option (Grid 12) := box243_gram87_run0Rows.map Grid.ofRows
private theorem box243_gram87_run0_eq : (box243_gram85_right.bind (run (encodedSigns sides) 3 0xa73173944351)) = box243_gram87_run0 := by decide +kernel

private theorem box243_gram87_run : box243_gram85_right.bind (run (encodedSigns sides) 3 0xa73173944351) = box243_gram87_run0 :=
  box243_gram87_run0_eq

private def box243_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram87_run0 0 0 3 5 (-81993135231786) false).map Grid.toRows)
private def box243_gram87_left : Option (Grid 12) := box243_gram87_leftRows.map Grid.ofRows
private theorem box243_gram87_left_eq : splitChild? (encodedSigns sides) box243_gram87_run0 0 0 3 5 (-81993135231786) false = box243_gram87_left := by decide +kernel

private def box243_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram87_run0 0 0 3 5 (-81993135231786) true).map Grid.toRows)
private def box243_gram87_right : Option (Grid 12) := box243_gram87_rightRows.map Grid.ofRows
private theorem box243_gram87_right_eq : splitChild? (encodedSigns sides) box243_gram87_run0 0 0 3 5 (-81993135231786) true = box243_gram87_right := by decide +kernel

private def box243_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram87_left.bind (run (encodedSigns sides) 14 0x715475317154879363816081819573a49853a15391538053a1434351))).map Grid.toRows)
private def box243_gram88_run0 : Option (Grid 12) := box243_gram88_run0Rows.map Grid.ofRows
private theorem box243_gram88_run0_eq : (box243_gram87_left.bind (run (encodedSigns sides) 14 0x715475317154879363816081819573a49853a15391538053a1434351)) = box243_gram88_run0 := by decide +kernel

private theorem box243_gram88_run : box243_gram87_left.bind (run (encodedSigns sides) 14 0x715475317154879363816081819573a49853a15391538053a1434351) = box243_gram88_run0 :=
  box243_gram88_run0_eq

private def box243_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram88_run0 0 0 1 3 (61011092836569) false).map Grid.toRows)
private def box243_gram88_left : Option (Grid 12) := box243_gram88_leftRows.map Grid.ofRows
private theorem box243_gram88_left_eq : splitChild? (encodedSigns sides) box243_gram88_run0 0 0 1 3 (61011092836569) false = box243_gram88_left := by decide +kernel

private def box243_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram88_run0 0 0 1 3 (61011092836569) true).map Grid.toRows)
private def box243_gram88_right : Option (Grid 12) := box243_gram88_rightRows.map Grid.ofRows
private theorem box243_gram88_right_eq : splitChild? (encodedSigns sides) box243_gram88_run0 0 0 1 3 (61011092836569) true = box243_gram88_right := by decide +kernel

private def box243_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram88_left.bind (run (encodedSigns sides) 32 0xa541a531a186318686a563a58195a574a893a953a1538672a731873176317531653175909170a1868195a98573a463a47394a5747154908391538053a143708286726381945143515041a73187317631753164318031403173106310))).map Grid.toRows)
private def box243_gram89_run0 : Option (Grid 12) := box243_gram89_run0Rows.map Grid.ofRows
private theorem box243_gram89_run0_eq : (box243_gram88_left.bind (run (encodedSigns sides) 32 0xa541a531a186318686a563a58195a574a893a953a1538672a731873176317531653175909170a1868195a98573a463a47394a5747154908391538053a143708286726381945143515041a73187317631753164318031403173106310)) = box243_gram89_run0 := by decide +kernel

private def box243_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram89_run0.bind (run (encodedSigns sides) 14 0xa541a531a186318686a563a58195a574a893a953a1538672a7318731))).map Grid.toRows)
private def box243_gram89_run32 : Option (Grid 12) := box243_gram89_run32Rows.map Grid.ofRows
private theorem box243_gram89_run32_eq : (box243_gram89_run0.bind (run (encodedSigns sides) 14 0xa541a531a186318686a563a58195a574a893a953a1538672a7318731)) = box243_gram89_run32 := by decide +kernel

private theorem box243_gram89_run : box243_gram88_left.bind (run (encodedSigns sides) 46 0xa541a531a186318686a563a58195a574a893a953a1538672a731873176317531653175909170a1868195a98573a463a47394a5747154908391538053a143708286726381945143515041a73187317631753164318031403173106310) = box243_gram89_run32 :=
  run_from_eq (encodedSigns sides) 32 14 0xa541a531a186318686a563a58195a574a893a953a1538672a731873176317531653175909170a1868195a98573a463a47394a5747154908391538053a143708286726381945143515041a73187317631753164318031403173106310 box243_gram89_run0_eq (box243_gram89_run32_eq)

def box243_gram89 : Tree 12 := .close 46 0xa541a531a186318686a563a58195a574a893a953a1538672a731873176317531653175909170a1868195a98573a463a47394a5747154908391538053a143708286726381945143515041a73187317631753164318031403173106310
private theorem box243_gram89_checked : box243_gram89.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram88_left = true :=
  Tree.checkToFrom_close_eq box243_gram89_run (by decide +kernel)

private def box243_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram88_right.bind (run (encodedSigns sides) 32 0x418584658463816386726381873176316531643176ba43a6819573a463a491a38793a953a1438672a6816381a73176316431731043a6a18663a4a5747154a893a953a14386726381a7318731763175316431731043a6a1868195a98563a4a5747154917370828672a73187317631753164317590819573a463a47394715490839153805343517531643150316310))).map Grid.toRows)
private def box243_gram90_run0 : Option (Grid 12) := box243_gram90_run0Rows.map Grid.ofRows
private theorem box243_gram90_run0_eq : (box243_gram88_right.bind (run (encodedSigns sides) 32 0x418584658463816386726381873176316531643176ba43a6819573a463a491a38793a953a1438672a6816381a73176316431731043a6a18663a4a5747154a893a953a14386726381a7318731763175316431731043a6a1868195a98563a4a5747154917370828672a73187317631753164317590819573a463a47394715490839153805343517531643150316310)) = box243_gram90_run0 := by decide +kernel

private def box243_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram90_run0.bind (run (encodedSigns sides) 32 0x418584658463816386726381873176316531643176ba43a6819573a463a491a38793a953a1438672a6816381a73176316431731043a6a18663a4a5747154a893a953a14386726381a73187317631))).map Grid.toRows)
private def box243_gram90_run32 : Option (Grid 12) := box243_gram90_run32Rows.map Grid.ofRows
private theorem box243_gram90_run32_eq : (box243_gram90_run0.bind (run (encodedSigns sides) 32 0x418584658463816386726381873176316531643176ba43a6819573a463a491a38793a953a1438672a6816381a73176316431731043a6a18663a4a5747154a893a953a14386726381a73187317631)) = box243_gram90_run32 := by decide +kernel

private def box243_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram90_run32.bind (run (encodedSigns sides) 7 0x4185846584638163867263818731))).map Grid.toRows)
private def box243_gram90_run64 : Option (Grid 12) := box243_gram90_run64Rows.map Grid.ofRows
private theorem box243_gram90_run64_eq : (box243_gram90_run32.bind (run (encodedSigns sides) 7 0x4185846584638163867263818731)) = box243_gram90_run64 := by decide +kernel

private theorem box243_gram90_run : box243_gram88_right.bind (run (encodedSigns sides) 71 0x418584658463816386726381873176316531643176ba43a6819573a463a491a38793a953a1438672a6816381a73176316431731043a6a18663a4a5747154a893a953a14386726381a7318731763175316431731043a6a1868195a98563a4a5747154917370828672a73187317631753164317590819573a463a47394715490839153805343517531643150316310) = box243_gram90_run64 :=
  run_from_eq (encodedSigns sides) 32 39 0x418584658463816386726381873176316531643176ba43a6819573a463a491a38793a953a1438672a6816381a73176316431731043a6a18663a4a5747154a893a953a14386726381a7318731763175316431731043a6a1868195a98563a4a5747154917370828672a73187317631753164317590819573a463a47394715490839153805343517531643150316310 box243_gram90_run0_eq (run_from_eq (encodedSigns sides) 32 7 0x418584658463816386726381873176316531643176ba43a6819573a463a491a38793a953a1438672a6816381a73176316431731043a6a18663a4a5747154a893a953a14386726381a73187317631 box243_gram90_run32_eq (box243_gram90_run64_eq))

def box243_gram90 : Tree 12 := .close 71 0x418584658463816386726381873176316531643176ba43a6819573a463a491a38793a953a1438672a6816381a73176316431731043a6a18663a4a5747154a893a953a14386726381a7318731763175316431731043a6a1868195a98563a4a5747154917370828672a73187317631753164317590819573a463a47394715490839153805343517531643150316310
private theorem box243_gram90_checked : box243_gram90.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram88_right = true :=
  Tree.checkToFrom_close_eq box243_gram90_run (by decide +kernel)

def box243_gram88 : Tree 12 := .split 14 0x715475317154879363816081819573a49853a15391538053a1434351 1 3 (61011092836569) box243_gram89 box243_gram90
private theorem box243_gram88_checked : box243_gram88.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram87_left = true :=
  Tree.checkToFrom_split_eq box243_gram88_run box243_gram88_left_eq box243_gram88_right_eq box243_gram89_checked box243_gram90_checked

private def box243_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram87_right.bind (run (encodedSigns sides) 32 0xa685a574867287a175a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731763175316531759063a5a57471549083a73175316531631060a58195a98573a463a473947154a1539153a0538053435175316531))).map Grid.toRows)
private def box243_gram91_run0 : Option (Grid 12) := box243_gram91_run0Rows.map Grid.ofRows
private theorem box243_gram91_run0_eq : (box243_gram87_right.bind (run (encodedSigns sides) 32 0xa685a574867287a175a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731763175316531759063a5a57471549083a73175316531631060a58195a98573a463a473947154a1539153a0538053435175316531)) = box243_gram91_run0 := by decide +kernel

private def box243_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram91_run0.bind (run (encodedSigns sides) 15 0xa685a574867287a175a176316531a18686a563a58195a574715491a3a893))).map Grid.toRows)
private def box243_gram91_run32 : Option (Grid 12) := box243_gram91_run32Rows.map Grid.ofRows
private theorem box243_gram91_run32_eq : (box243_gram91_run0.bind (run (encodedSigns sides) 15 0xa685a574867287a175a176316531a18686a563a58195a574715491a3a893)) = box243_gram91_run32 := by decide +kernel

private theorem box243_gram91_run : box243_gram87_right.bind (run (encodedSigns sides) 47 0xa685a574867287a175a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731763175316531759063a5a57471549083a73175316531631060a58195a98573a463a473947154a1539153a0538053435175316531) = box243_gram91_run32 :=
  run_from_eq (encodedSigns sides) 32 15 0xa685a574867287a175a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731763175316531759063a5a57471549083a73175316531631060a58195a98573a463a473947154a1539153a0538053435175316531 box243_gram91_run0_eq (box243_gram91_run32_eq)

def box243_gram91 : Tree 12 := .close 47 0xa685a574867287a175a176316531a18686a563a58195a574715491a3a893a7938793a953a15386728731763175316531759063a5a57471549083a73175316531631060a58195a98573a463a473947154a1539153a0538053435175316531
private theorem box243_gram91_checked : box243_gram91.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram87_right = true :=
  Tree.checkToFrom_close_eq box243_gram91_run (by decide +kernel)

def box243_gram87 : Tree 12 := .split 3 0xa73173944351 3 5 (-81993135231786) box243_gram88 box243_gram91
private theorem box243_gram87_checked : box243_gram87.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram85_right = true :=
  Tree.checkToFrom_split_eq box243_gram87_run box243_gram87_left_eq box243_gram87_right_eq box243_gram88_checked box243_gram91_checked

def box243_gram85 : Tree 12 := .split 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351 1 3 (50574601378963) box243_gram86 box243_gram87
theorem box243_gram85_checked : box243_gram85.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram65_right = true :=
  Tree.checkToFrom_split_eq box243_gram85_run box243_gram85_left_eq box243_gram85_right_eq box243_gram86_checked box243_gram87_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
