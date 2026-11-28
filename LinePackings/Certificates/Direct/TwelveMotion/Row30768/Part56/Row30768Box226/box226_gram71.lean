module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box226.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box226.Bounds

/-! # Motion replay on coherence interval 226
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box226_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram55_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351))).map Grid.toRows)
private def box226_gram71_run0 : Option (Grid 12) := box226_gram71_run0Rows.map Grid.ofRows
private theorem box226_gram71_run0_eq : (box226_gram55_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351)) = box226_gram71_run0 := by decide +kernel

private theorem box226_gram71_run : box226_gram55_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351) = box226_gram71_run0 :=
  box226_gram71_run0_eq

private def box226_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram71_run0 0 0 1 3 (49700284371750) false).map Grid.toRows)
private def box226_gram71_left : Option (Grid 12) := box226_gram71_leftRows.map Grid.ofRows
private theorem box226_gram71_left_eq : splitChild? (encodedSigns sides) box226_gram71_run0 0 0 1 3 (49700284371750) false = box226_gram71_left := by decide +kernel

private def box226_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram71_run0 0 0 1 3 (49700284371750) true).map Grid.toRows)
private def box226_gram71_right : Option (Grid 12) := box226_gram71_rightRows.map Grid.ofRows
private theorem box226_gram71_right_eq : splitChild? (encodedSigns sides) box226_gram71_run0 0 0 1 3 (49700284371750) true = box226_gram71_right := by decide +kernel

private def box226_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram71_left.bind (run (encodedSigns sides) 24 0x8762863176313170731063a58195a574715487939153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box226_gram72_run0 : Option (Grid 12) := box226_gram72_run0Rows.map Grid.ofRows
private theorem box226_gram72_run0_eq : (box226_gram71_left.bind (run (encodedSigns sides) 24 0x8762863176313170731063a58195a574715487939153a7437082638173514351a7318731753165318031a13073104310)) = box226_gram72_run0 := by decide +kernel

private theorem box226_gram72_run : box226_gram71_left.bind (run (encodedSigns sides) 24 0x8762863176313170731063a58195a574715487939153a7437082638173514351a7318731753165318031a13073104310) = box226_gram72_run0 :=
  box226_gram72_run0_eq

def box226_gram72 : Tree 12 := .close 24 0x8762863176313170731063a58195a574715487939153a7437082638173514351a7318731753165318031a13073104310
private theorem box226_gram72_checked : box226_gram72.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram71_left = true :=
  Tree.checkToFrom_close_eq box226_gram72_run (by decide +kernel)

private def box226_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram71_right.bind (run (encodedSigns sides) 17 0x43a6715475317590a95063109083a053805363816081504140318195739491534351))).map Grid.toRows)
private def box226_gram73_run0 : Option (Grid 12) := box226_gram73_run0Rows.map Grid.ofRows
private theorem box226_gram73_run0_eq : (box226_gram71_right.bind (run (encodedSigns sides) 17 0x43a6715475317590a95063109083a053805363816081504140318195739491534351)) = box226_gram73_run0 := by decide +kernel

private theorem box226_gram73_run : box226_gram71_right.bind (run (encodedSigns sides) 17 0x43a6715475317590a95063109083a053805363816081504140318195739491534351) = box226_gram73_run0 :=
  box226_gram73_run0_eq

private def box226_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram73_run0 0 0 3 5 (-81837871747146) false).map Grid.toRows)
private def box226_gram73_left : Option (Grid 12) := box226_gram73_leftRows.map Grid.ofRows
private theorem box226_gram73_left_eq : splitChild? (encodedSigns sides) box226_gram73_run0 0 0 3 5 (-81837871747146) false = box226_gram73_left := by decide +kernel

private def box226_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram73_run0 0 0 3 5 (-81837871747146) true).map Grid.toRows)
private def box226_gram73_right : Option (Grid 12) := box226_gram73_rightRows.map Grid.ofRows
private theorem box226_gram73_right_eq : splitChild? (encodedSigns sides) box226_gram73_run0 0 0 3 5 (-81837871747146) true = box226_gram73_right := by decide +kernel

private def box226_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram73_left.bind (run (encodedSigns sides) 15 0x638160817590a186819573a4a893a7939083a953985391538053a1434351))).map Grid.toRows)
private def box226_gram74_run0 : Option (Grid 12) := box226_gram74_run0Rows.map Grid.ofRows
private theorem box226_gram74_run0_eq : (box226_gram73_left.bind (run (encodedSigns sides) 15 0x638160817590a186819573a4a893a7939083a953985391538053a1434351)) = box226_gram74_run0 := by decide +kernel

private theorem box226_gram74_run : box226_gram73_left.bind (run (encodedSigns sides) 15 0x638160817590a186819573a4a893a7939083a953985391538053a1434351) = box226_gram74_run0 :=
  box226_gram74_run0_eq

private def box226_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram74_run0 0 0 1 3 (60269445895258) false).map Grid.toRows)
private def box226_gram74_left : Option (Grid 12) := box226_gram74_leftRows.map Grid.ofRows
private theorem box226_gram74_left_eq : splitChild? (encodedSigns sides) box226_gram74_run0 0 0 1 3 (60269445895258) false = box226_gram74_left := by decide +kernel

private def box226_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box226_gram74_run0 0 0 1 3 (60269445895258) true).map Grid.toRows)
private def box226_gram74_right : Option (Grid 12) := box226_gram74_rightRows.map Grid.ofRows
private theorem box226_gram74_right_eq : splitChild? (encodedSigns sides) box226_gram74_run0 0 0 1 3 (60269445895258) true = box226_gram74_right := by decide +kernel

private def box226_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram74_left.bind (run (encodedSigns sides) 27 0x3186819563a49173867273a1873176316431a186819573a463a4739471549153a1438672638194514351873176317531643173106310))).map Grid.toRows)
private def box226_gram75_run0 : Option (Grid 12) := box226_gram75_run0Rows.map Grid.ofRows
private theorem box226_gram75_run0_eq : (box226_gram74_left.bind (run (encodedSigns sides) 27 0x3186819563a49173867273a1873176316431a186819573a463a4739471549153a1438672638194514351873176317531643173106310)) = box226_gram75_run0 := by decide +kernel

private theorem box226_gram75_run : box226_gram74_left.bind (run (encodedSigns sides) 27 0x3186819563a49173867273a1873176316431a186819573a463a4739471549153a1438672638194514351873176317531643173106310) = box226_gram75_run0 :=
  box226_gram75_run0_eq

def box226_gram75 : Tree 12 := .close 27 0x3186819563a49173867273a1873176316431a186819573a463a4739471549153a1438672638194514351873176317531643173106310
private theorem box226_gram75_checked : box226_gram75.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram74_left = true :=
  Tree.checkToFrom_close_eq box226_gram75_run (by decide +kernel)

private def box226_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram74_right.bind (run (encodedSigns sides) 32 0xa9b6a685a564a89396836583a953a643867263816451873176316531731065a843a6819573a463a4a5747154a8939173a95370828672a731873176317531643143a6819573a463a47394a57471549153a14394514351a7317531643180316310))).map Grid.toRows)
private def box226_gram76_run0 : Option (Grid 12) := box226_gram76_run0Rows.map Grid.ofRows
private theorem box226_gram76_run0_eq : (box226_gram74_right.bind (run (encodedSigns sides) 32 0xa9b6a685a564a89396836583a953a643867263816451873176316531731065a843a6819573a463a4a5747154a8939173a95370828672a731873176317531643143a6819573a463a47394a57471549153a14394514351a7317531643180316310)) = box226_gram76_run0 := by decide +kernel

private def box226_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram76_run0.bind (run (encodedSigns sides) 16 0xa9b6a685a564a89396836583a953a643867263816451873176316531731065a8))).map Grid.toRows)
private def box226_gram76_run32 : Option (Grid 12) := box226_gram76_run32Rows.map Grid.ofRows
private theorem box226_gram76_run32_eq : (box226_gram76_run0.bind (run (encodedSigns sides) 16 0xa9b6a685a564a89396836583a953a643867263816451873176316531731065a8)) = box226_gram76_run32 := by decide +kernel

private theorem box226_gram76_run : box226_gram74_right.bind (run (encodedSigns sides) 48 0xa9b6a685a564a89396836583a953a643867263816451873176316531731065a843a6819573a463a4a5747154a8939173a95370828672a731873176317531643143a6819573a463a47394a57471549153a14394514351a7317531643180316310) = box226_gram76_run32 :=
  run_from_eq (encodedSigns sides) 32 16 0xa9b6a685a564a89396836583a953a643867263816451873176316531731065a843a6819573a463a4a5747154a8939173a95370828672a731873176317531643143a6819573a463a47394a57471549153a14394514351a7317531643180316310 box226_gram76_run0_eq (box226_gram76_run32_eq)

def box226_gram76 : Tree 12 := .close 48 0xa9b6a685a564a89396836583a953a643867263816451873176316531731065a843a6819573a463a4a5747154a8939173a95370828672a731873176317531643143a6819573a463a47394a57471549153a14394514351a7317531643180316310
private theorem box226_gram76_checked : box226_gram76.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram74_right = true :=
  Tree.checkToFrom_close_eq box226_gram76_run (by decide +kernel)

def box226_gram74 : Tree 12 := .split 15 0x638160817590a186819573a4a893a7939083a953985391538053a1434351 1 3 (60269445895258) box226_gram75 box226_gram76
private theorem box226_gram74_checked : box226_gram74.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram73_left = true :=
  Tree.checkToFrom_split_eq box226_gram74_run box226_gram74_left_eq box226_gram74_right_eq box226_gram75_checked box226_gram76_checked

private def box226_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram73_right.bind (run (encodedSigns sides) 32 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a5a5747154a893a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531))).map Grid.toRows)
private def box226_gram77_run0 : Option (Grid 12) := box226_gram77_run0Rows.map Grid.ofRows
private theorem box226_gram77_run0_eq : (box226_gram73_right.bind (run (encodedSigns sides) 32 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a5a5747154a893a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531)) = box226_gram77_run0 := by decide +kernel

private def box226_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box226_gram77_run0.bind (run (encodedSigns sides) 13 0xa9b6a6859685a574a893a9539653867287a176317531653165a8))).map Grid.toRows)
private def box226_gram77_run32 : Option (Grid 12) := box226_gram77_run32Rows.map Grid.ofRows
private theorem box226_gram77_run32_eq : (box226_gram77_run0.bind (run (encodedSigns sides) 13 0xa9b6a6859685a574a893a9539653867287a176317531653165a8)) = box226_gram77_run32 := by decide +kernel

private theorem box226_gram77_run : box226_gram73_right.bind (run (encodedSigns sides) 45 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a5a5747154a893a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531) = box226_gram77_run32 :=
  run_from_eq (encodedSigns sides) 32 13 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a5a5747154a893a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531 box226_gram77_run0_eq (box226_gram77_run32_eq)

def box226_gram77 : Tree 12 := .close 45 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a5a5747154a893a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531
private theorem box226_gram77_checked : box226_gram77.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram73_right = true :=
  Tree.checkToFrom_close_eq box226_gram77_run (by decide +kernel)

def box226_gram73 : Tree 12 := .split 17 0x43a6715475317590a95063109083a053805363816081504140318195739491534351 3 5 (-81837871747146) box226_gram74 box226_gram77
private theorem box226_gram73_checked : box226_gram73.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram71_right = true :=
  Tree.checkToFrom_split_eq box226_gram73_run box226_gram73_left_eq box226_gram73_right_eq box226_gram74_checked box226_gram77_checked

def box226_gram71 : Tree 12 := .split 17 0x7154638175908195918390838053819580959183a053504175314031739498534351 1 3 (49700284371750) box226_gram72 box226_gram73
theorem box226_gram71_checked : box226_gram71.checkToFrom (encodedSigns sides) (finish box226Bounds) box226_gram55_right = true :=
  Tree.checkToFrom_split_eq box226_gram71_run box226_gram71_left_eq box226_gram71_right_eq box226_gram72_checked box226_gram73_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
