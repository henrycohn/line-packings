module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box225.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box225.Bounds

/-! # Motion replay on coherence interval 225
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box225_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram55_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351))).map Grid.toRows)
private def box225_gram71_run0 : Option (Grid 12) := box225_gram71_run0Rows.map Grid.ofRows
private theorem box225_gram71_run0_eq : (box225_gram55_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351)) = box225_gram71_run0 := by decide +kernel

private theorem box225_gram71_run : box225_gram55_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351) = box225_gram71_run0 :=
  box225_gram71_run0_eq

private def box225_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram71_run0 0 0 1 3 (49648850925687) false).map Grid.toRows)
private def box225_gram71_left : Option (Grid 12) := box225_gram71_leftRows.map Grid.ofRows
private theorem box225_gram71_left_eq : splitChild? (encodedSigns sides) box225_gram71_run0 0 0 1 3 (49648850925687) false = box225_gram71_left := by decide +kernel

private def box225_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram71_run0 0 0 1 3 (49648850925687) true).map Grid.toRows)
private def box225_gram71_right : Option (Grid 12) := box225_gram71_rightRows.map Grid.ofRows
private theorem box225_gram71_right_eq : splitChild? (encodedSigns sides) box225_gram71_run0 0 0 1 3 (49648850925687) true = box225_gram71_right := by decide +kernel

private def box225_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram71_left.bind (run (encodedSigns sides) 24 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box225_gram72_run0 : Option (Grid 12) := box225_gram72_run0Rows.map Grid.ofRows
private theorem box225_gram72_run0_eq : (box225_gram71_left.bind (run (encodedSigns sides) 24 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310)) = box225_gram72_run0 := by decide +kernel

private theorem box225_gram72_run : box225_gram71_left.bind (run (encodedSigns sides) 24 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310) = box225_gram72_run0 :=
  box225_gram72_run0_eq

def box225_gram72 : Tree 12 := .close 24 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310
private theorem box225_gram72_checked : box225_gram72.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram71_left = true :=
  Tree.checkToFrom_close_eq box225_gram72_run (by decide +kernel)

private def box225_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram71_right.bind (run (encodedSigns sides) 13 0x7590a95043a69083a05380535041403163107394638160814351))).map Grid.toRows)
private def box225_gram73_run0 : Option (Grid 12) := box225_gram73_run0Rows.map Grid.ofRows
private theorem box225_gram73_run0_eq : (box225_gram71_right.bind (run (encodedSigns sides) 13 0x7590a95043a69083a05380535041403163107394638160814351)) = box225_gram73_run0 := by decide +kernel

private theorem box225_gram73_run : box225_gram71_right.bind (run (encodedSigns sides) 13 0x7590a95043a69083a05380535041403163107394638160814351) = box225_gram73_run0 :=
  box225_gram73_run0_eq

private def box225_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram73_run0 0 0 3 5 (-81828617148934) false).map Grid.toRows)
private def box225_gram73_left : Option (Grid 12) := box225_gram73_leftRows.map Grid.ofRows
private theorem box225_gram73_left_eq : splitChild? (encodedSigns sides) box225_gram73_run0 0 0 3 5 (-81828617148934) false = box225_gram73_left := by decide +kernel

private def box225_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram73_run0 0 0 3 5 (-81828617148934) true).map Grid.toRows)
private def box225_gram73_right : Option (Grid 12) := box225_gram73_rightRows.map Grid.ofRows
private theorem box225_gram73_right_eq : splitChild? (encodedSigns sides) box225_gram73_run0 0 0 3 5 (-81828617148934) true = box225_gram73_right := by decide +kernel

private def box225_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram73_left.bind (run (encodedSigns sides) 32 0x8793a153708263816081a18681957394a5747154a893a9539451a731873175319170a18681957394a5747154a893a953a15370829451a731873175319170a57471547082a731873175317590a186819573a4a893a7939083a9539853a15391538053a1434351))).map Grid.toRows)
private def box225_gram74_run0 : Option (Grid 12) := box225_gram74_run0Rows.map Grid.ofRows
private theorem box225_gram74_run0_eq : (box225_gram73_left.bind (run (encodedSigns sides) 32 0x8793a153708263816081a18681957394a5747154a893a9539451a731873175319170a18681957394a5747154a893a953a15370829451a731873175319170a57471547082a731873175317590a186819573a4a893a7939083a9539853a15391538053a1434351)) = box225_gram74_run0 := by decide +kernel

private def box225_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram74_run0.bind (run (encodedSigns sides) 19 0x8793a153708263816081a18681957394a5747154a893a9539451a731873175319170a1868195))).map Grid.toRows)
private def box225_gram74_run32 : Option (Grid 12) := box225_gram74_run32Rows.map Grid.ofRows
private theorem box225_gram74_run32_eq : (box225_gram74_run0.bind (run (encodedSigns sides) 19 0x8793a153708263816081a18681957394a5747154a893a9539451a731873175319170a1868195)) = box225_gram74_run32 := by decide +kernel

private theorem box225_gram74_run : box225_gram73_left.bind (run (encodedSigns sides) 51 0x8793a153708263816081a18681957394a5747154a893a9539451a731873175319170a18681957394a5747154a893a953a15370829451a731873175319170a57471547082a731873175317590a186819573a4a893a7939083a9539853a15391538053a1434351) = box225_gram74_run32 :=
  run_from_eq (encodedSigns sides) 32 19 0x8793a153708263816081a18681957394a5747154a893a9539451a731873175319170a18681957394a5747154a893a953a15370829451a731873175319170a57471547082a731873175317590a186819573a4a893a7939083a9539853a15391538053a1434351 box225_gram74_run0_eq (box225_gram74_run32_eq)

private def box225_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram74_run32 0 0 1 3 (60225782498419) false).map Grid.toRows)
private def box225_gram74_left : Option (Grid 12) := box225_gram74_leftRows.map Grid.ofRows
private theorem box225_gram74_left_eq : splitChild? (encodedSigns sides) box225_gram74_run32 0 0 1 3 (60225782498419) false = box225_gram74_left := by decide +kernel

private def box225_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box225_gram74_run32 0 0 1 3 (60225782498419) true).map Grid.toRows)
private def box225_gram74_right : Option (Grid 12) := box225_gram74_rightRows.map Grid.ofRows
private theorem box225_gram74_right_eq : splitChild? (encodedSigns sides) box225_gram74_run32 0 0 1 3 (60225782498419) true = box225_gram74_right := by decide +kernel

private def box225_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram74_left.bind (run (encodedSigns sides) 30 0x638563a4658386726381645187317631653165a8819573a463a47394a5747154a893a9539153867294514351a7318731763175316431917073106310))).map Grid.toRows)
private def box225_gram75_run0 : Option (Grid 12) := box225_gram75_run0Rows.map Grid.ofRows
private theorem box225_gram75_run0_eq : (box225_gram74_left.bind (run (encodedSigns sides) 30 0x638563a4658386726381645187317631653165a8819573a463a47394a5747154a893a9539153867294514351a7318731763175316431917073106310)) = box225_gram75_run0 := by decide +kernel

private theorem box225_gram75_run : box225_gram74_left.bind (run (encodedSigns sides) 30 0x638563a4658386726381645187317631653165a8819573a463a47394a5747154a893a9539153867294514351a7318731763175316431917073106310) = box225_gram75_run0 :=
  box225_gram75_run0_eq

def box225_gram75 : Tree 12 := .close 30 0x638563a4658386726381645187317631653165a8819573a463a47394a5747154a893a9539153867294514351a7318731763175316431917073106310
private theorem box225_gram75_checked : box225_gram75.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram74_left = true :=
  Tree.checkToFrom_close_eq box225_gram75_run (by decide +kernel)

private def box225_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram74_right.bind (run (encodedSigns sides) 32 0x43a6438686a56385846563a4a564a8936583a9538672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394a57471549153a1434351a731753164316310))).map Grid.toRows)
private def box225_gram76_run0 : Option (Grid 12) := box225_gram76_run0Rows.map Grid.ofRows
private theorem box225_gram76_run0_eq : (box225_gram74_right.bind (run (encodedSigns sides) 32 0x43a6438686a56385846563a4a564a8936583a9538672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394a57471549153a1434351a731753164316310)) = box225_gram76_run0 := by decide +kernel

private def box225_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram76_run0.bind (run (encodedSigns sides) 17 0x43a6438686a56385846563a4a564a8936583a9538672a68163816451873176316531))).map Grid.toRows)
private def box225_gram76_run32 : Option (Grid 12) := box225_gram76_run32Rows.map Grid.ofRows
private theorem box225_gram76_run32_eq : (box225_gram76_run0.bind (run (encodedSigns sides) 17 0x43a6438686a56385846563a4a564a8936583a9538672a68163816451873176316531)) = box225_gram76_run32 := by decide +kernel

private theorem box225_gram76_run : box225_gram74_right.bind (run (encodedSigns sides) 49 0x43a6438686a56385846563a4a564a8936583a9538672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394a57471549153a1434351a731753164316310) = box225_gram76_run32 :=
  run_from_eq (encodedSigns sides) 32 17 0x43a6438686a56385846563a4a564a8936583a9538672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394a57471549153a1434351a731753164316310 box225_gram76_run0_eq (box225_gram76_run32_eq)

def box225_gram76 : Tree 12 := .close 49 0x43a6438686a56385846563a4a564a8936583a9538672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394a57471549153a1434351a731753164316310
private theorem box225_gram76_checked : box225_gram76.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram74_right = true :=
  Tree.checkToFrom_close_eq box225_gram76_run (by decide +kernel)

def box225_gram74 : Tree 12 := .split 51 0x8793a153708263816081a18681957394a5747154a893a9539451a731873175319170a18681957394a5747154a893a953a15370829451a731873175319170a57471547082a731873175317590a186819573a4a893a7939083a9539853a15391538053a1434351 1 3 (60225782498419) box225_gram75 box225_gram76
private theorem box225_gram74_checked : box225_gram74.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram73_left = true :=
  Tree.checkToFrom_split_eq box225_gram74_run box225_gram74_left_eq box225_gram74_right_eq box225_gram75_checked box225_gram76_checked

private def box225_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram73_right.bind (run (encodedSigns sides) 32 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531))).map Grid.toRows)
private def box225_gram77_run0 : Option (Grid 12) := box225_gram77_run0Rows.map Grid.ofRows
private theorem box225_gram77_run0_eq : (box225_gram73_right.bind (run (encodedSigns sides) 32 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531)) = box225_gram77_run0 := by decide +kernel

private def box225_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box225_gram77_run0.bind (run (encodedSigns sides) 15 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a5))).map Grid.toRows)
private def box225_gram77_run32 : Option (Grid 12) := box225_gram77_run32Rows.map Grid.ofRows
private theorem box225_gram77_run32_eq : (box225_gram77_run0.bind (run (encodedSigns sides) 15 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a5)) = box225_gram77_run32 := by decide +kernel

private theorem box225_gram77_run : box225_gram73_right.bind (run (encodedSigns sides) 47 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531) = box225_gram77_run32 :=
  run_from_eq (encodedSigns sides) 32 15 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531 box225_gram77_run0_eq (box225_gram77_run32_eq)

def box225_gram77 : Tree 12 := .close 47 0xa9b6a6859685a574a893a9539653867287a176317531653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531
private theorem box225_gram77_checked : box225_gram77.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram73_right = true :=
  Tree.checkToFrom_close_eq box225_gram77_run (by decide +kernel)

def box225_gram73 : Tree 12 := .split 13 0x7590a95043a69083a05380535041403163107394638160814351 3 5 (-81828617148934) box225_gram74 box225_gram77
private theorem box225_gram73_checked : box225_gram73.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram71_right = true :=
  Tree.checkToFrom_split_eq box225_gram73_run box225_gram73_left_eq box225_gram73_right_eq box225_gram74_checked box225_gram77_checked

def box225_gram71 : Tree 12 := .split 17 0x7154638175908195918390838053819580959183a053504175314031739498534351 1 3 (49648850925687) box225_gram72 box225_gram73
theorem box225_gram71_checked : box225_gram71.checkToFrom (encodedSigns sides) (finish box225Bounds) box225_gram55_right = true :=
  Tree.checkToFrom_split_eq box225_gram71_run box225_gram71_left_eq box225_gram71_right_eq box225_gram72_checked box225_gram73_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
