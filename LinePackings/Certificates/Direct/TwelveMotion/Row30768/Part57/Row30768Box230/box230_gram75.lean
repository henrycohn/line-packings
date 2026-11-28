module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box230.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box230.Bounds

/-! # Motion replay on coherence interval 230
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box230_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram59_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351))).map Grid.toRows)
private def box230_gram75_run0 : Option (Grid 12) := box230_gram75_run0Rows.map Grid.ofRows
private theorem box230_gram75_run0_eq : (box230_gram59_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351)) = box230_gram75_run0 := by decide +kernel

private theorem box230_gram75_run : box230_gram59_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351) = box230_gram75_run0 :=
  box230_gram75_run0_eq

private def box230_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram75_run0 0 0 1 3 (49906015190827) false).map Grid.toRows)
private def box230_gram75_left : Option (Grid 12) := box230_gram75_leftRows.map Grid.ofRows
private theorem box230_gram75_left_eq : splitChild? (encodedSigns sides) box230_gram75_run0 0 0 1 3 (49906015190827) false = box230_gram75_left := by decide +kernel

private def box230_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram75_run0 0 0 1 3 (49906015190827) true).map Grid.toRows)
private def box230_gram75_right : Option (Grid 12) := box230_gram75_rightRows.map Grid.ofRows
private theorem box230_gram75_right_eq : splitChild? (encodedSigns sides) box230_gram75_run0 0 0 1 3 (49906015190827) true = box230_gram75_right := by decide +kernel

private def box230_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box230_gram76_run0 : Option (Grid 12) := box230_gram76_run0Rows.map Grid.ofRows
private theorem box230_gram76_run0_eq : (box230_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310)) = box230_gram76_run0 := by decide +kernel

private theorem box230_gram76_run : box230_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310) = box230_gram76_run0 :=
  box230_gram76_run0_eq

def box230_gram76 : Tree 12 := .close 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310
private theorem box230_gram76_checked : box230_gram76.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram75_left = true :=
  Tree.checkToFrom_close_eq box230_gram76_run (by decide +kernel)

private def box230_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram75_right.bind (run (encodedSigns sides) 9 0xa9507154a053638150417531403173944351))).map Grid.toRows)
private def box230_gram77_run0 : Option (Grid 12) := box230_gram77_run0Rows.map Grid.ofRows
private theorem box230_gram77_run0_eq : (box230_gram75_right.bind (run (encodedSigns sides) 9 0xa9507154a053638150417531403173944351)) = box230_gram77_run0 := by decide +kernel

private theorem box230_gram77_run : box230_gram75_right.bind (run (encodedSigns sides) 9 0xa9507154a053638150417531403173944351) = box230_gram77_run0 :=
  box230_gram77_run0_eq

private def box230_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram77_run0 0 0 3 5 (-81874755676043) false).map Grid.toRows)
private def box230_gram77_left : Option (Grid 12) := box230_gram77_leftRows.map Grid.ofRows
private theorem box230_gram77_left_eq : splitChild? (encodedSigns sides) box230_gram77_run0 0 0 3 5 (-81874755676043) false = box230_gram77_left := by decide +kernel

private def box230_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram77_run0 0 0 3 5 (-81874755676043) true).map Grid.toRows)
private def box230_gram77_right : Option (Grid 12) := box230_gram77_rightRows.map Grid.ofRows
private theorem box230_gram77_right_eq : splitChild? (encodedSigns sides) box230_gram77_run0 0 0 3 5 (-81874755676043) true = box230_gram77_right := by decide +kernel

private def box230_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram77_left.bind (run (encodedSigns sides) 17 0x7394715487936381608194517531819573a4a793a9539853a15391538053a1434351))).map Grid.toRows)
private def box230_gram78_run0 : Option (Grid 12) := box230_gram78_run0Rows.map Grid.ofRows
private theorem box230_gram78_run0_eq : (box230_gram77_left.bind (run (encodedSigns sides) 17 0x7394715487936381608194517531819573a4a793a9539853a15391538053a1434351)) = box230_gram78_run0 := by decide +kernel

private theorem box230_gram78_run : box230_gram77_left.bind (run (encodedSigns sides) 17 0x7394715487936381608194517531819573a4a793a9539853a15391538053a1434351) = box230_gram78_run0 :=
  box230_gram78_run0_eq

private def box230_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram78_run0 0 0 1 3 (60444058862232) false).map Grid.toRows)
private def box230_gram78_left : Option (Grid 12) := box230_gram78_leftRows.map Grid.ofRows
private theorem box230_gram78_left_eq : splitChild? (encodedSigns sides) box230_gram78_run0 0 0 1 3 (60444058862232) false = box230_gram78_left := by decide +kernel

private def box230_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram78_run0 0 0 1 3 (60444058862232) true).map Grid.toRows)
private def box230_gram78_right : Option (Grid 12) := box230_gram78_rightRows.map Grid.ofRows
private theorem box230_gram78_right_eq : splitChild? (encodedSigns sides) box230_gram78_run0 0 0 1 3 (60444058862232) true = box230_gram78_right := by decide +kernel

private def box230_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram78_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a574867263816451a7318731763175316531917065a8819573a463a47394a5747154a8939153708286724351a731873176317531643173106310))).map Grid.toRows)
private def box230_gram79_run0 : Option (Grid 12) := box230_gram79_run0Rows.map Grid.ofRows
private theorem box230_gram79_run0_eq : (box230_gram78_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a574867263816451a7318731763175316531917065a8819573a463a47394a5747154a8939153708286724351a731873176317531643173106310)) = box230_gram79_run0 := by decide +kernel

private def box230_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram79_run0.bind (run (encodedSigns sides) 1 0x3186))).map Grid.toRows)
private def box230_gram79_run32 : Option (Grid 12) := box230_gram79_run32Rows.map Grid.ofRows
private theorem box230_gram79_run32_eq : (box230_gram79_run0.bind (run (encodedSigns sides) 1 0x3186)) = box230_gram79_run32 := by decide +kernel

private theorem box230_gram79_run : box230_gram78_left.bind (run (encodedSigns sides) 33 0x318686a5819563a4a574867263816451a7318731763175316531917065a8819573a463a47394a5747154a8939153708286724351a731873176317531643173106310) = box230_gram79_run32 :=
  run_from_eq (encodedSigns sides) 32 1 0x318686a5819563a4a574867263816451a7318731763175316531917065a8819573a463a47394a5747154a8939153708286724351a731873176317531643173106310 box230_gram79_run0_eq (box230_gram79_run32_eq)

def box230_gram79 : Tree 12 := .close 33 0x318686a5819563a4a574867263816451a7318731763175316531917065a8819573a463a47394a5747154a8939153708286724351a731873176317531643173106310
private theorem box230_gram79_checked : box230_gram79.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram78_left = true :=
  Tree.checkToFrom_close_eq box230_gram79_run (by decide +kernel)

private def box230_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram78_right.bind (run (encodedSigns sides) 32 0x658386726381534187317631653176ba43a6819573a463a491a38793a953a643a14386726381a731873176316431731043a6a186819573a463a4a5747154a893917370828672a7318731763175316431759043a6819573a463a47394715490839153a14343517531643180316310))).map Grid.toRows)
private def box230_gram80_run0 : Option (Grid 12) := box230_gram80_run0Rows.map Grid.ofRows
private theorem box230_gram80_run0_eq : (box230_gram78_right.bind (run (encodedSigns sides) 32 0x658386726381534187317631653176ba43a6819573a463a491a38793a953a643a14386726381a731873176316431731043a6a186819573a463a4a5747154a893917370828672a7318731763175316431759043a6819573a463a47394715490839153a14343517531643180316310)) = box230_gram80_run0 := by decide +kernel

private def box230_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram80_run0.bind (run (encodedSigns sides) 23 0x658386726381534187317631653176ba43a6819573a463a491a38793a953a643a14386726381a731873176316431))).map Grid.toRows)
private def box230_gram80_run32 : Option (Grid 12) := box230_gram80_run32Rows.map Grid.ofRows
private theorem box230_gram80_run32_eq : (box230_gram80_run0.bind (run (encodedSigns sides) 23 0x658386726381534187317631653176ba43a6819573a463a491a38793a953a643a14386726381a731873176316431)) = box230_gram80_run32 := by decide +kernel

private theorem box230_gram80_run : box230_gram78_right.bind (run (encodedSigns sides) 55 0x658386726381534187317631653176ba43a6819573a463a491a38793a953a643a14386726381a731873176316431731043a6a186819573a463a4a5747154a893917370828672a7318731763175316431759043a6819573a463a47394715490839153a14343517531643180316310) = box230_gram80_run32 :=
  run_from_eq (encodedSigns sides) 32 23 0x658386726381534187317631653176ba43a6819573a463a491a38793a953a643a14386726381a731873176316431731043a6a186819573a463a4a5747154a893917370828672a7318731763175316431759043a6819573a463a47394715490839153a14343517531643180316310 box230_gram80_run0_eq (box230_gram80_run32_eq)

def box230_gram80 : Tree 12 := .close 55 0x658386726381534187317631653176ba43a6819573a463a491a38793a953a643a14386726381a731873176316431731043a6a186819573a463a4a5747154a893917370828672a7318731763175316431759043a6819573a463a47394715490839153a14343517531643180316310
private theorem box230_gram80_checked : box230_gram80.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram78_right = true :=
  Tree.checkToFrom_close_eq box230_gram80_run (by decide +kernel)

def box230_gram78 : Tree 12 := .split 17 0x7394715487936381608194517531819573a4a793a9539853a15391538053a1434351 1 3 (60444058862232) box230_gram79 box230_gram80
private theorem box230_gram78_checked : box230_gram78.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram77_left = true :=
  Tree.checkToFrom_split_eq box230_gram78_run box230_gram78_left_eq box230_gram78_right_eq box230_gram79_checked box230_gram80_checked

private def box230_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram77_right.bind (run (encodedSigns sides) 32 0xa541a531a186318686a563a5819591a3a893a953a153867287a176316531a18663a5a5747154a893a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531))).map Grid.toRows)
private def box230_gram81_run0 : Option (Grid 12) := box230_gram81_run0Rows.map Grid.ofRows
private theorem box230_gram81_run0_eq : (box230_gram77_right.bind (run (encodedSigns sides) 32 0xa541a531a186318686a563a5819591a3a893a953a153867287a176316531a18663a5a5747154a893a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531)) = box230_gram81_run0 := by decide +kernel

private def box230_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram81_run0.bind (run (encodedSigns sides) 15 0xa541a531a186318686a563a5819591a3a893a953a153867287a176316531))).map Grid.toRows)
private def box230_gram81_run32 : Option (Grid 12) := box230_gram81_run32Rows.map Grid.ofRows
private theorem box230_gram81_run32_eq : (box230_gram81_run0.bind (run (encodedSigns sides) 15 0xa541a531a186318686a563a5819591a3a893a953a153867287a176316531)) = box230_gram81_run32 := by decide +kernel

private theorem box230_gram81_run : box230_gram77_right.bind (run (encodedSigns sides) 47 0xa541a531a186318686a563a5819591a3a893a953a153867287a176316531a18663a5a5747154a893a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531) = box230_gram81_run32 :=
  run_from_eq (encodedSigns sides) 32 15 0xa541a531a186318686a563a5819591a3a893a953a153867287a176316531a18663a5a5747154a893a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531 box230_gram81_run0_eq (box230_gram81_run32_eq)

def box230_gram81 : Tree 12 := .close 47 0xa541a531a186318686a563a5819591a3a893a953a153867287a176316531a18663a5a5747154a893a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a953a15391538053a143435175316531
private theorem box230_gram81_checked : box230_gram81.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram77_right = true :=
  Tree.checkToFrom_close_eq box230_gram81_run (by decide +kernel)

def box230_gram77 : Tree 12 := .split 9 0xa9507154a053638150417531403173944351 3 5 (-81874755676043) box230_gram78 box230_gram81
private theorem box230_gram77_checked : box230_gram77.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram75_right = true :=
  Tree.checkToFrom_split_eq box230_gram77_run box230_gram77_left_eq box230_gram77_right_eq box230_gram78_checked box230_gram81_checked

def box230_gram75 : Tree 12 := .split 17 0x71546381753175908195918390838053819580959183a05350414031739498534351 1 3 (49906015190827) box230_gram76 box230_gram77
theorem box230_gram75_checked : box230_gram75.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram59_right = true :=
  Tree.checkToFrom_split_eq box230_gram75_run box230_gram75_left_eq box230_gram75_right_eq box230_gram76_checked box230_gram77_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
