module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box232.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box232.Bounds

/-! # Motion replay on coherence interval 232
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box232_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram82_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box232_gram94_run0 : Option (Grid 12) := box232_gram94_run0Rows.map Grid.ofRows
private theorem box232_gram94_run0_eq : (box232_gram82_right.bind (run (encodedSigns sides) 1 0x9853)) = box232_gram94_run0 := by decide +kernel

private theorem box232_gram94_run : box232_gram82_right.bind (run (encodedSigns sides) 1 0x9853) = box232_gram94_run0 :=
  box232_gram94_run0_eq

private def box232_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram94_run0 0 0 1 3 (92098727039892) false).map Grid.toRows)
private def box232_gram94_left : Option (Grid 12) := box232_gram94_leftRows.map Grid.ofRows
private theorem box232_gram94_left_eq : splitChild? (encodedSigns sides) box232_gram94_run0 0 0 1 3 (92098727039892) false = box232_gram94_left := by decide +kernel

private def box232_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram94_run0 0 0 1 3 (92098727039892) true).map Grid.toRows)
private def box232_gram94_right : Option (Grid 12) := box232_gram94_rightRows.map Grid.ofRows
private theorem box232_gram94_right_eq : splitChild? (encodedSigns sides) box232_gram94_run0 0 0 1 3 (92098727039892) true = box232_gram94_right := by decide +kernel

private def box232_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box232_gram95_run0 : Option (Grid 12) := box232_gram95_run0Rows.map Grid.ofRows
private theorem box232_gram95_run0_eq : (box232_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box232_gram95_run0 := by decide +kernel

private theorem box232_gram95_run : box232_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box232_gram95_run0 :=
  box232_gram95_run0_eq

private def box232_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram95_run0 0 0 3 5 (-81893116807146) false).map Grid.toRows)
private def box232_gram95_left : Option (Grid 12) := box232_gram95_leftRows.map Grid.ofRows
private theorem box232_gram95_left_eq : splitChild? (encodedSigns sides) box232_gram95_run0 0 0 3 5 (-81893116807146) false = box232_gram95_left := by decide +kernel

private def box232_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram95_run0 0 0 3 5 (-81893116807146) true).map Grid.toRows)
private def box232_gram95_right : Option (Grid 12) := box232_gram95_rightRows.map Grid.ofRows
private theorem box232_gram95_right_eq : splitChild? (encodedSigns sides) box232_gram95_run0 0 0 3 5 (-81893116807146) true = box232_gram95_right := by decide +kernel

private def box232_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram95_left.bind (run (encodedSigns sides) 6 0x43a663816431918398538153))).map Grid.toRows)
private def box232_gram96_run0 : Option (Grid 12) := box232_gram96_run0Rows.map Grid.ofRows
private theorem box232_gram96_run0_eq : (box232_gram95_left.bind (run (encodedSigns sides) 6 0x43a663816431918398538153)) = box232_gram96_run0 := by decide +kernel

private theorem box232_gram96_run : box232_gram95_left.bind (run (encodedSigns sides) 6 0x43a663816431918398538153) = box232_gram96_run0 :=
  box232_gram96_run0_eq

private def box232_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram96_run0 0 0 1 3 (81576264952712) false).map Grid.toRows)
private def box232_gram96_left : Option (Grid 12) := box232_gram96_leftRows.map Grid.ofRows
private theorem box232_gram96_left_eq : splitChild? (encodedSigns sides) box232_gram96_run0 0 0 1 3 (81576264952712) false = box232_gram96_left := by decide +kernel

private def box232_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram96_run0 0 0 1 3 (81576264952712) true).map Grid.toRows)
private def box232_gram96_right : Option (Grid 12) := box232_gram96_rightRows.map Grid.ofRows
private theorem box232_gram96_right_eq : splitChild? (encodedSigns sides) box232_gram96_run0 0 0 1 3 (81576264952712) true = box232_gram96_right := by decide +kernel

private def box232_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram96_left.bind (run (encodedSigns sides) 32 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154a79391734073a95380537082504187317531403175407310b4a743a6819573a4a5747154a79391734073a95380537082504187317531643140317540731043a68195b06573a463a4a57471549173805370825041a7318731753165316431603140317540731043a6819573a463a4715491738053a143708250418731753164314031b5707540731043a673a463a4715470828731753164314031b09743a673a463a4a7316431759043a6819573a47394908391538053a1434351643150316310))).map Grid.toRows)
private def box232_gram97_run0 : Option (Grid 12) := box232_gram97_run0Rows.map Grid.ofRows
private theorem box232_gram97_run0_eq : (box232_gram96_left.bind (run (encodedSigns sides) 32 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154a79391734073a95380537082504187317531403175407310b4a743a6819573a4a5747154a79391734073a95380537082504187317531643140317540731043a68195b06573a463a4a57471549173805370825041a7318731753165316431603140317540731043a6819573a463a4715491738053a143708250418731753164314031b5707540731043a673a463a4715470828731753164314031b09743a673a463a4a7316431759043a6819573a47394908391538053a1434351643150316310)) = box232_gram97_run0 := by decide +kernel

private def box232_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram97_run0.bind (run (encodedSigns sides) 32 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154a79391734073a95380537082504187317531403175407310b4a743a6819573a4a5747154a79391734073a95380537082504187317531643140317540731043a68195b06573a463a4a57471549173805370825041a7318731753165316431603140317540731043a6819573a463a4715491738053a14370825041873175316431))).map Grid.toRows)
private def box232_gram97_run32 : Option (Grid 12) := box232_gram97_run32Rows.map Grid.ofRows
private theorem box232_gram97_run32_eq : (box232_gram97_run0.bind (run (encodedSigns sides) 32 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154a79391734073a95380537082504187317531403175407310b4a743a6819573a4a5747154a79391734073a95380537082504187317531643140317540731043a68195b06573a463a4a57471549173805370825041a7318731753165316431603140317540731043a6819573a463a4715491738053a14370825041873175316431)) = box232_gram97_run32 := by decide +kernel

private def box232_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram97_run32.bind (run (encodedSigns sides) 32 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154a79391734073a95380537082504187317531403175407310b4a743a6819573a4a5747154a79391734073a95380537082504187317531643140317540731043a6))).map Grid.toRows)
private def box232_gram97_run64 : Option (Grid 12) := box232_gram97_run64Rows.map Grid.ofRows
private theorem box232_gram97_run64_eq : (box232_gram97_run32.bind (run (encodedSigns sides) 32 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154a79391734073a95380537082504187317531403175407310b4a743a6819573a4a5747154a79391734073a95380537082504187317531643140317540731043a6)) = box232_gram97_run64 := by decide +kernel

private def box232_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram97_run64.bind (run (encodedSigns sides) 28 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154))).map Grid.toRows)
private def box232_gram97_run96 : Option (Grid 12) := box232_gram97_run96Rows.map Grid.ofRows
private theorem box232_gram97_run96_eq : (box232_gram97_run64.bind (run (encodedSigns sides) 28 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154)) = box232_gram97_run96 := by decide +kernel

private theorem box232_gram97_run : box232_gram96_left.bind (run (encodedSigns sides) 124 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154a79391734073a95380537082504187317531403175407310b4a743a6819573a4a5747154a79391734073a95380537082504187317531643140317540731043a68195b06573a463a4a57471549173805370825041a7318731753165316431603140317540731043a6819573a463a4715491738053a143708250418731753164314031b5707540731043a673a463a4715470828731753164314031b09743a673a463a4a7316431759043a6819573a47394908391538053a1434351643150316310) = box232_gram97_run96 :=
  run_from_eq (encodedSigns sides) 32 92 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154a79391734073a95380537082504187317531403175407310b4a743a6819573a4a5747154a79391734073a95380537082504187317531643140317540731043a68195b06573a463a4a57471549173805370825041a7318731753165316431603140317540731043a6819573a463a4715491738053a143708250418731753164314031b5707540731043a673a463a4715470828731753164314031b09743a673a463a4a7316431759043a6819573a47394908391538053a1434351643150316310 box232_gram97_run0_eq (run_from_eq (encodedSigns sides) 32 60 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154a79391734073a95380537082504187317531403175407310b4a743a6819573a4a5747154a79391734073a95380537082504187317531643140317540731043a68195b06573a463a4a57471549173805370825041a7318731753165316431603140317540731043a6819573a463a4715491738053a14370825041873175316431 box232_gram97_run32_eq (run_from_eq (encodedSigns sides) 32 28 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154a79391734073a95380537082504187317531403175407310b4a743a6819573a4a5747154a79391734073a95380537082504187317531643140317540731043a6 box232_gram97_run64_eq (box232_gram97_run96_eq)))

def box232_gram97 : Tree 12 := .close 124 0x7041703140313170713073bab3a743a7b3a5a574b364715475a3a793a953708287317531b590754071307310b4a7819573a4a574b0647154a79391734073a95380537082504187317531403175407310b4a743a6819573a4a5747154a79391734073a95380537082504187317531643140317540731043a68195b06573a463a4a57471549173805370825041a7318731753165316431603140317540731043a6819573a463a4715491738053a143708250418731753164314031b5707540731043a673a463a4715470828731753164314031b09743a673a463a4a7316431759043a6819573a47394908391538053a1434351643150316310
private theorem box232_gram97_checked : box232_gram97.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram96_left = true :=
  Tree.checkToFrom_close_eq box232_gram97_run (by decide +kernel)

private def box232_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram96_right.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a79387937062763175907540731073a471547062763140317590754073107154a953706276317540731043a673a47154643140317590754043a67062763164314031731073a471547590754043a6708287316431403173a47154a7317590731043a66381643160319083a163815380536381435150316310))).map Grid.toRows)
private def box232_gram98_run0 : Option (Grid 12) := box232_gram98_run0Rows.map Grid.ofRows
private theorem box232_gram98_run0_eq : (box232_gram96_right.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a79387937062763175907540731073a471547062763140317590754073107154a953706276317540731043a673a47154643140317590754043a67062763164314031731073a471547590754043a6708287316431403173a47154a7317590731043a66381643160319083a163815380536381435150316310)) = box232_gram98_run0 := by decide +kernel

private def box232_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram98_run0.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a79387937062763175907540731073a471547062763140317590754073107154a953706276317540731043a673a471546431403175907540))).map Grid.toRows)
private def box232_gram98_run32 : Option (Grid 12) := box232_gram98_run32Rows.map Grid.ofRows
private theorem box232_gram98_run32_eq : (box232_gram98_run0.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a79387937062763175907540731073a471547062763140317590754073107154a953706276317540731043a673a471546431403175907540)) = box232_gram98_run32 := by decide +kernel

private def box232_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram98_run32.bind (run (encodedSigns sides) 16 0xa5747154a7938793a9537082759075407310a5747154a7938793a95370827590))).map Grid.toRows)
private def box232_gram98_run64 : Option (Grid 12) := box232_gram98_run64Rows.map Grid.ofRows
private theorem box232_gram98_run64_eq : (box232_gram98_run32.bind (run (encodedSigns sides) 16 0xa5747154a7938793a9537082759075407310a5747154a7938793a95370827590)) = box232_gram98_run64 := by decide +kernel

private theorem box232_gram98_run : box232_gram96_right.bind (run (encodedSigns sides) 80 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a79387937062763175907540731073a471547062763140317590754073107154a953706276317540731043a673a47154643140317590754043a67062763164314031731073a471547590754043a6708287316431403173a47154a7317590731043a66381643160319083a163815380536381435150316310) = box232_gram98_run64 :=
  run_from_eq (encodedSigns sides) 32 48 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a79387937062763175907540731073a471547062763140317590754073107154a953706276317540731043a673a47154643140317590754043a67062763164314031731073a471547590754043a6708287316431403173a47154a7317590731043a66381643160319083a163815380536381435150316310 box232_gram98_run0_eq (run_from_eq (encodedSigns sides) 32 16 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a79387937062763175907540731073a471547062763140317590754073107154a953706276317540731043a673a471546431403175907540 box232_gram98_run32_eq (box232_gram98_run64_eq))

private def box232_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram98_run64 0 0 3 5 (-87186033036179) false).map Grid.toRows)
private def box232_gram98_left : Option (Grid 12) := box232_gram98_leftRows.map Grid.ofRows
private theorem box232_gram98_left_eq : splitChild? (encodedSigns sides) box232_gram98_run64 0 0 3 5 (-87186033036179) false = box232_gram98_left := by decide +kernel

private def box232_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram98_run64 0 0 3 5 (-87186033036179) true).map Grid.toRows)
private def box232_gram98_right : Option (Grid 12) := box232_gram98_rightRows.map Grid.ofRows
private theorem box232_gram98_right_eq : splitChild? (encodedSigns sides) box232_gram98_run64 0 0 3 5 (-87186033036179) true = box232_gram98_right := by decide +kernel

private def box232_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram98_left.bind (run (encodedSigns sides) 27 0xa973a9537310a5747154a793a9537082759097507540731073a4a5747154a79387939083a95398538053708243515031759075407310))).map Grid.toRows)
private def box232_gram99_run0 : Option (Grid 12) := box232_gram99_run0Rows.map Grid.ofRows
private theorem box232_gram99_run0_eq : (box232_gram98_left.bind (run (encodedSigns sides) 27 0xa973a9537310a5747154a793a9537082759097507540731073a4a5747154a79387939083a95398538053708243515031759075407310)) = box232_gram99_run0 := by decide +kernel

private theorem box232_gram99_run : box232_gram98_left.bind (run (encodedSigns sides) 27 0xa973a9537310a5747154a793a9537082759097507540731073a4a5747154a79387939083a95398538053708243515031759075407310) = box232_gram99_run0 :=
  box232_gram99_run0_eq

def box232_gram99 : Tree 12 := .close 27 0xa973a9537310a5747154a793a9537082759097507540731073a4a5747154a79387939083a95398538053708243515031759075407310
private theorem box232_gram99_checked : box232_gram99.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram98_left = true :=
  Tree.checkToFrom_close_eq box232_gram99_run (by decide +kernel)

private def box232_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram98_right.bind (run (encodedSigns sides) 10 0x74314370317071307082873173a4815380534351))).map Grid.toRows)
private def box232_gram100_run0 : Option (Grid 12) := box232_gram100_run0Rows.map Grid.ofRows
private theorem box232_gram100_run0_eq : (box232_gram98_right.bind (run (encodedSigns sides) 10 0x74314370317071307082873173a4815380534351)) = box232_gram100_run0 := by decide +kernel

private theorem box232_gram100_run : box232_gram98_right.bind (run (encodedSigns sides) 10 0x74314370317071307082873173a4815380534351) = box232_gram100_run0 :=
  box232_gram100_run0_eq

def box232_gram100 : Tree 12 := .close 10 0x74314370317071307082873173a4815380534351
private theorem box232_gram100_checked : box232_gram100.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram98_right = true :=
  Tree.checkToFrom_close_eq box232_gram100_run (by decide +kernel)

def box232_gram98 : Tree 12 := .split 80 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a79387937062763175907540731073a471547062763140317590754073107154a953706276317540731043a673a47154643140317590754043a67062763164314031731073a471547590754043a6708287316431403173a47154a7317590731043a66381643160319083a163815380536381435150316310 3 5 (-87186033036179) box232_gram99 box232_gram100
private theorem box232_gram98_checked : box232_gram98.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram96_right = true :=
  Tree.checkToFrom_split_eq box232_gram98_run box232_gram98_left_eq box232_gram98_right_eq box232_gram99_checked box232_gram100_checked

def box232_gram96 : Tree 12 := .split 6 0x43a663816431918398538153 1 3 (81576264952712) box232_gram97 box232_gram98
private theorem box232_gram96_checked : box232_gram96.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram95_left = true :=
  Tree.checkToFrom_split_eq box232_gram96_run box232_gram96_left_eq box232_gram96_right_eq box232_gram97_checked box232_gram98_checked

private def box232_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram95_right.bind (run (encodedSigns sides) 27 0x638143a6819573a471547531643143a673a4643143a691536381a7316431759073a4a794739491839083985381538053a14343515031))).map Grid.toRows)
private def box232_gram101_run0 : Option (Grid 12) := box232_gram101_run0Rows.map Grid.ofRows
private theorem box232_gram101_run0_eq : (box232_gram95_right.bind (run (encodedSigns sides) 27 0x638143a6819573a471547531643143a673a4643143a691536381a7316431759073a4a794739491839083985381538053a14343515031)) = box232_gram101_run0 := by decide +kernel

private theorem box232_gram101_run : box232_gram95_right.bind (run (encodedSigns sides) 27 0x638143a6819573a471547531643143a673a4643143a691536381a7316431759073a4a794739491839083985381538053a14343515031) = box232_gram101_run0 :=
  box232_gram101_run0_eq

private def box232_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram101_run0 0 0 1 3 (81576264952712) false).map Grid.toRows)
private def box232_gram101_left : Option (Grid 12) := box232_gram101_leftRows.map Grid.ofRows
private theorem box232_gram101_left_eq : splitChild? (encodedSigns sides) box232_gram101_run0 0 0 1 3 (81576264952712) false = box232_gram101_left := by decide +kernel

private def box232_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram101_run0 0 0 1 3 (81576264952712) true).map Grid.toRows)
private def box232_gram101_right : Option (Grid 12) := box232_gram101_rightRows.map Grid.ofRows
private theorem box232_gram101_right_eq : splitChild? (encodedSigns sides) box232_gram101_run0 0 0 1 3 (81576264952712) true = box232_gram101_right := by decide +kernel

private def box232_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram101_left.bind (run (encodedSigns sides) 30 0x43a6438686a56385846563a4a564a8936583a953a643a54386725341873176316531643143a6819573a463a473947154915394514351753164316310))).map Grid.toRows)
private def box232_gram102_run0 : Option (Grid 12) := box232_gram102_run0Rows.map Grid.ofRows
private theorem box232_gram102_run0_eq : (box232_gram101_left.bind (run (encodedSigns sides) 30 0x43a6438686a56385846563a4a564a8936583a953a643a54386725341873176316531643143a6819573a463a473947154915394514351753164316310)) = box232_gram102_run0 := by decide +kernel

private theorem box232_gram102_run : box232_gram101_left.bind (run (encodedSigns sides) 30 0x43a6438686a56385846563a4a564a8936583a953a643a54386725341873176316531643143a6819573a463a473947154915394514351753164316310) = box232_gram102_run0 :=
  box232_gram102_run0_eq

def box232_gram102 : Tree 12 := .close 30 0x43a6438686a56385846563a4a564a8936583a953a643a54386725341873176316531643143a6819573a463a473947154915394514351753164316310
private theorem box232_gram102_checked : box232_gram102.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram101_left = true :=
  Tree.checkToFrom_close_eq box232_gram102_run (by decide +kernel)

private def box232_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram101_right.bind (run (encodedSigns sides) 23 0x743131707130731043a673a47154708287317531643143a673a47154879381538053638143517531643150316310))).map Grid.toRows)
private def box232_gram103_run0 : Option (Grid 12) := box232_gram103_run0Rows.map Grid.ofRows
private theorem box232_gram103_run0_eq : (box232_gram101_right.bind (run (encodedSigns sides) 23 0x743131707130731043a673a47154708287317531643143a673a47154879381538053638143517531643150316310)) = box232_gram103_run0 := by decide +kernel

private theorem box232_gram103_run : box232_gram101_right.bind (run (encodedSigns sides) 23 0x743131707130731043a673a47154708287317531643143a673a47154879381538053638143517531643150316310) = box232_gram103_run0 :=
  box232_gram103_run0_eq

def box232_gram103 : Tree 12 := .close 23 0x743131707130731043a673a47154708287317531643143a673a47154879381538053638143517531643150316310
private theorem box232_gram103_checked : box232_gram103.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram101_right = true :=
  Tree.checkToFrom_close_eq box232_gram103_run (by decide +kernel)

def box232_gram101 : Tree 12 := .split 27 0x638143a6819573a471547531643143a673a4643143a691536381a7316431759073a4a794739491839083985381538053a14343515031 1 3 (81576264952712) box232_gram102 box232_gram103
private theorem box232_gram101_checked : box232_gram101.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram95_right = true :=
  Tree.checkToFrom_split_eq box232_gram101_run box232_gram101_left_eq box232_gram101_right_eq box232_gram102_checked box232_gram103_checked

def box232_gram95 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81893116807146) box232_gram96 box232_gram101
private theorem box232_gram95_checked : box232_gram95.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram94_left = true :=
  Tree.checkToFrom_split_eq box232_gram95_run box232_gram95_left_eq box232_gram95_right_eq box232_gram96_checked box232_gram101_checked

private def box232_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram94_right.bind (run (encodedSigns sides) 16 0xa73165a843a6a863a16363818163653163108095a98560316021213073106310))).map Grid.toRows)
private def box232_gram104_run0 : Option (Grid 12) := box232_gram104_run0Rows.map Grid.ofRows
private theorem box232_gram104_run0_eq : (box232_gram94_right.bind (run (encodedSigns sides) 16 0xa73165a843a6a863a16363818163653163108095a98560316021213073106310)) = box232_gram104_run0 := by decide +kernel

private theorem box232_gram104_run : box232_gram94_right.bind (run (encodedSigns sides) 16 0xa73165a843a6a863a16363818163653163108095a98560316021213073106310) = box232_gram104_run0 :=
  box232_gram104_run0_eq

private def box232_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram104_run0 0 0 3 5 (-81893116807146) false).map Grid.toRows)
private def box232_gram104_left : Option (Grid 12) := box232_gram104_leftRows.map Grid.ofRows
private theorem box232_gram104_left_eq : splitChild? (encodedSigns sides) box232_gram104_run0 0 0 3 5 (-81893116807146) false = box232_gram104_left := by decide +kernel

private def box232_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram104_run0 0 0 3 5 (-81893116807146) true).map Grid.toRows)
private def box232_gram104_right : Option (Grid 12) := box232_gram104_rightRows.map Grid.ofRows
private theorem box232_gram104_right_eq : splitChild? (encodedSigns sides) box232_gram104_run0 0 0 3 5 (-81893116807146) true = box232_gram104_right := by decide +kernel

private def box232_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram104_left.bind (run (encodedSigns sides) 32 0x2163328121633281731032107154216332817540321040972163328194503210409721633281759094503210b89321633281506140514031321065a8b3a573a4a893908360832163a9539853a153a05380533281506143516531))).map Grid.toRows)
private def box232_gram105_run0 : Option (Grid 12) := box232_gram105_run0Rows.map Grid.ofRows
private theorem box232_gram105_run0_eq : (box232_gram104_left.bind (run (encodedSigns sides) 32 0x2163328121633281731032107154216332817540321040972163328194503210409721633281759094503210b89321633281506140514031321065a8b3a573a4a893908360832163a9539853a153a05380533281506143516531)) = box232_gram105_run0 := by decide +kernel

private def box232_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram105_run0.bind (run (encodedSigns sides) 13 0x2163328121633281731032107154216332817540321040972163))).map Grid.toRows)
private def box232_gram105_run32 : Option (Grid 12) := box232_gram105_run32Rows.map Grid.ofRows
private theorem box232_gram105_run32_eq : (box232_gram105_run0.bind (run (encodedSigns sides) 13 0x2163328121633281731032107154216332817540321040972163)) = box232_gram105_run32 := by decide +kernel

private theorem box232_gram105_run : box232_gram104_left.bind (run (encodedSigns sides) 45 0x2163328121633281731032107154216332817540321040972163328194503210409721633281759094503210b89321633281506140514031321065a8b3a573a4a893908360832163a9539853a153a05380533281506143516531) = box232_gram105_run32 :=
  run_from_eq (encodedSigns sides) 32 13 0x2163328121633281731032107154216332817540321040972163328194503210409721633281759094503210b89321633281506140514031321065a8b3a573a4a893908360832163a9539853a153a05380533281506143516531 box232_gram105_run0_eq (box232_gram105_run32_eq)

private def box232_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram105_run32 0 0 1 3 (102621189127072) false).map Grid.toRows)
private def box232_gram105_left : Option (Grid 12) := box232_gram105_leftRows.map Grid.ofRows
private theorem box232_gram105_left_eq : splitChild? (encodedSigns sides) box232_gram105_run32 0 0 1 3 (102621189127072) false = box232_gram105_left := by decide +kernel

private def box232_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram105_run32 0 0 1 3 (102621189127072) true).map Grid.toRows)
private def box232_gram105_right : Option (Grid 12) := box232_gram105_rightRows.map Grid.ofRows
private theorem box232_gram105_right_eq : splitChild? (encodedSigns sides) box232_gram105_run32 0 0 1 3 (102621189127072) true = box232_gram105_right := by decide +kernel

private def box232_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram105_left.bind (run (encodedSigns sides) 32 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a9537062b8913281b87176318721759091709750945075402130731087ba4097b18673a5a574715421637062b8913281b8715061a731763140318721759094507540213073103210409743a6b18673a5a5647154658321637062b8916381328150616451763140317590a7509450754073103210409743a6b196a564715496836583816321639153706263813281506164517631a03140317590945075403210a18673a4658391838163216376433281326150616451435186316531403121306310))).map Grid.toRows)
private def box232_gram106_run0 : Option (Grid 12) := box232_gram106_run0Rows.map Grid.ofRows
private theorem box232_gram106_run0_eq : (box232_gram105_left.bind (run (encodedSigns sides) 32 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a9537062b8913281b87176318721759091709750945075402130731087ba4097b18673a5a574715421637062b8913281b8715061a731763140318721759094507540213073103210409743a6b18673a5a5647154658321637062b8916381328150616451763140317590a7509450754073103210409743a6b196a564715496836583816321639153706263813281506164517631a03140317590945075403210a18673a4658391838163216376433281326150616451435186316531403121306310)) = box232_gram106_run0 := by decide +kernel

private def box232_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram106_run0.bind (run (encodedSigns sides) 32 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a9537062b8913281b87176318721759091709750945075402130731087ba4097b18673a5a574715421637062b8913281b8715061a731763140318721759094507540213073103210409743a6b18673a5a5647154658321637062b8916381328150616451763140317590a7509450754073103210409743a6b196a564715496836583))).map Grid.toRows)
private def box232_gram106_run32 : Option (Grid 12) := box232_gram106_run32Rows.map Grid.ofRows
private theorem box232_gram106_run32_eq : (box232_gram106_run0.bind (run (encodedSigns sides) 32 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a9537062b8913281b87176318721759091709750945075402130731087ba4097b18673a5a574715421637062b8913281b8715061a731763140318721759094507540213073103210409743a6b18673a5a5647154658321637062b8916381328150616451763140317590a7509450754073103210409743a6b196a564715496836583)) = box232_gram106_run32 := by decide +kernel

private def box232_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram106_run32.bind (run (encodedSigns sides) 32 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a9537062b8913281b87176318721759091709750945075402130731087ba4097b18673a5a574715421637062b8913281b8715061a731763140318721759094507540))).map Grid.toRows)
private def box232_gram106_run64 : Option (Grid 12) := box232_gram106_run64Rows.map Grid.ofRows
private theorem box232_gram106_run64_eq : (box232_gram106_run32.bind (run (encodedSigns sides) 32 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a9537062b8913281b87176318721759091709750945075402130731087ba4097b18673a5a574715421637062b8913281b8715061a731763140318721759094507540)) = box232_gram106_run64 := by decide +kernel

private def box232_gram106_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram106_run64.bind (run (encodedSigns sides) 32 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a953))).map Grid.toRows)
private def box232_gram106_run96 : Option (Grid 12) := box232_gram106_run96Rows.map Grid.ofRows
private theorem box232_gram106_run96_eq : (box232_gram106_run64.bind (run (encodedSigns sides) 32 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a953)) = box232_gram106_run96 := by decide +kernel

private def box232_gram106_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram106_run96.bind (run (encodedSigns sides) 3 0x743143703170))).map Grid.toRows)
private def box232_gram106_run128 : Option (Grid 12) := box232_gram106_run128Rows.map Grid.ofRows
private theorem box232_gram106_run128_eq : (box232_gram106_run96.bind (run (encodedSigns sides) 3 0x743143703170)) = box232_gram106_run128 := by decide +kernel

private theorem box232_gram106_run : box232_gram105_left.bind (run (encodedSigns sides) 131 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a9537062b8913281b87176318721759091709750945075402130731087ba4097b18673a5a574715421637062b8913281b8715061a731763140318721759094507540213073103210409743a6b18673a5a5647154658321637062b8916381328150616451763140317590a7509450754073103210409743a6b196a564715496836583816321639153706263813281506164517631a03140317590945075403210a18673a4658391838163216376433281326150616451435186316531403121306310) = box232_gram106_run128 :=
  run_from_eq (encodedSigns sides) 32 99 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a9537062b8913281b87176318721759091709750945075402130731087ba4097b18673a5a574715421637062b8913281b8715061a731763140318721759094507540213073103210409743a6b18673a5a5647154658321637062b8916381328150616451763140317590a7509450754073103210409743a6b196a564715496836583816321639153706263813281506164517631a03140317590945075403210a18673a4658391838163216376433281326150616451435186316531403121306310 box232_gram106_run0_eq (run_from_eq (encodedSigns sides) 32 67 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a9537062b8913281b87176318721759091709750945075402130731087ba4097b18673a5a574715421637062b8913281b8715061a731763140318721759094507540213073103210409743a6b18673a5a5647154658321637062b8916381328150616451763140317590a7509450754073103210409743a6b196a564715496836583 box232_gram106_run32_eq (run_from_eq (encodedSigns sides) 32 35 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a9537062b8913281b87176318721759091709750945075402130731087ba4097b18673a5a574715421637062b8913281b8715061a731763140318721759094507540 box232_gram106_run64_eq (run_from_eq (encodedSigns sides) 32 3 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a953 box232_gram106_run96_eq (box232_gram106_run128_eq))))

def box232_gram106 : Tree 12 := .close 131 0x74314370317071307310431073bab3a9a9b74097b386715497a3a793a9537062b891b8717631872175909170945075402130731087ba4097b18673a5a5747154a893a793a9537062b8913281b87176318721759091709750945075402130731087ba4097b18673a5a574715421637062b8913281b8715061a731763140318721759094507540213073103210409743a6b18673a5a5647154658321637062b8916381328150616451763140317590a7509450754073103210409743a6b196a564715496836583816321639153706263813281506164517631a03140317590945075403210a18673a4658391838163216376433281326150616451435186316531403121306310
private theorem box232_gram106_checked : box232_gram106.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram105_left = true :=
  Tree.checkToFrom_close_eq box232_gram106_run (by decide +kernel)

private def box232_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box232_gram107_run0 : Option (Grid 12) := box232_gram107_run0Rows.map Grid.ofRows
private theorem box232_gram107_run0_eq : (box232_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box232_gram107_run0 := by decide +kernel

private theorem box232_gram107_run : box232_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box232_gram107_run0 :=
  box232_gram107_run0_eq

def box232_gram107 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box232_gram107_checked : box232_gram107.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram105_right = true :=
  Tree.checkToFrom_close_eq box232_gram107_run (by decide +kernel)

def box232_gram105 : Tree 12 := .split 45 0x2163328121633281731032107154216332817540321040972163328194503210409721633281759094503210b89321633281506140514031321065a8b3a573a4a893908360832163a9539853a153a05380533281506143516531 1 3 (102621189127072) box232_gram106 box232_gram107
private theorem box232_gram105_checked : box232_gram105.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram104_left = true :=
  Tree.checkToFrom_split_eq box232_gram105_run box232_gram105_left_eq box232_gram105_right_eq box232_gram106_checked box232_gram107_checked

private def box232_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram104_right.bind (run (encodedSigns sides) 4 0x43a6a05364517590))).map Grid.toRows)
private def box232_gram108_run0 : Option (Grid 12) := box232_gram108_run0Rows.map Grid.ofRows
private theorem box232_gram108_run0_eq : (box232_gram104_right.bind (run (encodedSigns sides) 4 0x43a6a05364517590)) = box232_gram108_run0 := by decide +kernel

private theorem box232_gram108_run : box232_gram104_right.bind (run (encodedSigns sides) 4 0x43a6a05364517590) = box232_gram108_run0 :=
  box232_gram108_run0_eq

private def box232_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram108_run0 0 0 1 3 (102621189127072) false).map Grid.toRows)
private def box232_gram108_left : Option (Grid 12) := box232_gram108_leftRows.map Grid.ofRows
private theorem box232_gram108_left_eq : splitChild? (encodedSigns sides) box232_gram108_run0 0 0 1 3 (102621189127072) false = box232_gram108_left := by decide +kernel

private def box232_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram108_run0 0 0 1 3 (102621189127072) true).map Grid.toRows)
private def box232_gram108_right : Option (Grid 12) := box232_gram108_rightRows.map Grid.ofRows
private theorem box232_gram108_right_eq : splitChild? (encodedSigns sides) box232_gram108_run0 0 0 1 3 (102621189127072) true = box232_gram108_right := by decide +kernel

private def box232_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram108_left.bind (run (encodedSigns sides) 28 0x73417130731073a470627631731043a673a471a47062638176316431a750754043a673a4a564a1638163a043645143516531503140316310))).map Grid.toRows)
private def box232_gram109_run0 : Option (Grid 12) := box232_gram109_run0Rows.map Grid.ofRows
private theorem box232_gram109_run0_eq : (box232_gram108_left.bind (run (encodedSigns sides) 28 0x73417130731073a470627631731043a673a471a47062638176316431a750754043a673a4a564a1638163a043645143516531503140316310)) = box232_gram109_run0 := by decide +kernel

private theorem box232_gram109_run : box232_gram108_left.bind (run (encodedSigns sides) 28 0x73417130731073a470627631731043a673a471a47062638176316431a750754043a673a4a564a1638163a043645143516531503140316310) = box232_gram109_run0 :=
  box232_gram109_run0_eq

def box232_gram109 : Tree 12 := .close 28 0x73417130731073a470627631731043a673a471a47062638176316431a750754043a673a4a564a1638163a043645143516531503140316310
private theorem box232_gram109_checked : box232_gram109.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram108_left = true :=
  Tree.checkToFrom_close_eq box232_gram109_run (by decide +kernel)

private def box232_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box232_gram110_run0 : Option (Grid 12) := box232_gram110_run0Rows.map Grid.ofRows
private theorem box232_gram110_run0_eq : (box232_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box232_gram110_run0 := by decide +kernel

private theorem box232_gram110_run : box232_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box232_gram110_run0 :=
  box232_gram110_run0_eq

def box232_gram110 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box232_gram110_checked : box232_gram110.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram108_right = true :=
  Tree.checkToFrom_close_eq box232_gram110_run (by decide +kernel)

def box232_gram108 : Tree 12 := .split 4 0x43a6a05364517590 1 3 (102621189127072) box232_gram109 box232_gram110
private theorem box232_gram108_checked : box232_gram108.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram104_right = true :=
  Tree.checkToFrom_split_eq box232_gram108_run box232_gram108_left_eq box232_gram108_right_eq box232_gram109_checked box232_gram110_checked

def box232_gram104 : Tree 12 := .split 16 0xa73165a843a6a863a16363818163653163108095a98560316021213073106310 3 5 (-81893116807146) box232_gram105 box232_gram108
private theorem box232_gram104_checked : box232_gram104.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram94_right = true :=
  Tree.checkToFrom_split_eq box232_gram104_run box232_gram104_left_eq box232_gram104_right_eq box232_gram105_checked box232_gram108_checked

def box232_gram94 : Tree 12 := .split 1 0x9853 1 3 (92098727039892) box232_gram95 box232_gram104
theorem box232_gram94_checked : box232_gram94.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram82_right = true :=
  Tree.checkToFrom_split_eq box232_gram94_run box232_gram94_left_eq box232_gram94_right_eq box232_gram95_checked box232_gram104_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
