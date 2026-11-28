module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box237.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box237.Bounds

/-! # Motion replay on coherence interval 237
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box237_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram88_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box237_gram102_run0 : Option (Grid 12) := box237_gram102_run0Rows.map Grid.ofRows
private theorem box237_gram102_run0_eq : (box237_gram88_right.bind (run (encodedSigns sides) 1 0x9853)) = box237_gram102_run0 := by decide +kernel

private theorem box237_gram102_run : box237_gram88_right.bind (run (encodedSigns sides) 1 0x9853) = box237_gram102_run0 :=
  box237_gram102_run0_eq

private def box237_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram102_run0 0 0 1 3 (92199798230784) false).map Grid.toRows)
private def box237_gram102_left : Option (Grid 12) := box237_gram102_leftRows.map Grid.ofRows
private theorem box237_gram102_left_eq : splitChild? (encodedSigns sides) box237_gram102_run0 0 0 1 3 (92199798230784) false = box237_gram102_left := by decide +kernel

private def box237_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram102_run0 0 0 1 3 (92199798230784) true).map Grid.toRows)
private def box237_gram102_right : Option (Grid 12) := box237_gram102_rightRows.map Grid.ofRows
private theorem box237_gram102_right_eq : splitChild? (encodedSigns sides) box237_gram102_run0 0 0 1 3 (92199798230784) true = box237_gram102_right := by decide +kernel

private def box237_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram102_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031))).map Grid.toRows)
private def box237_gram103_run0 : Option (Grid 12) := box237_gram103_run0Rows.map Grid.ofRows
private theorem box237_gram103_run0_eq : (box237_gram102_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031)) = box237_gram103_run0 := by decide +kernel

private theorem box237_gram103_run : box237_gram102_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031) = box237_gram103_run0 :=
  box237_gram103_run0_eq

private def box237_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram103_run0 0 0 3 5 (-81938783155710) false).map Grid.toRows)
private def box237_gram103_left : Option (Grid 12) := box237_gram103_leftRows.map Grid.ofRows
private theorem box237_gram103_left_eq : splitChild? (encodedSigns sides) box237_gram103_run0 0 0 3 5 (-81938783155710) false = box237_gram103_left := by decide +kernel

private def box237_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram103_run0 0 0 3 5 (-81938783155710) true).map Grid.toRows)
private def box237_gram103_right : Option (Grid 12) := box237_gram103_rightRows.map Grid.ofRows
private theorem box237_gram103_right_eq : splitChild? (encodedSigns sides) box237_gram103_run0 0 0 3 5 (-81938783155710) true = box237_gram103_right := by decide +kernel

private def box237_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram103_left.bind (run (encodedSigns sides) 6 0x81959153918398538153a053))).map Grid.toRows)
private def box237_gram104_run0 : Option (Grid 12) := box237_gram104_run0Rows.map Grid.ofRows
private theorem box237_gram104_run0_eq : (box237_gram103_left.bind (run (encodedSigns sides) 6 0x81959153918398538153a053)) = box237_gram104_run0 := by decide +kernel

private theorem box237_gram104_run : box237_gram103_left.bind (run (encodedSigns sides) 6 0x81959153918398538153a053) = box237_gram104_run0 :=
  box237_gram104_run0_eq

private def box237_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram104_run0 0 0 1 3 (81716356491152) false).map Grid.toRows)
private def box237_gram104_left : Option (Grid 12) := box237_gram104_leftRows.map Grid.ofRows
private theorem box237_gram104_left_eq : splitChild? (encodedSigns sides) box237_gram104_run0 0 0 1 3 (81716356491152) false = box237_gram104_left := by decide +kernel

private def box237_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram104_run0 0 0 1 3 (81716356491152) true).map Grid.toRows)
private def box237_gram104_right : Option (Grid 12) := box237_gram104_rightRows.map Grid.ofRows
private theorem box237_gram104_right_eq : splitChild? (encodedSigns sides) box237_gram104_run0 0 0 1 3 (81716356491152) true = box237_gram104_right := by decide +kernel

private def box237_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram104_left.bind (run (encodedSigns sides) 32 0x73a471547082638187317531754043a6819573a471549173708287317531643140317540731043a6819573a47154a7939173a95380537082504187317531643140317540731043a673a4715470828731753164314031731043a673a471547082638187317531643143a6819573a4a7316431759091538053a1434351503173106310))).map Grid.toRows)
private def box237_gram105_run0 : Option (Grid 12) := box237_gram105_run0Rows.map Grid.ofRows
private theorem box237_gram105_run0_eq : (box237_gram104_left.bind (run (encodedSigns sides) 32 0x73a471547082638187317531754043a6819573a471549173708287317531643140317540731043a6819573a47154a7939173a95380537082504187317531643140317540731043a673a4715470828731753164314031731043a673a471547082638187317531643143a6819573a4a7316431759091538053a1434351503173106310)) = box237_gram105_run0 := by decide +kernel

private def box237_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram105_run0.bind (run (encodedSigns sides) 32 0x73a471547082638187317531754043a6819573a471549173708287317531643140317540731043a6819573a47154a7939173a9538053708250418731753164314031))).map Grid.toRows)
private def box237_gram105_run32 : Option (Grid 12) := box237_gram105_run32Rows.map Grid.ofRows
private theorem box237_gram105_run32_eq : (box237_gram105_run0.bind (run (encodedSigns sides) 32 0x73a471547082638187317531754043a6819573a471549173708287317531643140317540731043a6819573a47154a7939173a9538053708250418731753164314031)) = box237_gram105_run32 := by decide +kernel

private def box237_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram105_run32.bind (run (encodedSigns sides) 1 0x73a4))).map Grid.toRows)
private def box237_gram105_run64 : Option (Grid 12) := box237_gram105_run64Rows.map Grid.ofRows
private theorem box237_gram105_run64_eq : (box237_gram105_run32.bind (run (encodedSigns sides) 1 0x73a4)) = box237_gram105_run64 := by decide +kernel

private theorem box237_gram105_run : box237_gram104_left.bind (run (encodedSigns sides) 65 0x73a471547082638187317531754043a6819573a471549173708287317531643140317540731043a6819573a47154a7939173a95380537082504187317531643140317540731043a673a4715470828731753164314031731043a673a471547082638187317531643143a6819573a4a7316431759091538053a1434351503173106310) = box237_gram105_run64 :=
  run_from_eq (encodedSigns sides) 32 33 0x73a471547082638187317531754043a6819573a471549173708287317531643140317540731043a6819573a47154a7939173a95380537082504187317531643140317540731043a673a4715470828731753164314031731043a673a471547082638187317531643143a6819573a4a7316431759091538053a1434351503173106310 box237_gram105_run0_eq (run_from_eq (encodedSigns sides) 32 1 0x73a471547082638187317531754043a6819573a471549173708287317531643140317540731043a6819573a47154a7939173a9538053708250418731753164314031 box237_gram105_run32_eq (box237_gram105_run64_eq))

private def box237_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram105_run64 0 0 3 5 (-87202746691982) false).map Grid.toRows)
private def box237_gram105_left : Option (Grid 12) := box237_gram105_leftRows.map Grid.ofRows
private theorem box237_gram105_left_eq : splitChild? (encodedSigns sides) box237_gram105_run64 0 0 3 5 (-87202746691982) false = box237_gram105_left := by decide +kernel

private def box237_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram105_run64 0 0 3 5 (-87202746691982) true).map Grid.toRows)
private def box237_gram105_right : Option (Grid 12) := box237_gram105_rightRows.map Grid.ofRows
private theorem box237_gram105_right_eq : splitChild? (encodedSigns sides) box237_gram105_run64 0 0 3 5 (-87202746691982) true = box237_gram105_right := by decide +kernel

private def box237_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram105_left.bind (run (encodedSigns sides) 32 0x31a771a4a174715475a3a793a173a9539750754071307310a18673a4a5747154a893a793a14370828672759043a6879390839853805376316431503175407310))).map Grid.toRows)
private def box237_gram106_run0 : Option (Grid 12) := box237_gram106_run0Rows.map Grid.ofRows
private theorem box237_gram106_run0_eq : (box237_gram105_left.bind (run (encodedSigns sides) 32 0x31a771a4a174715475a3a793a173a9539750754071307310a18673a4a5747154a893a793a14370828672759043a6879390839853805376316431503175407310)) = box237_gram106_run0 := by decide +kernel

private theorem box237_gram106_run : box237_gram105_left.bind (run (encodedSigns sides) 32 0x31a771a4a174715475a3a793a173a9539750754071307310a18673a4a5747154a893a793a14370828672759043a6879390839853805376316431503175407310) = box237_gram106_run0 :=
  box237_gram106_run0_eq

def box237_gram106 : Tree 12 := .close 32 0x31a771a4a174715475a3a793a173a9539750754071307310a18673a4a5747154a893a793a14370828672759043a6879390839853805376316431503175407310
private theorem box237_gram106_checked : box237_gram106.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram105_left = true :=
  Tree.checkToFrom_close_eq box237_gram106_run (by decide +kernel)

private def box237_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram105_right.bind (run (encodedSigns sides) 21 0x1074715470544073708275418731754071307310819573a4715498539153805370824351873175315031))).map Grid.toRows)
private def box237_gram107_run0 : Option (Grid 12) := box237_gram107_run0Rows.map Grid.ofRows
private theorem box237_gram107_run0_eq : (box237_gram105_right.bind (run (encodedSigns sides) 21 0x1074715470544073708275418731754071307310819573a4715498539153805370824351873175315031)) = box237_gram107_run0 := by decide +kernel

private theorem box237_gram107_run : box237_gram105_right.bind (run (encodedSigns sides) 21 0x1074715470544073708275418731754071307310819573a4715498539153805370824351873175315031) = box237_gram107_run0 :=
  box237_gram107_run0_eq

def box237_gram107 : Tree 12 := .close 21 0x1074715470544073708275418731754071307310819573a4715498539153805370824351873175315031
private theorem box237_gram107_checked : box237_gram107.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram105_right = true :=
  Tree.checkToFrom_close_eq box237_gram107_run (by decide +kernel)

def box237_gram105 : Tree 12 := .split 65 0x73a471547082638187317531754043a6819573a471549173708287317531643140317540731043a6819573a47154a7939173a95380537082504187317531643140317540731043a673a4715470828731753164314031731043a673a471547082638187317531643143a6819573a4a7316431759091538053a1434351503173106310 3 5 (-87202746691982) box237_gram106 box237_gram107
private theorem box237_gram105_checked : box237_gram105.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram104_left = true :=
  Tree.checkToFrom_split_eq box237_gram105_run box237_gram105_left_eq box237_gram105_right_eq box237_gram106_checked box237_gram107_checked

private def box237_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram104_right.bind (run (encodedSigns sides) 32 0xa5747154a793a95370627631759075407310a5747154a793a95370627631759075407310a57471547062a731763175907540731073a47154a14370627631759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a673a4719470627631643160314031a7509450731043a67154a04370826381873164314031759073a4908391538153805363814351a7315031a13073106310))).map Grid.toRows)
private def box237_gram108_run0 : Option (Grid 12) := box237_gram108_run0Rows.map Grid.ofRows
private theorem box237_gram108_run0_eq : (box237_gram104_right.bind (run (encodedSigns sides) 32 0xa5747154a793a95370627631759075407310a5747154a793a95370627631759075407310a57471547062a731763175907540731073a47154a14370627631759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a673a4719470627631643160314031a7509450731043a67154a04370826381873164314031759073a4908391538153805363814351a7315031a13073106310)) = box237_gram108_run0 := by decide +kernel

private def box237_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram108_run0.bind (run (encodedSigns sides) 32 0xa5747154a793a95370627631759075407310a5747154a793a95370627631759075407310a57471547062a731763175907540731073a47154a14370627631759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a471547062763164314031759075407310))).map Grid.toRows)
private def box237_gram108_run32 : Option (Grid 12) := box237_gram108_run32Rows.map Grid.ofRows
private theorem box237_gram108_run32_eq : (box237_gram108_run0.bind (run (encodedSigns sides) 32 0xa5747154a793a95370627631759075407310a5747154a793a95370627631759075407310a57471547062a731763175907540731073a47154a14370627631759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a471547062763164314031759075407310)) = box237_gram108_run32 := by decide +kernel

private def box237_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram108_run32.bind (run (encodedSigns sides) 32 0xa5747154a793a95370627631759075407310a5747154a793a95370627631759075407310a57471547062a731763175907540731073a47154a14370627631759075407310715470627631403175907540731043a673a47154))).map Grid.toRows)
private def box237_gram108_run64 : Option (Grid 12) := box237_gram108_run64Rows.map Grid.ofRows
private theorem box237_gram108_run64_eq : (box237_gram108_run32.bind (run (encodedSigns sides) 32 0xa5747154a793a95370627631759075407310a5747154a793a95370627631759075407310a57471547062a731763175907540731073a47154a14370627631759075407310715470627631403175907540731043a673a47154)) = box237_gram108_run64 := by decide +kernel

private def box237_gram108_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram108_run64.bind (run (encodedSigns sides) 12 0xa5747154a793a95370627631759075407310a5747154a793))).map Grid.toRows)
private def box237_gram108_run96 : Option (Grid 12) := box237_gram108_run96Rows.map Grid.ofRows
private theorem box237_gram108_run96_eq : (box237_gram108_run64.bind (run (encodedSigns sides) 12 0xa5747154a793a95370627631759075407310a5747154a793)) = box237_gram108_run96 := by decide +kernel

private theorem box237_gram108_run : box237_gram104_right.bind (run (encodedSigns sides) 108 0xa5747154a793a95370627631759075407310a5747154a793a95370627631759075407310a57471547062a731763175907540731073a47154a14370627631759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a673a4719470627631643160314031a7509450731043a67154a04370826381873164314031759073a4908391538153805363814351a7315031a13073106310) = box237_gram108_run96 :=
  run_from_eq (encodedSigns sides) 32 76 0xa5747154a793a95370627631759075407310a5747154a793a95370627631759075407310a57471547062a731763175907540731073a47154a14370627631759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a673a4719470627631643160314031a7509450731043a67154a04370826381873164314031759073a4908391538153805363814351a7315031a13073106310 box237_gram108_run0_eq (run_from_eq (encodedSigns sides) 32 44 0xa5747154a793a95370627631759075407310a5747154a793a95370627631759075407310a57471547062a731763175907540731073a47154a14370627631759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a471547062763164314031759075407310 box237_gram108_run32_eq (run_from_eq (encodedSigns sides) 32 12 0xa5747154a793a95370627631759075407310a5747154a793a95370627631759075407310a57471547062a731763175907540731073a47154a14370627631759075407310715470627631403175907540731043a673a47154 box237_gram108_run64_eq (box237_gram108_run96_eq)))

private def box237_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram108_run96 0 0 3 5 (-87202746691982) false).map Grid.toRows)
private def box237_gram108_left : Option (Grid 12) := box237_gram108_leftRows.map Grid.ofRows
private theorem box237_gram108_left_eq : splitChild? (encodedSigns sides) box237_gram108_run96 0 0 3 5 (-87202746691982) false = box237_gram108_left := by decide +kernel

private def box237_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram108_run96 0 0 3 5 (-87202746691982) true).map Grid.toRows)
private def box237_gram108_right : Option (Grid 12) := box237_gram108_rightRows.map Grid.ofRows
private theorem box237_gram108_right_eq : splitChild? (encodedSigns sides) box237_gram108_run96 0 0 3 5 (-87202746691982) true = box237_gram108_right := by decide +kernel

private def box237_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram108_left.bind (run (encodedSigns sides) 32 0xa9b797a3a793a973a9539750754073104097a5747154a793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310))).map Grid.toRows)
private def box237_gram109_run0 : Option (Grid 12) := box237_gram109_run0Rows.map Grid.ofRows
private theorem box237_gram109_run0_eq : (box237_gram108_left.bind (run (encodedSigns sides) 32 0xa9b797a3a793a973a9539750754073104097a5747154a793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310)) = box237_gram109_run0 := by decide +kernel

private def box237_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram109_run0.bind (run (encodedSigns sides) 3 0xa9b797a3a793))).map Grid.toRows)
private def box237_gram109_run32 : Option (Grid 12) := box237_gram109_run32Rows.map Grid.ofRows
private theorem box237_gram109_run32_eq : (box237_gram109_run0.bind (run (encodedSigns sides) 3 0xa9b797a3a793)) = box237_gram109_run32 := by decide +kernel

private theorem box237_gram109_run : box237_gram108_left.bind (run (encodedSigns sides) 35 0xa9b797a3a793a973a9539750754073104097a5747154a793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310) = box237_gram109_run32 :=
  run_from_eq (encodedSigns sides) 32 3 0xa9b797a3a793a973a9539750754073104097a5747154a793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310 box237_gram109_run0_eq (box237_gram109_run32_eq)

def box237_gram109 : Tree 12 := .close 35 0xa9b797a3a793a973a9539750754073104097a5747154a793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310
private theorem box237_gram109_checked : box237_gram109.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram108_left = true :=
  Tree.checkToFrom_close_eq box237_gram109_run (by decide +kernel)

private def box237_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram108_right.bind (run (encodedSigns sides) 18 0x704170313170713071544073708287317590731073a47154908381538053435150317590))).map Grid.toRows)
private def box237_gram110_run0 : Option (Grid 12) := box237_gram110_run0Rows.map Grid.ofRows
private theorem box237_gram110_run0_eq : (box237_gram108_right.bind (run (encodedSigns sides) 18 0x704170313170713071544073708287317590731073a47154908381538053435150317590)) = box237_gram110_run0 := by decide +kernel

private theorem box237_gram110_run : box237_gram108_right.bind (run (encodedSigns sides) 18 0x704170313170713071544073708287317590731073a47154908381538053435150317590) = box237_gram110_run0 :=
  box237_gram110_run0_eq

def box237_gram110 : Tree 12 := .close 18 0x704170313170713071544073708287317590731073a47154908381538053435150317590
private theorem box237_gram110_checked : box237_gram110.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram108_right = true :=
  Tree.checkToFrom_close_eq box237_gram110_run (by decide +kernel)

def box237_gram108 : Tree 12 := .split 108 0xa5747154a793a95370627631759075407310a5747154a793a95370627631759075407310a57471547062a731763175907540731073a47154a14370627631759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a673a4719470627631643160314031a7509450731043a67154a04370826381873164314031759073a4908391538153805363814351a7315031a13073106310 3 5 (-87202746691982) box237_gram109 box237_gram110
private theorem box237_gram108_checked : box237_gram108.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram104_right = true :=
  Tree.checkToFrom_split_eq box237_gram108_run box237_gram108_left_eq box237_gram108_right_eq box237_gram109_checked box237_gram110_checked

def box237_gram104 : Tree 12 := .split 6 0x81959153918398538153a053 1 3 (81716356491152) box237_gram105 box237_gram108
private theorem box237_gram104_checked : box237_gram104.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram103_left = true :=
  Tree.checkToFrom_split_eq box237_gram104_run box237_gram104_left_eq box237_gram104_right_eq box237_gram105_checked box237_gram108_checked

private def box237_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram103_right.bind (run (encodedSigns sides) 20 0x43a6643143a673a46381a731643143a673a464317590a75073949183908398538153a05380534351))).map Grid.toRows)
private def box237_gram111_run0 : Option (Grid 12) := box237_gram111_run0Rows.map Grid.ofRows
private theorem box237_gram111_run0_eq : (box237_gram103_right.bind (run (encodedSigns sides) 20 0x43a6643143a673a46381a731643143a673a464317590a75073949183908398538153a05380534351)) = box237_gram111_run0 := by decide +kernel

private theorem box237_gram111_run : box237_gram103_right.bind (run (encodedSigns sides) 20 0x43a6643143a673a46381a731643143a673a464317590a75073949183908398538153a05380534351) = box237_gram111_run0 :=
  box237_gram111_run0_eq

private def box237_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram111_run0 0 0 1 3 (81716356491152) false).map Grid.toRows)
private def box237_gram111_left : Option (Grid 12) := box237_gram111_leftRows.map Grid.ofRows
private theorem box237_gram111_left_eq : splitChild? (encodedSigns sides) box237_gram111_run0 0 0 1 3 (81716356491152) false = box237_gram111_left := by decide +kernel

private def box237_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram111_run0 0 0 1 3 (81716356491152) true).map Grid.toRows)
private def box237_gram111_right : Option (Grid 12) := box237_gram111_rightRows.map Grid.ofRows
private theorem box237_gram111_right_eq : splitChild? (encodedSigns sides) box237_gram111_run0 0 0 1 3 (81716356491152) true = box237_gram111_right := by decide +kernel

private def box237_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram111_left.bind (run (encodedSigns sides) 21 0xa9b69683a953a643a5438672534187317631643143a6819573a463a47394715491534351753164316310))).map Grid.toRows)
private def box237_gram112_run0 : Option (Grid 12) := box237_gram112_run0Rows.map Grid.ofRows
private theorem box237_gram112_run0_eq : (box237_gram111_left.bind (run (encodedSigns sides) 21 0xa9b69683a953a643a5438672534187317631643143a6819573a463a47394715491534351753164316310)) = box237_gram112_run0 := by decide +kernel

private theorem box237_gram112_run : box237_gram111_left.bind (run (encodedSigns sides) 21 0xa9b69683a953a643a5438672534187317631643143a6819573a463a47394715491534351753164316310) = box237_gram112_run0 :=
  box237_gram112_run0_eq

def box237_gram112 : Tree 12 := .close 21 0xa9b69683a953a643a5438672534187317631643143a6819573a463a47394715491534351753164316310
private theorem box237_gram112_checked : box237_gram112.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram111_left = true :=
  Tree.checkToFrom_close_eq box237_gram112_run (by decide +kernel)

private def box237_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram111_right.bind (run (encodedSigns sides) 27 0x704170314031713043a673a471547082873175316431759043a6819573a47394715490839153805363814351a7317531643150316310))).map Grid.toRows)
private def box237_gram113_run0 : Option (Grid 12) := box237_gram113_run0Rows.map Grid.ofRows
private theorem box237_gram113_run0_eq : (box237_gram111_right.bind (run (encodedSigns sides) 27 0x704170314031713043a673a471547082873175316431759043a6819573a47394715490839153805363814351a7317531643150316310)) = box237_gram113_run0 := by decide +kernel

private theorem box237_gram113_run : box237_gram111_right.bind (run (encodedSigns sides) 27 0x704170314031713043a673a471547082873175316431759043a6819573a47394715490839153805363814351a7317531643150316310) = box237_gram113_run0 :=
  box237_gram113_run0_eq

def box237_gram113 : Tree 12 := .close 27 0x704170314031713043a673a471547082873175316431759043a6819573a47394715490839153805363814351a7317531643150316310
private theorem box237_gram113_checked : box237_gram113.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram111_right = true :=
  Tree.checkToFrom_close_eq box237_gram113_run (by decide +kernel)

def box237_gram111 : Tree 12 := .split 20 0x43a6643143a673a46381a731643143a673a464317590a75073949183908398538153a05380534351 1 3 (81716356491152) box237_gram112 box237_gram113
private theorem box237_gram111_checked : box237_gram111.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram103_right = true :=
  Tree.checkToFrom_split_eq box237_gram111_run box237_gram111_left_eq box237_gram111_right_eq box237_gram112_checked box237_gram113_checked

def box237_gram103 : Tree 12 := .split 7 0x6310a98560838053631080955031 3 5 (-81938783155710) box237_gram104 box237_gram111
private theorem box237_gram103_checked : box237_gram103.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram102_left = true :=
  Tree.checkToFrom_split_eq box237_gram103_run box237_gram103_left_eq box237_gram103_right_eq box237_gram104_checked box237_gram111_checked

private def box237_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram102_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1638163653163108095a985602121307310))).map Grid.toRows)
private def box237_gram114_run0 : Option (Grid 12) := box237_gram114_run0Rows.map Grid.ofRows
private theorem box237_gram114_run0_eq : (box237_gram102_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1638163653163108095a985602121307310)) = box237_gram114_run0 := by decide +kernel

private theorem box237_gram114_run : box237_gram102_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1638163653163108095a985602121307310) = box237_gram114_run0 :=
  box237_gram114_run0_eq

private def box237_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram114_run0 0 0 3 5 (-81938783155710) false).map Grid.toRows)
private def box237_gram114_left : Option (Grid 12) := box237_gram114_leftRows.map Grid.ofRows
private theorem box237_gram114_left_eq : splitChild? (encodedSigns sides) box237_gram114_run0 0 0 3 5 (-81938783155710) false = box237_gram114_left := by decide +kernel

private def box237_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram114_run0 0 0 3 5 (-81938783155710) true).map Grid.toRows)
private def box237_gram114_right : Option (Grid 12) := box237_gram114_rightRows.map Grid.ofRows
private theorem box237_gram114_right_eq : splitChild? (encodedSigns sides) box237_gram114_run0 0 0 3 5 (-81938783155710) true = box237_gram114_right := by decide +kernel

private def box237_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram114_left.bind (run (encodedSigns sides) 8 0x759065a873a4a893a9539853a1534351))).map Grid.toRows)
private def box237_gram115_run0 : Option (Grid 12) := box237_gram115_run0Rows.map Grid.ofRows
private theorem box237_gram115_run0_eq : (box237_gram114_left.bind (run (encodedSigns sides) 8 0x759065a873a4a893a9539853a1534351)) = box237_gram115_run0 := by decide +kernel

private theorem box237_gram115_run : box237_gram114_left.bind (run (encodedSigns sides) 8 0x759065a873a4a893a9539853a1534351) = box237_gram115_run0 :=
  box237_gram115_run0_eq

private def box237_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram115_run0 0 0 1 3 (102683239970416) false).map Grid.toRows)
private def box237_gram115_left : Option (Grid 12) := box237_gram115_leftRows.map Grid.ofRows
private theorem box237_gram115_left_eq : splitChild? (encodedSigns sides) box237_gram115_run0 0 0 1 3 (102683239970416) false = box237_gram115_left := by decide +kernel

private def box237_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram115_run0 0 0 1 3 (102683239970416) true).map Grid.toRows)
private def box237_gram115_right : Option (Grid 12) := box237_gram115_rightRows.map Grid.ofRows
private theorem box237_gram115_right_eq : splitChild? (encodedSigns sides) box237_gram115_run0 0 0 1 3 (102683239970416) true = box237_gram115_right := by decide +kernel

private def box237_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram115_left.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310715465837062763175907540731071547062638150617631403175907540a18673a465839083816380537643506164514351a73186316531603140316310))).map Grid.toRows)
private def box237_gram116_run0 : Option (Grid 12) := box237_gram116_run0Rows.map Grid.ofRows
private theorem box237_gram116_run0_eq : (box237_gram115_left.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310715465837062763175907540731071547062638150617631403175907540a18673a465839083816380537643506164514351a73186316531603140316310)) = box237_gram116_run0 := by decide +kernel

private def box237_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram116_run0.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a7317631759094507540))).map Grid.toRows)
private def box237_gram116_run32 : Option (Grid 12) := box237_gram116_run32Rows.map Grid.ofRows
private theorem box237_gram116_run32_eq : (box237_gram116_run0.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a7317631759094507540)) = box237_gram116_run32 := by decide +kernel

private def box237_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram116_run32.bind (run (encodedSigns sides) 9 0xa754a793a593a973a9539753759075407310))).map Grid.toRows)
private def box237_gram116_run64 : Option (Grid 12) := box237_gram116_run64Rows.map Grid.ofRows
private theorem box237_gram116_run64_eq : (box237_gram116_run32.bind (run (encodedSigns sides) 9 0xa754a793a593a973a9539753759075407310)) = box237_gram116_run64 := by decide +kernel

private theorem box237_gram116_run : box237_gram115_left.bind (run (encodedSigns sides) 73 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310715465837062763175907540731071547062638150617631403175907540a18673a465839083816380537643506164514351a73186316531603140316310) = box237_gram116_run64 :=
  run_from_eq (encodedSigns sides) 32 41 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310715465837062763175907540731071547062638150617631403175907540a18673a465839083816380537643506164514351a73186316531603140316310 box237_gram116_run0_eq (run_from_eq (encodedSigns sides) 32 9 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a7317631759094507540 box237_gram116_run32_eq (box237_gram116_run64_eq))

def box237_gram116 : Tree 12 := .close 73 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a73176317590945075407310715465837062763175907540731071547062638150617631403175907540a18673a465839083816380537643506164514351a73186316531603140316310
private theorem box237_gram116_checked : box237_gram116.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram115_left = true :=
  Tree.checkToFrom_close_eq box237_gram116_run (by decide +kernel)

private def box237_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram115_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box237_gram117_run0 : Option (Grid 12) := box237_gram117_run0Rows.map Grid.ofRows
private theorem box237_gram117_run0_eq : (box237_gram115_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box237_gram117_run0 := by decide +kernel

private theorem box237_gram117_run : box237_gram115_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box237_gram117_run0 :=
  box237_gram117_run0_eq

def box237_gram117 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box237_gram117_checked : box237_gram117.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram115_right = true :=
  Tree.checkToFrom_close_eq box237_gram117_run (by decide +kernel)

def box237_gram115 : Tree 12 := .split 8 0x759065a873a4a893a9539853a1534351 1 3 (102683239970416) box237_gram116 box237_gram117
private theorem box237_gram115_checked : box237_gram115.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram114_left = true :=
  Tree.checkToFrom_split_eq box237_gram115_run box237_gram115_left_eq box237_gram115_right_eq box237_gram116_checked box237_gram117_checked

private def box237_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram114_right.bind (run (encodedSigns sides) 5 0x43a6a053645175906583))).map Grid.toRows)
private def box237_gram118_run0 : Option (Grid 12) := box237_gram118_run0Rows.map Grid.ofRows
private theorem box237_gram118_run0_eq : (box237_gram114_right.bind (run (encodedSigns sides) 5 0x43a6a053645175906583)) = box237_gram118_run0 := by decide +kernel

private theorem box237_gram118_run : box237_gram114_right.bind (run (encodedSigns sides) 5 0x43a6a053645175906583) = box237_gram118_run0 :=
  box237_gram118_run0_eq

private def box237_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram118_run0 0 0 1 3 (102683239970416) false).map Grid.toRows)
private def box237_gram118_left : Option (Grid 12) := box237_gram118_leftRows.map Grid.ofRows
private theorem box237_gram118_left_eq : splitChild? (encodedSigns sides) box237_gram118_run0 0 0 1 3 (102683239970416) false = box237_gram118_left := by decide +kernel

private def box237_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram118_run0 0 0 1 3 (102683239970416) true).map Grid.toRows)
private def box237_gram118_right : Option (Grid 12) := box237_gram118_rightRows.map Grid.ofRows
private theorem box237_gram118_right_eq : splitChild? (encodedSigns sides) box237_gram118_run0 0 0 1 3 (102683239970416) true = box237_gram118_right := by decide +kernel

private def box237_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram118_left.bind (run (encodedSigns sides) 32 0x31a4a1747154a793a173a953734175907130731043a673a4a56471547062763164317590a7507350754043a673a471a4a16370626381763164314031a750754043a673a4a5646583908381538053a0436451435165316031503140316310))).map Grid.toRows)
private def box237_gram119_run0 : Option (Grid 12) := box237_gram119_run0Rows.map Grid.ofRows
private theorem box237_gram119_run0_eq : (box237_gram118_left.bind (run (encodedSigns sides) 32 0x31a4a1747154a793a173a953734175907130731043a673a4a56471547062763164317590a7507350754043a673a471a4a16370626381763164314031a750754043a673a4a5646583908381538053a0436451435165316031503140316310)) = box237_gram119_run0 := by decide +kernel

private def box237_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram119_run0.bind (run (encodedSigns sides) 15 0x31a4a1747154a793a173a953734175907130731043a673a4a56471547062))).map Grid.toRows)
private def box237_gram119_run32 : Option (Grid 12) := box237_gram119_run32Rows.map Grid.ofRows
private theorem box237_gram119_run32_eq : (box237_gram119_run0.bind (run (encodedSigns sides) 15 0x31a4a1747154a793a173a953734175907130731043a673a4a56471547062)) = box237_gram119_run32 := by decide +kernel

private theorem box237_gram119_run : box237_gram118_left.bind (run (encodedSigns sides) 47 0x31a4a1747154a793a173a953734175907130731043a673a4a56471547062763164317590a7507350754043a673a471a4a16370626381763164314031a750754043a673a4a5646583908381538053a0436451435165316031503140316310) = box237_gram119_run32 :=
  run_from_eq (encodedSigns sides) 32 15 0x31a4a1747154a793a173a953734175907130731043a673a4a56471547062763164317590a7507350754043a673a471a4a16370626381763164314031a750754043a673a4a5646583908381538053a0436451435165316031503140316310 box237_gram119_run0_eq (box237_gram119_run32_eq)

def box237_gram119 : Tree 12 := .close 47 0x31a4a1747154a793a173a953734175907130731043a673a4a56471547062763164317590a7507350754043a673a471a4a16370626381763164314031a750754043a673a4a5646583908381538053a0436451435165316031503140316310
private theorem box237_gram119_checked : box237_gram119.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram118_left = true :=
  Tree.checkToFrom_close_eq box237_gram119_run (by decide +kernel)

private def box237_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram118_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box237_gram120_run0 : Option (Grid 12) := box237_gram120_run0Rows.map Grid.ofRows
private theorem box237_gram120_run0_eq : (box237_gram118_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box237_gram120_run0 := by decide +kernel

private theorem box237_gram120_run : box237_gram118_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box237_gram120_run0 :=
  box237_gram120_run0_eq

def box237_gram120 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box237_gram120_checked : box237_gram120.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram118_right = true :=
  Tree.checkToFrom_close_eq box237_gram120_run (by decide +kernel)

def box237_gram118 : Tree 12 := .split 5 0x43a6a053645175906583 1 3 (102683239970416) box237_gram119 box237_gram120
private theorem box237_gram118_checked : box237_gram118.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram114_right = true :=
  Tree.checkToFrom_split_eq box237_gram118_run box237_gram118_left_eq box237_gram118_right_eq box237_gram119_checked box237_gram120_checked

def box237_gram114 : Tree 12 := .split 12 0x43a66381a731a1638163653163108095a985602121307310 3 5 (-81938783155710) box237_gram115 box237_gram118
private theorem box237_gram114_checked : box237_gram114.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram102_right = true :=
  Tree.checkToFrom_split_eq box237_gram114_run box237_gram114_left_eq box237_gram114_right_eq box237_gram115_checked box237_gram118_checked

def box237_gram102 : Tree 12 := .split 1 0x9853 1 3 (92199798230784) box237_gram103 box237_gram114
theorem box237_gram102_checked : box237_gram102.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram88_right = true :=
  Tree.checkToFrom_split_eq box237_gram102_run box237_gram102_left_eq box237_gram102_right_eq box237_gram103_checked box237_gram114_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
