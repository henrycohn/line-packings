module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box238.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box238.Bounds

/-! # Motion replay on coherence interval 238
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box238_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram90_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box238_gram104_run0 : Option (Grid 12) := box238_gram104_run0Rows.map Grid.ofRows
private theorem box238_gram104_run0_eq : (box238_gram90_right.bind (run (encodedSigns sides) 1 0x9853)) = box238_gram104_run0 := by decide +kernel

private theorem box238_gram104_run : box238_gram90_right.bind (run (encodedSigns sides) 1 0x9853) = box238_gram104_run0 :=
  box238_gram104_run0_eq

private def box238_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram104_run0 0 0 1 3 (92219965661979) false).map Grid.toRows)
private def box238_gram104_left : Option (Grid 12) := box238_gram104_leftRows.map Grid.ofRows
private theorem box238_gram104_left_eq : splitChild? (encodedSigns sides) box238_gram104_run0 0 0 1 3 (92219965661979) false = box238_gram104_left := by decide +kernel

private def box238_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram104_run0 0 0 1 3 (92219965661979) true).map Grid.toRows)
private def box238_gram104_right : Option (Grid 12) := box238_gram104_rightRows.map Grid.ofRows
private theorem box238_gram104_right_eq : splitChild? (encodedSigns sides) box238_gram104_run0 0 0 1 3 (92219965661979) true = box238_gram104_right := by decide +kernel

private def box238_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram104_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031))).map Grid.toRows)
private def box238_gram105_run0 : Option (Grid 12) := box238_gram105_run0Rows.map Grid.ofRows
private theorem box238_gram105_run0_eq : (box238_gram104_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031)) = box238_gram105_run0 := by decide +kernel

private theorem box238_gram105_run : box238_gram104_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031) = box238_gram105_run0 :=
  box238_gram105_run0_eq

private def box238_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram105_run0 0 0 3 5 (-81947875796328) false).map Grid.toRows)
private def box238_gram105_left : Option (Grid 12) := box238_gram105_leftRows.map Grid.ofRows
private theorem box238_gram105_left_eq : splitChild? (encodedSigns sides) box238_gram105_run0 0 0 3 5 (-81947875796328) false = box238_gram105_left := by decide +kernel

private def box238_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram105_run0 0 0 3 5 (-81947875796328) true).map Grid.toRows)
private def box238_gram105_right : Option (Grid 12) := box238_gram105_rightRows.map Grid.ofRows
private theorem box238_gram105_right_eq : splitChild? (encodedSigns sides) box238_gram105_run0 0 0 3 5 (-81947875796328) true = box238_gram105_right := by decide +kernel

private def box238_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram105_left.bind (run (encodedSigns sides) 3 0x918398538153))).map Grid.toRows)
private def box238_gram106_run0 : Option (Grid 12) := box238_gram106_run0Rows.map Grid.ofRows
private theorem box238_gram106_run0_eq : (box238_gram105_left.bind (run (encodedSigns sides) 3 0x918398538153)) = box238_gram106_run0 := by decide +kernel

private theorem box238_gram106_run : box238_gram105_left.bind (run (encodedSigns sides) 3 0x918398538153) = box238_gram106_run0 :=
  box238_gram106_run0_eq

private def box238_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram106_run0 0 0 1 3 (81744339410283) false).map Grid.toRows)
private def box238_gram106_left : Option (Grid 12) := box238_gram106_leftRows.map Grid.ofRows
private theorem box238_gram106_left_eq : splitChild? (encodedSigns sides) box238_gram106_run0 0 0 1 3 (81744339410283) false = box238_gram106_left := by decide +kernel

private def box238_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram106_run0 0 0 1 3 (81744339410283) true).map Grid.toRows)
private def box238_gram106_right : Option (Grid 12) := box238_gram106_rightRows.map Grid.ofRows
private theorem box238_gram106_right_eq : splitChild? (encodedSigns sides) box238_gram106_run0 0 0 1 3 (81744339410283) true = box238_gram106_right := by decide +kernel

private def box238_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram106_left.bind (run (encodedSigns sides) 32 0xb3a943a6b3a58195a5747154a7939173a95370826381873175316431403175407310819573a4a5747154a7939173a95370826381873175317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a6819573a471549173708287317531643140317540731043a673a4715470826381873175316431403143a6819573a463816431a75043a66431a03175907394915381538053a143435150316310))).map Grid.toRows)
private def box238_gram107_run0 : Option (Grid 12) := box238_gram107_run0Rows.map Grid.ofRows
private theorem box238_gram107_run0_eq : (box238_gram106_left.bind (run (encodedSigns sides) 32 0xb3a943a6b3a58195a5747154a7939173a95370826381873175316431403175407310819573a4a5747154a7939173a95370826381873175317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a6819573a471549173708287317531643140317540731043a673a4715470826381873175316431403143a6819573a463816431a75043a66431a03175907394915381538053a143435150316310)) = box238_gram107_run0 := by decide +kernel

private def box238_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram107_run0.bind (run (encodedSigns sides) 32 0xb3a943a6b3a58195a5747154a7939173a95370826381873175316431403175407310819573a4a5747154a7939173a95370826381873175317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a6819573a47154917370828731))).map Grid.toRows)
private def box238_gram107_run32 : Option (Grid 12) := box238_gram107_run32Rows.map Grid.ofRows
private theorem box238_gram107_run32_eq : (box238_gram107_run0.bind (run (encodedSigns sides) 32 0xb3a943a6b3a58195a5747154a7939173a95370826381873175316431403175407310819573a4a5747154a7939173a95370826381873175317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a6819573a47154917370828731)) = box238_gram107_run32 := by decide +kernel

private def box238_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram107_run32.bind (run (encodedSigns sides) 20 0xb3a943a6b3a58195a5747154a7939173a95370826381873175316431403175407310819573a4a574))).map Grid.toRows)
private def box238_gram107_run64 : Option (Grid 12) := box238_gram107_run64Rows.map Grid.ofRows
private theorem box238_gram107_run64_eq : (box238_gram107_run32.bind (run (encodedSigns sides) 20 0xb3a943a6b3a58195a5747154a7939173a95370826381873175316431403175407310819573a4a574)) = box238_gram107_run64 := by decide +kernel

private theorem box238_gram107_run : box238_gram106_left.bind (run (encodedSigns sides) 84 0xb3a943a6b3a58195a5747154a7939173a95370826381873175316431403175407310819573a4a5747154a7939173a95370826381873175317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a6819573a471549173708287317531643140317540731043a673a4715470826381873175316431403143a6819573a463816431a75043a66431a03175907394915381538053a143435150316310) = box238_gram107_run64 :=
  run_from_eq (encodedSigns sides) 32 52 0xb3a943a6b3a58195a5747154a7939173a95370826381873175316431403175407310819573a4a5747154a7939173a95370826381873175317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a6819573a471549173708287317531643140317540731043a673a4715470826381873175316431403143a6819573a463816431a75043a66431a03175907394915381538053a143435150316310 box238_gram107_run0_eq (run_from_eq (encodedSigns sides) 32 20 0xb3a943a6b3a58195a5747154a7939173a95370826381873175316431403175407310819573a4a5747154a7939173a95370826381873175317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a6819573a47154917370828731 box238_gram107_run32_eq (box238_gram107_run64_eq))

private def box238_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram107_run64 0 0 3 5 (-87206042560780) false).map Grid.toRows)
private def box238_gram107_left : Option (Grid 12) := box238_gram107_leftRows.map Grid.ofRows
private theorem box238_gram107_left_eq : splitChild? (encodedSigns sides) box238_gram107_run64 0 0 3 5 (-87206042560780) false = box238_gram107_left := by decide +kernel

private def box238_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram107_run64 0 0 3 5 (-87206042560780) true).map Grid.toRows)
private def box238_gram107_right : Option (Grid 12) := box238_gram107_rightRows.map Grid.ofRows
private theorem box238_gram107_right_eq : splitChild? (encodedSigns sides) box238_gram107_run64 0 0 3 5 (-87206042560780) true = box238_gram107_right := by decide +kernel

private def box238_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram107_left.bind (run (encodedSigns sides) 32 0x10737143708243717341873131707130731073bab3a943a67154a793a9537082b371873164317590754071307310b1a8b18673a4a5747154a793a95370828672b891638187317631759075407310b8a9b1a843a6b186819573a4a5747154b893a893a7939083a953985391538053a14370828672638187317631753164315031403175407310))).map Grid.toRows)
private def box238_gram108_run0 : Option (Grid 12) := box238_gram108_run0Rows.map Grid.ofRows
private theorem box238_gram108_run0_eq : (box238_gram107_left.bind (run (encodedSigns sides) 32 0x10737143708243717341873131707130731073bab3a943a67154a793a9537082b371873164317590754071307310b1a8b18673a4a5747154a793a95370828672b891638187317631759075407310b8a9b1a843a6b186819573a4a5747154b893a893a7939083a953985391538053a14370828672638187317631753164315031403175407310)) = box238_gram108_run0 := by decide +kernel

private def box238_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram108_run0.bind (run (encodedSigns sides) 32 0x10737143708243717341873131707130731073bab3a943a67154a793a9537082b371873164317590754071307310b1a8b18673a4a5747154a793a95370828672b89163818731))).map Grid.toRows)
private def box238_gram108_run32 : Option (Grid 12) := box238_gram108_run32Rows.map Grid.ofRows
private theorem box238_gram108_run32_eq : (box238_gram108_run0.bind (run (encodedSigns sides) 32 0x10737143708243717341873131707130731073bab3a943a67154a793a9537082b371873164317590754071307310b1a8b18673a4a5747154a793a95370828672b89163818731)) = box238_gram108_run32 := by decide +kernel

private def box238_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram108_run32.bind (run (encodedSigns sides) 3 0x107371437082))).map Grid.toRows)
private def box238_gram108_run64 : Option (Grid 12) := box238_gram108_run64Rows.map Grid.ofRows
private theorem box238_gram108_run64_eq : (box238_gram108_run32.bind (run (encodedSigns sides) 3 0x107371437082)) = box238_gram108_run64 := by decide +kernel

private theorem box238_gram108_run : box238_gram107_left.bind (run (encodedSigns sides) 67 0x10737143708243717341873131707130731073bab3a943a67154a793a9537082b371873164317590754071307310b1a8b18673a4a5747154a793a95370828672b891638187317631759075407310b8a9b1a843a6b186819573a4a5747154b893a893a7939083a953985391538053a14370828672638187317631753164315031403175407310) = box238_gram108_run64 :=
  run_from_eq (encodedSigns sides) 32 35 0x10737143708243717341873131707130731073bab3a943a67154a793a9537082b371873164317590754071307310b1a8b18673a4a5747154a793a95370828672b891638187317631759075407310b8a9b1a843a6b186819573a4a5747154b893a893a7939083a953985391538053a14370828672638187317631753164315031403175407310 box238_gram108_run0_eq (run_from_eq (encodedSigns sides) 32 3 0x10737143708243717341873131707130731073bab3a943a67154a793a9537082b371873164317590754071307310b1a8b18673a4a5747154a793a95370828672b89163818731 box238_gram108_run32_eq (box238_gram108_run64_eq))

def box238_gram108 : Tree 12 := .close 67 0x10737143708243717341873131707130731073bab3a943a67154a793a9537082b371873164317590754071307310b1a8b18673a4a5747154a793a95370828672b891638187317631759075407310b8a9b1a843a6b186819573a4a5747154b893a893a7939083a953985391538053a14370828672638187317631753164315031403175407310
private theorem box238_gram108_checked : box238_gram108.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram107_left = true :=
  Tree.checkToFrom_close_eq box238_gram108_run (by decide +kernel)

private def box238_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram107_right.bind (run (encodedSigns sides) 32 0x50a9a9b6a574a074a79396839083a9539753a053805370828672a68175415041873176317531403171307310819573a463a4a5747154a893a95398539153a14386724351873176317531))).map Grid.toRows)
private def box238_gram109_run0 : Option (Grid 12) := box238_gram109_run0Rows.map Grid.ofRows
private theorem box238_gram109_run0_eq : (box238_gram107_right.bind (run (encodedSigns sides) 32 0x50a9a9b6a574a074a79396839083a9539753a053805370828672a68175415041873176317531403171307310819573a463a4a5747154a893a95398539153a14386724351873176317531)) = box238_gram109_run0 := by decide +kernel

private def box238_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram109_run0.bind (run (encodedSigns sides) 5 0x50a9a9b6a574a074a793))).map Grid.toRows)
private def box238_gram109_run32 : Option (Grid 12) := box238_gram109_run32Rows.map Grid.ofRows
private theorem box238_gram109_run32_eq : (box238_gram109_run0.bind (run (encodedSigns sides) 5 0x50a9a9b6a574a074a793)) = box238_gram109_run32 := by decide +kernel

private theorem box238_gram109_run : box238_gram107_right.bind (run (encodedSigns sides) 37 0x50a9a9b6a574a074a79396839083a9539753a053805370828672a68175415041873176317531403171307310819573a463a4a5747154a893a95398539153a14386724351873176317531) = box238_gram109_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0x50a9a9b6a574a074a79396839083a9539753a053805370828672a68175415041873176317531403171307310819573a463a4a5747154a893a95398539153a14386724351873176317531 box238_gram109_run0_eq (box238_gram109_run32_eq)

def box238_gram109 : Tree 12 := .close 37 0x50a9a9b6a574a074a79396839083a9539753a053805370828672a68175415041873176317531403171307310819573a463a4a5747154a893a95398539153a14386724351873176317531
private theorem box238_gram109_checked : box238_gram109.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram107_right = true :=
  Tree.checkToFrom_close_eq box238_gram109_run (by decide +kernel)

def box238_gram107 : Tree 12 := .split 84 0xb3a943a6b3a58195a5747154a7939173a95370826381873175316431403175407310819573a4a5747154a7939173a95370826381873175317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a6819573a471549173708287317531643140317540731043a673a4715470826381873175316431403143a6819573a463816431a75043a66431a03175907394915381538053a143435150316310 3 5 (-87206042560780) box238_gram108 box238_gram109
private theorem box238_gram107_checked : box238_gram107.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram106_left = true :=
  Tree.checkToFrom_split_eq box238_gram107_run box238_gram107_left_eq box238_gram107_right_eq box238_gram108_checked box238_gram109_checked

private def box238_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram106_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a471547062763175907540731043a67154706276316431403175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a673a47194706276316431a750945043a673a4715463816431603140317590908391538153a053805363814351a731503173106310))).map Grid.toRows)
private def box238_gram110_run0 : Option (Grid 12) := box238_gram110_run0Rows.map Grid.ofRows
private theorem box238_gram110_run0_eq : (box238_gram106_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a471547062763175907540731043a67154706276316431403175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a673a47194706276316431a750945043a673a4715463816431603140317590908391538153a053805363814351a731503173106310)) = box238_gram110_run0 := by decide +kernel

private def box238_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram110_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a471547062763175907540731043a67154706276316431403175907540731071547062763175907540731043a673a4715470627631643175907540))).map Grid.toRows)
private def box238_gram110_run32 : Option (Grid 12) := box238_gram110_run32Rows.map Grid.ofRows
private theorem box238_gram110_run32_eq : (box238_gram110_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a471547062763175907540731043a67154706276316431403175907540731071547062763175907540731043a673a4715470627631643175907540)) = box238_gram110_run32 := by decide +kernel

private def box238_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram110_run32.bind (run (encodedSigns sides) 16 0x7154706276317590754073107154706276317590754073107154706276317590))).map Grid.toRows)
private def box238_gram110_run64 : Option (Grid 12) := box238_gram110_run64Rows.map Grid.ofRows
private theorem box238_gram110_run64_eq : (box238_gram110_run32.bind (run (encodedSigns sides) 16 0x7154706276317590754073107154706276317590754073107154706276317590)) = box238_gram110_run64 := by decide +kernel

private theorem box238_gram110_run : box238_gram106_right.bind (run (encodedSigns sides) 80 0x71547062763175907540731071547062763175907540731071547062763175907540731073a471547062763175907540731043a67154706276316431403175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a673a47194706276316431a750945043a673a4715463816431603140317590908391538153a053805363814351a731503173106310) = box238_gram110_run64 :=
  run_from_eq (encodedSigns sides) 32 48 0x71547062763175907540731071547062763175907540731071547062763175907540731073a471547062763175907540731043a67154706276316431403175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a673a47194706276316431a750945043a673a4715463816431603140317590908391538153a053805363814351a731503173106310 box238_gram110_run0_eq (run_from_eq (encodedSigns sides) 32 16 0x71547062763175907540731071547062763175907540731071547062763175907540731073a471547062763175907540731043a67154706276316431403175907540731071547062763175907540731043a673a4715470627631643175907540 box238_gram110_run32_eq (box238_gram110_run64_eq))

private def box238_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram110_run64 0 0 3 5 (-87206042560780) false).map Grid.toRows)
private def box238_gram110_left : Option (Grid 12) := box238_gram110_leftRows.map Grid.ofRows
private theorem box238_gram110_left_eq : splitChild? (encodedSigns sides) box238_gram110_run64 0 0 3 5 (-87206042560780) false = box238_gram110_left := by decide +kernel

private def box238_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram110_run64 0 0 3 5 (-87206042560780) true).map Grid.toRows)
private def box238_gram110_right : Option (Grid 12) := box238_gram110_rightRows.map Grid.ofRows
private theorem box238_gram110_right_eq : splitChild? (encodedSigns sides) box238_gram110_run64 0 0 3 5 (-87206042560780) true = box238_gram110_right := by decide +kernel

private def box238_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram110_left.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b77154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310))).map Grid.toRows)
private def box238_gram111_run0 : Option (Grid 12) := box238_gram111_run0Rows.map Grid.ofRows
private theorem box238_gram111_run0_eq : (box238_gram110_left.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b77154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310)) = box238_gram111_run0 := by decide +kernel

private def box238_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram111_run0.bind (run (encodedSigns sides) 12 0x7431437031707130731073bab3a9a9b77154a793a9537082))).map Grid.toRows)
private def box238_gram111_run32 : Option (Grid 12) := box238_gram111_run32Rows.map Grid.ofRows
private theorem box238_gram111_run32_eq : (box238_gram111_run0.bind (run (encodedSigns sides) 12 0x7431437031707130731073bab3a9a9b77154a793a9537082)) = box238_gram111_run32 := by decide +kernel

private theorem box238_gram111_run : box238_gram110_left.bind (run (encodedSigns sides) 44 0x7431437031707130731073bab3a9a9b77154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310) = box238_gram111_run32 :=
  run_from_eq (encodedSigns sides) 32 12 0x7431437031707130731073bab3a9a9b77154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310 box238_gram111_run0_eq (box238_gram111_run32_eq)

def box238_gram111 : Tree 12 := .close 44 0x7431437031707130731073bab3a9a9b77154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310
private theorem box238_gram111_checked : box238_gram111.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram110_left = true :=
  Tree.checkToFrom_close_eq box238_gram111_run (by decide +kernel)

private def box238_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram110_right.bind (run (encodedSigns sides) 9 0x7341713073107082873173a4815380534351))).map Grid.toRows)
private def box238_gram112_run0 : Option (Grid 12) := box238_gram112_run0Rows.map Grid.ofRows
private theorem box238_gram112_run0_eq : (box238_gram110_right.bind (run (encodedSigns sides) 9 0x7341713073107082873173a4815380534351)) = box238_gram112_run0 := by decide +kernel

private theorem box238_gram112_run : box238_gram110_right.bind (run (encodedSigns sides) 9 0x7341713073107082873173a4815380534351) = box238_gram112_run0 :=
  box238_gram112_run0_eq

def box238_gram112 : Tree 12 := .close 9 0x7341713073107082873173a4815380534351
private theorem box238_gram112_checked : box238_gram112.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram110_right = true :=
  Tree.checkToFrom_close_eq box238_gram112_run (by decide +kernel)

def box238_gram110 : Tree 12 := .split 80 0x71547062763175907540731071547062763175907540731071547062763175907540731073a471547062763175907540731043a67154706276316431403175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a673a47194706276316431a750945043a673a4715463816431603140317590908391538153a053805363814351a731503173106310 3 5 (-87206042560780) box238_gram111 box238_gram112
private theorem box238_gram110_checked : box238_gram110.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram106_right = true :=
  Tree.checkToFrom_split_eq box238_gram110_run box238_gram110_left_eq box238_gram110_right_eq box238_gram111_checked box238_gram112_checked

def box238_gram106 : Tree 12 := .split 3 0x918398538153 1 3 (81744339410283) box238_gram107 box238_gram110
private theorem box238_gram106_checked : box238_gram106.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram105_left = true :=
  Tree.checkToFrom_split_eq box238_gram106_run box238_gram106_left_eq box238_gram106_right_eq box238_gram107_checked box238_gram110_checked

private def box238_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram105_right.bind (run (encodedSigns sides) 22 0x43a673a4a7316431739443a66381643143a6819573a49153638164317590a7509183908398538153a0534351))).map Grid.toRows)
private def box238_gram113_run0 : Option (Grid 12) := box238_gram113_run0Rows.map Grid.ofRows
private theorem box238_gram113_run0_eq : (box238_gram105_right.bind (run (encodedSigns sides) 22 0x43a673a4a7316431739443a66381643143a6819573a49153638164317590a7509183908398538153a0534351)) = box238_gram113_run0 := by decide +kernel

private theorem box238_gram113_run : box238_gram105_right.bind (run (encodedSigns sides) 22 0x43a673a4a7316431739443a66381643143a6819573a49153638164317590a7509183908398538153a0534351) = box238_gram113_run0 :=
  box238_gram113_run0_eq

private def box238_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram113_run0 0 0 1 3 (81744339410283) false).map Grid.toRows)
private def box238_gram113_left : Option (Grid 12) := box238_gram113_leftRows.map Grid.ofRows
private theorem box238_gram113_left_eq : splitChild? (encodedSigns sides) box238_gram113_run0 0 0 1 3 (81744339410283) false = box238_gram113_left := by decide +kernel

private def box238_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram113_run0 0 0 1 3 (81744339410283) true).map Grid.toRows)
private def box238_gram113_right : Option (Grid 12) := box238_gram113_rightRows.map Grid.ofRows
private theorem box238_gram113_right_eq : splitChild? (encodedSigns sides) box238_gram113_run0 0 0 1 3 (81744339410283) true = box238_gram113_right := by decide +kernel

private def box238_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram113_left.bind (run (encodedSigns sides) 23 0xa9b69683a9539853a643a5438672534187317631643143a6819573a463a47394715491534351a731753164316310))).map Grid.toRows)
private def box238_gram114_run0 : Option (Grid 12) := box238_gram114_run0Rows.map Grid.ofRows
private theorem box238_gram114_run0_eq : (box238_gram113_left.bind (run (encodedSigns sides) 23 0xa9b69683a9539853a643a5438672534187317631643143a6819573a463a47394715491534351a731753164316310)) = box238_gram114_run0 := by decide +kernel

private theorem box238_gram114_run : box238_gram113_left.bind (run (encodedSigns sides) 23 0xa9b69683a9539853a643a5438672534187317631643143a6819573a463a47394715491534351a731753164316310) = box238_gram114_run0 :=
  box238_gram114_run0_eq

def box238_gram114 : Tree 12 := .close 23 0xa9b69683a9539853a643a5438672534187317631643143a6819573a463a47394715491534351a731753164316310
private theorem box238_gram114_checked : box238_gram114.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram113_left = true :=
  Tree.checkToFrom_close_eq box238_gram114_run (by decide +kernel)

private def box238_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram113_right.bind (run (encodedSigns sides) 18 0x73417130731073a4715470828731753143a673a47394815380534351a731643150316310))).map Grid.toRows)
private def box238_gram115_run0 : Option (Grid 12) := box238_gram115_run0Rows.map Grid.ofRows
private theorem box238_gram115_run0_eq : (box238_gram113_right.bind (run (encodedSigns sides) 18 0x73417130731073a4715470828731753143a673a47394815380534351a731643150316310)) = box238_gram115_run0 := by decide +kernel

private theorem box238_gram115_run : box238_gram113_right.bind (run (encodedSigns sides) 18 0x73417130731073a4715470828731753143a673a47394815380534351a731643150316310) = box238_gram115_run0 :=
  box238_gram115_run0_eq

def box238_gram115 : Tree 12 := .close 18 0x73417130731073a4715470828731753143a673a47394815380534351a731643150316310
private theorem box238_gram115_checked : box238_gram115.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram113_right = true :=
  Tree.checkToFrom_close_eq box238_gram115_run (by decide +kernel)

def box238_gram113 : Tree 12 := .split 22 0x43a673a4a7316431739443a66381643143a6819573a49153638164317590a7509183908398538153a0534351 1 3 (81744339410283) box238_gram114 box238_gram115
private theorem box238_gram113_checked : box238_gram113.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram105_right = true :=
  Tree.checkToFrom_split_eq box238_gram113_run box238_gram113_left_eq box238_gram113_right_eq box238_gram114_checked box238_gram115_checked

def box238_gram105 : Tree 12 := .split 7 0x6310a98560838053631080955031 3 5 (-81947875796328) box238_gram106 box238_gram113
private theorem box238_gram105_checked : box238_gram105.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram104_left = true :=
  Tree.checkToFrom_split_eq box238_gram105_run box238_gram105_left_eq box238_gram105_right_eq box238_gram106_checked box238_gram113_checked

private def box238_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram104_right.bind (run (encodedSigns sides) 14 0x43a66381a1868163a73186316531603163108095a985602121307310))).map Grid.toRows)
private def box238_gram116_run0 : Option (Grid 12) := box238_gram116_run0Rows.map Grid.ofRows
private theorem box238_gram116_run0_eq : (box238_gram104_right.bind (run (encodedSigns sides) 14 0x43a66381a1868163a73186316531603163108095a985602121307310)) = box238_gram116_run0 := by decide +kernel

private theorem box238_gram116_run : box238_gram104_right.bind (run (encodedSigns sides) 14 0x43a66381a1868163a73186316531603163108095a985602121307310) = box238_gram116_run0 :=
  box238_gram116_run0_eq

private def box238_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram116_run0 0 0 3 5 (-81947875796328) false).map Grid.toRows)
private def box238_gram116_left : Option (Grid 12) := box238_gram116_leftRows.map Grid.ofRows
private theorem box238_gram116_left_eq : splitChild? (encodedSigns sides) box238_gram116_run0 0 0 3 5 (-81947875796328) false = box238_gram116_left := by decide +kernel

private def box238_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram116_run0 0 0 3 5 (-81947875796328) true).map Grid.toRows)
private def box238_gram116_right : Option (Grid 12) := box238_gram116_rightRows.map Grid.ofRows
private theorem box238_gram116_right_eq : splitChild? (encodedSigns sides) box238_gram116_run0 0 0 3 5 (-81947875796328) true = box238_gram116_right := by decide +kernel

private def box238_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram116_left.bind (run (encodedSigns sides) 17 0x731071a4a7507540a0314031759065a873a4a893a9539853a153a053506143516531))).map Grid.toRows)
private def box238_gram117_run0 : Option (Grid 12) := box238_gram117_run0Rows.map Grid.ofRows
private theorem box238_gram117_run0_eq : (box238_gram116_left.bind (run (encodedSigns sides) 17 0x731071a4a7507540a0314031759065a873a4a893a9539853a153a053506143516531)) = box238_gram117_run0 := by decide +kernel

private theorem box238_gram117_run : box238_gram116_left.bind (run (encodedSigns sides) 17 0x731071a4a7507540a0314031759065a873a4a893a9539853a153a053506143516531) = box238_gram117_run0 :=
  box238_gram117_run0_eq

private def box238_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram117_run0 0 0 1 3 (102695591913675) false).map Grid.toRows)
private def box238_gram117_left : Option (Grid 12) := box238_gram117_leftRows.map Grid.ofRows
private theorem box238_gram117_left_eq : splitChild? (encodedSigns sides) box238_gram117_run0 0 0 1 3 (102695591913675) false = box238_gram117_left := by decide +kernel

private def box238_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram117_run0 0 0 1 3 (102695591913675) true).map Grid.toRows)
private def box238_gram117_right : Option (Grid 12) := box238_gram117_rightRows.map Grid.ofRows
private theorem box238_gram117_right_eq : splitChild? (encodedSigns sides) box238_gram117_run0 0 0 1 3 (102695591913675) true = box238_gram117_right := by decide +kernel

private def box238_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram117_left.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a4715470627631759094507540731043a671a470626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310))).map Grid.toRows)
private def box238_gram118_run0 : Option (Grid 12) := box238_gram118_run0Rows.map Grid.ofRows
private theorem box238_gram118_run0_eq : (box238_gram117_left.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a4715470627631759094507540731043a671a470626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310)) = box238_gram118_run0 := by decide +kernel

private def box238_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram118_run0.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a47154))).map Grid.toRows)
private def box238_gram118_run32 : Option (Grid 12) := box238_gram118_run32Rows.map Grid.ofRows
private theorem box238_gram118_run32_eq : (box238_gram118_run0.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a47154)) = box238_gram118_run32 := by decide +kernel

private def box238_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram118_run32.bind (run (encodedSigns sides) 12 0xa754a793a593a973a953975375907540731073a5a5747154))).map Grid.toRows)
private def box238_gram118_run64 : Option (Grid 12) := box238_gram118_run64Rows.map Grid.ofRows
private theorem box238_gram118_run64_eq : (box238_gram118_run32.bind (run (encodedSigns sides) 12 0xa754a793a593a973a953975375907540731073a5a5747154)) = box238_gram118_run64 := by decide +kernel

private theorem box238_gram118_run : box238_gram117_left.bind (run (encodedSigns sides) 76 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a4715470627631759094507540731043a671a470626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310) = box238_gram118_run64 :=
  run_from_eq (encodedSigns sides) 32 44 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a4715470627631759094507540731043a671a470626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310 box238_gram118_run0_eq (run_from_eq (encodedSigns sides) 32 12 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a47154 box238_gram118_run32_eq (box238_gram118_run64_eq))

def box238_gram118 : Tree 12 := .close 76 0xa754a793a593a973a953975375907540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a4715470627631759094507540731043a671a470626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310
private theorem box238_gram118_checked : box238_gram118.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram117_left = true :=
  Tree.checkToFrom_close_eq box238_gram118_run (by decide +kernel)

private def box238_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram117_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box238_gram119_run0 : Option (Grid 12) := box238_gram119_run0Rows.map Grid.ofRows
private theorem box238_gram119_run0_eq : (box238_gram117_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box238_gram119_run0 := by decide +kernel

private theorem box238_gram119_run : box238_gram117_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box238_gram119_run0 :=
  box238_gram119_run0_eq

def box238_gram119 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box238_gram119_checked : box238_gram119.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram117_right = true :=
  Tree.checkToFrom_close_eq box238_gram119_run (by decide +kernel)

def box238_gram117 : Tree 12 := .split 17 0x731071a4a7507540a0314031759065a873a4a893a9539853a153a053506143516531 1 3 (102695591913675) box238_gram118 box238_gram119
private theorem box238_gram117_checked : box238_gram117.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram116_left = true :=
  Tree.checkToFrom_split_eq box238_gram117_run box238_gram117_left_eq box238_gram117_right_eq box238_gram118_checked box238_gram119_checked

private def box238_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram116_right.bind (run (encodedSigns sides) 10 0x7590a75043a69083a05380535061645175906583))).map Grid.toRows)
private def box238_gram120_run0 : Option (Grid 12) := box238_gram120_run0Rows.map Grid.ofRows
private theorem box238_gram120_run0_eq : (box238_gram116_right.bind (run (encodedSigns sides) 10 0x7590a75043a69083a05380535061645175906583)) = box238_gram120_run0 := by decide +kernel

private theorem box238_gram120_run : box238_gram116_right.bind (run (encodedSigns sides) 10 0x7590a75043a69083a05380535061645175906583) = box238_gram120_run0 :=
  box238_gram120_run0_eq

private def box238_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram120_run0 0 0 1 3 (102695591913675) false).map Grid.toRows)
private def box238_gram120_left : Option (Grid 12) := box238_gram120_leftRows.map Grid.ofRows
private theorem box238_gram120_left_eq : splitChild? (encodedSigns sides) box238_gram120_run0 0 0 1 3 (102695591913675) false = box238_gram120_left := by decide +kernel

private def box238_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram120_run0 0 0 1 3 (102695591913675) true).map Grid.toRows)
private def box238_gram120_right : Option (Grid 12) := box238_gram120_rightRows.map Grid.ofRows
private theorem box238_gram120_right_eq : splitChild? (encodedSigns sides) box238_gram120_run0 0 0 1 3 (102695591913675) true = box238_gram120_right := by decide +kernel

private def box238_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram120_left.bind (run (encodedSigns sides) 32 0x7431437031707130731073a470a4a07471544073a0437062754176314031759075407130731043a673a471a4a1437062763164314031a7507350754043a673a471a4a163a04370626381763164314031a750754043a673a4a5646583908381638053a043645143516531503140316310))).map Grid.toRows)
private def box238_gram121_run0 : Option (Grid 12) := box238_gram121_run0Rows.map Grid.ofRows
private theorem box238_gram121_run0_eq : (box238_gram120_left.bind (run (encodedSigns sides) 32 0x7431437031707130731073a470a4a07471544073a0437062754176314031759075407130731043a673a471a4a1437062763164314031a7507350754043a673a471a4a163a04370626381763164314031a750754043a673a4a5646583908381638053a043645143516531503140316310)) = box238_gram121_run0 := by decide +kernel

private def box238_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram121_run0.bind (run (encodedSigns sides) 24 0x7431437031707130731073a470a4a07471544073a0437062754176314031759075407130731043a673a471a4a1437062))).map Grid.toRows)
private def box238_gram121_run32 : Option (Grid 12) := box238_gram121_run32Rows.map Grid.ofRows
private theorem box238_gram121_run32_eq : (box238_gram121_run0.bind (run (encodedSigns sides) 24 0x7431437031707130731073a470a4a07471544073a0437062754176314031759075407130731043a673a471a4a1437062)) = box238_gram121_run32 := by decide +kernel

private theorem box238_gram121_run : box238_gram120_left.bind (run (encodedSigns sides) 56 0x7431437031707130731073a470a4a07471544073a0437062754176314031759075407130731043a673a471a4a1437062763164314031a7507350754043a673a471a4a163a04370626381763164314031a750754043a673a4a5646583908381638053a043645143516531503140316310) = box238_gram121_run32 :=
  run_from_eq (encodedSigns sides) 32 24 0x7431437031707130731073a470a4a07471544073a0437062754176314031759075407130731043a673a471a4a1437062763164314031a7507350754043a673a471a4a163a04370626381763164314031a750754043a673a4a5646583908381638053a043645143516531503140316310 box238_gram121_run0_eq (box238_gram121_run32_eq)

def box238_gram121 : Tree 12 := .close 56 0x7431437031707130731073a470a4a07471544073a0437062754176314031759075407130731043a673a471a4a1437062763164314031a7507350754043a673a471a4a163a04370626381763164314031a750754043a673a4a5646583908381638053a043645143516531503140316310
private theorem box238_gram121_checked : box238_gram121.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram120_left = true :=
  Tree.checkToFrom_close_eq box238_gram121_run (by decide +kernel)

private def box238_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram120_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box238_gram122_run0 : Option (Grid 12) := box238_gram122_run0Rows.map Grid.ofRows
private theorem box238_gram122_run0_eq : (box238_gram120_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box238_gram122_run0 := by decide +kernel

private theorem box238_gram122_run : box238_gram120_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box238_gram122_run0 :=
  box238_gram122_run0_eq

def box238_gram122 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box238_gram122_checked : box238_gram122.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram120_right = true :=
  Tree.checkToFrom_close_eq box238_gram122_run (by decide +kernel)

def box238_gram120 : Tree 12 := .split 10 0x7590a75043a69083a05380535061645175906583 1 3 (102695591913675) box238_gram121 box238_gram122
private theorem box238_gram120_checked : box238_gram120.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram116_right = true :=
  Tree.checkToFrom_split_eq box238_gram120_run box238_gram120_left_eq box238_gram120_right_eq box238_gram121_checked box238_gram122_checked

def box238_gram116 : Tree 12 := .split 14 0x43a66381a1868163a73186316531603163108095a985602121307310 3 5 (-81947875796328) box238_gram117 box238_gram120
private theorem box238_gram116_checked : box238_gram116.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram104_right = true :=
  Tree.checkToFrom_split_eq box238_gram116_run box238_gram116_left_eq box238_gram116_right_eq box238_gram117_checked box238_gram120_checked

def box238_gram104 : Tree 12 := .split 1 0x9853 1 3 (92219965661979) box238_gram105 box238_gram116
theorem box238_gram104_checked : box238_gram104.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram90_right = true :=
  Tree.checkToFrom_split_eq box238_gram104_run box238_gram104_left_eq box238_gram104_right_eq box238_gram105_checked box238_gram116_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
