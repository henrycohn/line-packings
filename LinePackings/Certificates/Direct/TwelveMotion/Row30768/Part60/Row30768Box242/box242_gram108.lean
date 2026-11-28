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

private def box242_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram94_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box242_gram108_run0 : Option (Grid 12) := box242_gram108_run0Rows.map Grid.ofRows
private theorem box242_gram108_run0_eq : (box242_gram94_right.bind (run (encodedSigns sides) 1 0x9853)) = box242_gram108_run0 := by decide +kernel

private theorem box242_gram108_run : box242_gram94_right.bind (run (encodedSigns sides) 1 0x9853) = box242_gram108_run0 :=
  box242_gram108_run0_eq

private def box242_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram108_run0 0 0 1 3 (92300478410429) false).map Grid.toRows)
private def box242_gram108_left : Option (Grid 12) := box242_gram108_leftRows.map Grid.ofRows
private theorem box242_gram108_left_eq : splitChild? (encodedSigns sides) box242_gram108_run0 0 0 1 3 (92300478410429) false = box242_gram108_left := by decide +kernel

private def box242_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram108_run0 0 0 1 3 (92300478410429) true).map Grid.toRows)
private def box242_gram108_right : Option (Grid 12) := box242_gram108_rightRows.map Grid.ofRows
private theorem box242_gram108_right_eq : splitChild? (encodedSigns sides) box242_gram108_run0 0 0 1 3 (92300478410429) true = box242_gram108_right := by decide +kernel

private def box242_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram108_left.bind (run (encodedSigns sides) 7 0x6310608380538095a98550316310))).map Grid.toRows)
private def box242_gram109_run0 : Option (Grid 12) := box242_gram109_run0Rows.map Grid.ofRows
private theorem box242_gram109_run0_eq : (box242_gram108_left.bind (run (encodedSigns sides) 7 0x6310608380538095a98550316310)) = box242_gram109_run0 := by decide +kernel

private theorem box242_gram109_run : box242_gram108_left.bind (run (encodedSigns sides) 7 0x6310608380538095a98550316310) = box242_gram109_run0 :=
  box242_gram109_run0_eq

private def box242_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram109_run0 0 0 3 5 (-81984110551640) false).map Grid.toRows)
private def box242_gram109_left : Option (Grid 12) := box242_gram109_leftRows.map Grid.ofRows
private theorem box242_gram109_left_eq : splitChild? (encodedSigns sides) box242_gram109_run0 0 0 3 5 (-81984110551640) false = box242_gram109_left := by decide +kernel

private def box242_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram109_run0 0 0 3 5 (-81984110551640) true).map Grid.toRows)
private def box242_gram109_right : Option (Grid 12) := box242_gram109_rightRows.map Grid.ofRows
private theorem box242_gram109_right_eq : splitChild? (encodedSigns sides) box242_gram109_run0 0 0 3 5 (-81984110551640) true = box242_gram109_right := by decide +kernel

private def box242_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram109_left.bind (run (encodedSigns sides) 4 0xb3a5918398538153))).map Grid.toRows)
private def box242_gram110_run0 : Option (Grid 12) := box242_gram110_run0Rows.map Grid.ofRows
private theorem box242_gram110_run0_eq : (box242_gram109_left.bind (run (encodedSigns sides) 4 0xb3a5918398538153)) = box242_gram110_run0 := by decide +kernel

private theorem box242_gram110_run : box242_gram109_left.bind (run (encodedSigns sides) 4 0xb3a5918398538153) = box242_gram110_run0 :=
  box242_gram110_run0_eq

private def box242_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram110_run0 0 0 1 3 (81856152330743) false).map Grid.toRows)
private def box242_gram110_left : Option (Grid 12) := box242_gram110_leftRows.map Grid.ofRows
private theorem box242_gram110_left_eq : splitChild? (encodedSigns sides) box242_gram110_run0 0 0 1 3 (81856152330743) false = box242_gram110_left := by decide +kernel

private def box242_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram110_run0 0 0 1 3 (81856152330743) true).map Grid.toRows)
private def box242_gram110_right : Option (Grid 12) := box242_gram110_rightRows.map Grid.ofRows
private theorem box242_gram110_right_eq : splitChild? (encodedSigns sides) box242_gram110_run0 0 0 1 3 (81856152330743) true = box242_gram110_right := by decide +kernel

private def box242_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram110_left.bind (run (encodedSigns sides) 32 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a4a57471547082873175316431403143a673a4715487936381a7317531643143a6819573a464316381a731759073949083915381538053a1434351503173106310))).map Grid.toRows)
private def box242_gram111_run0 : Option (Grid 12) := box242_gram111_run0Rows.map Grid.ofRows
private theorem box242_gram111_run0_eq : (box242_gram110_left.bind (run (encodedSigns sides) 32 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a4a57471547082873175316431403143a673a4715487936381a7317531643143a6819573a464316381a731759073949083915381538053a1434351503173106310)) = box242_gram111_run0 := by decide +kernel

private def box242_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram111_run0.bind (run (encodedSigns sides) 32 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a4))).map Grid.toRows)
private def box242_gram111_run32 : Option (Grid 12) := box242_gram111_run32Rows.map Grid.ofRows
private theorem box242_gram111_run32_eq : (box242_gram111_run0.bind (run (encodedSigns sides) 32 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a4)) = box242_gram111_run32 := by decide +kernel

private def box242_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram111_run32.bind (run (encodedSigns sides) 32 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6))).map Grid.toRows)
private def box242_gram111_run64 : Option (Grid 12) := box242_gram111_run64Rows.map Grid.ofRows
private theorem box242_gram111_run64_eq : (box242_gram111_run32.bind (run (encodedSigns sides) 32 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6)) = box242_gram111_run64 := by decide +kernel

private def box242_gram111_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram111_run64.bind (run (encodedSigns sides) 21 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6))).map Grid.toRows)
private def box242_gram111_run96 : Option (Grid 12) := box242_gram111_run96Rows.map Grid.ofRows
private theorem box242_gram111_run96_eq : (box242_gram111_run64.bind (run (encodedSigns sides) 21 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6)) = box242_gram111_run96 := by decide +kernel

private theorem box242_gram111_run : box242_gram110_left.bind (run (encodedSigns sides) 117 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a4a57471547082873175316431403143a673a4715487936381a7317531643143a6819573a464316381a731759073949083915381538053a1434351503173106310) = box242_gram111_run96 :=
  run_from_eq (encodedSigns sides) 32 85 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a4a57471547082873175316431403143a673a4715487936381a7317531643143a6819573a464316381a731759073949083915381538053a1434351503173106310 box242_gram111_run0_eq (run_from_eq (encodedSigns sides) 32 53 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a4 box242_gram111_run32_eq (run_from_eq (encodedSigns sides) 32 21 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6 box242_gram111_run64_eq (box242_gram111_run96_eq)))

private def box242_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram111_run96 0 0 3 5 (-87219069413573) false).map Grid.toRows)
private def box242_gram111_left : Option (Grid 12) := box242_gram111_leftRows.map Grid.ofRows
private theorem box242_gram111_left_eq : splitChild? (encodedSigns sides) box242_gram111_run96 0 0 3 5 (-87219069413573) false = box242_gram111_left := by decide +kernel

private def box242_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram111_run96 0 0 3 5 (-87219069413573) true).map Grid.toRows)
private def box242_gram111_right : Option (Grid 12) := box242_gram111_rightRows.map Grid.ofRows
private theorem box242_gram111_right_eq : splitChild? (encodedSigns sides) box242_gram111_run96 0 0 3 5 (-87219069413573) true = box242_gram111_right := by decide +kernel

private def box242_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram111_left.bind (run (encodedSigns sides) 32 0x715475a3754175907130731097ba73bab3a9a5747154a793a9537082b371759075407310b1a8b186a5747154a893a7938793a95370828672b891873176314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b89163818731763164314031759075407310b8a9b1a843a6b186819573a4a5747154b893a893a7939083a953985391538053a14370828672638187317631753164315031403175407310))).map Grid.toRows)
private def box242_gram112_run0 : Option (Grid 12) := box242_gram112_run0Rows.map Grid.ofRows
private theorem box242_gram112_run0_eq : (box242_gram111_left.bind (run (encodedSigns sides) 32 0x715475a3754175907130731097ba73bab3a9a5747154a793a9537082b371759075407310b1a8b186a5747154a893a7938793a95370828672b891873176314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b89163818731763164314031759075407310b8a9b1a843a6b186819573a4a5747154b893a893a7939083a953985391538053a14370828672638187317631753164315031403175407310)) = box242_gram112_run0 := by decide +kernel

private def box242_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram112_run0.bind (run (encodedSigns sides) 32 0x715475a3754175907130731097ba73bab3a9a5747154a793a9537082b371759075407310b1a8b186a5747154a893a7938793a95370828672b891873176314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b8916381873176316431))).map Grid.toRows)
private def box242_gram112_run32 : Option (Grid 12) := box242_gram112_run32Rows.map Grid.ofRows
private theorem box242_gram112_run32_eq : (box242_gram112_run0.bind (run (encodedSigns sides) 32 0x715475a3754175907130731097ba73bab3a9a5747154a793a9537082b371759075407310b1a8b186a5747154a893a7938793a95370828672b891873176314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b8916381873176316431)) = box242_gram112_run32 := by decide +kernel

private def box242_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram112_run32.bind (run (encodedSigns sides) 20 0x715475a3754175907130731097ba73bab3a9a5747154a793a9537082b371759075407310b1a8b186))).map Grid.toRows)
private def box242_gram112_run64 : Option (Grid 12) := box242_gram112_run64Rows.map Grid.ofRows
private theorem box242_gram112_run64_eq : (box242_gram112_run32.bind (run (encodedSigns sides) 20 0x715475a3754175907130731097ba73bab3a9a5747154a793a9537082b371759075407310b1a8b186)) = box242_gram112_run64 := by decide +kernel

private theorem box242_gram112_run : box242_gram111_left.bind (run (encodedSigns sides) 84 0x715475a3754175907130731097ba73bab3a9a5747154a793a9537082b371759075407310b1a8b186a5747154a893a7938793a95370828672b891873176314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b89163818731763164314031759075407310b8a9b1a843a6b186819573a4a5747154b893a893a7939083a953985391538053a14370828672638187317631753164315031403175407310) = box242_gram112_run64 :=
  run_from_eq (encodedSigns sides) 32 52 0x715475a3754175907130731097ba73bab3a9a5747154a793a9537082b371759075407310b1a8b186a5747154a893a7938793a95370828672b891873176314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b89163818731763164314031759075407310b8a9b1a843a6b186819573a4a5747154b893a893a7939083a953985391538053a14370828672638187317631753164315031403175407310 box242_gram112_run0_eq (run_from_eq (encodedSigns sides) 32 20 0x715475a3754175907130731097ba73bab3a9a5747154a793a9537082b371759075407310b1a8b186a5747154a893a7938793a95370828672b891873176314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b8916381873176316431 box242_gram112_run32_eq (box242_gram112_run64_eq))

def box242_gram112 : Tree 12 := .close 84 0x715475a3754175907130731097ba73bab3a9a5747154a793a9537082b371759075407310b1a8b186a5747154a893a7938793a95370828672b891873176314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b89163818731763164314031759075407310b8a9b1a843a6b186819573a4a5747154b893a893a7939083a953985391538053a14370828672638187317631753164315031403175407310
private theorem box242_gram112_checked : box242_gram112.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram111_left = true :=
  Tree.checkToFrom_close_eq box242_gram112_run (by decide +kernel)

private def box242_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram111_right.bind (run (encodedSigns sides) 16 0x743143703170713073107154708287317531819573a498539153805343515031))).map Grid.toRows)
private def box242_gram113_run0 : Option (Grid 12) := box242_gram113_run0Rows.map Grid.ofRows
private theorem box242_gram113_run0_eq : (box242_gram111_right.bind (run (encodedSigns sides) 16 0x743143703170713073107154708287317531819573a498539153805343515031)) = box242_gram113_run0 := by decide +kernel

private theorem box242_gram113_run : box242_gram111_right.bind (run (encodedSigns sides) 16 0x743143703170713073107154708287317531819573a498539153805343515031) = box242_gram113_run0 :=
  box242_gram113_run0_eq

def box242_gram113 : Tree 12 := .close 16 0x743143703170713073107154708287317531819573a498539153805343515031
private theorem box242_gram113_checked : box242_gram113.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram111_right = true :=
  Tree.checkToFrom_close_eq box242_gram113_run (by decide +kernel)

def box242_gram111 : Tree 12 := .split 117 0xb8a9b3a943a6819573a4a5747154b893a893a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a4a57471547082873175316431403143a673a4715487936381a7317531643143a6819573a464316381a731759073949083915381538053a1434351503173106310 3 5 (-87219069413573) box242_gram112 box242_gram113
private theorem box242_gram111_checked : box242_gram111.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram110_left = true :=
  Tree.checkToFrom_split_eq box242_gram111_run box242_gram111_left_eq box242_gram111_right_eq box242_gram112_checked box242_gram113_checked

private def box242_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram110_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a6715470627631643175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a670627631643173a473947194a750945043a663816431603140317590908391538153a05380536381435150316310))).map Grid.toRows)
private def box242_gram114_run0 : Option (Grid 12) := box242_gram114_run0Rows.map Grid.ofRows
private theorem box242_gram114_run0_eq : (box242_gram110_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a6715470627631643175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a670627631643173a473947194a750945043a663816431603140317590908391538153a05380536381435150316310)) = box242_gram114_run0 := by decide +kernel

private def box242_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram114_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a6715470627631643175907540731071547062763175907540731043a673a4715470627631))).map Grid.toRows)
private def box242_gram114_run32 : Option (Grid 12) := box242_gram114_run32Rows.map Grid.ofRows
private theorem box242_gram114_run32_eq : (box242_gram114_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a6715470627631643175907540731071547062763175907540731043a673a4715470627631)) = box242_gram114_run32 := by decide +kernel

private def box242_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram114_run32.bind (run (encodedSigns sides) 13 0x7154706276317590754073107154706276317590754073107154))).map Grid.toRows)
private def box242_gram114_run64 : Option (Grid 12) := box242_gram114_run64Rows.map Grid.ofRows
private theorem box242_gram114_run64_eq : (box242_gram114_run32.bind (run (encodedSigns sides) 13 0x7154706276317590754073107154706276317590754073107154)) = box242_gram114_run64 := by decide +kernel

private theorem box242_gram114_run : box242_gram110_right.bind (run (encodedSigns sides) 77 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a6715470627631643175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a670627631643173a473947194a750945043a663816431603140317590908391538153a05380536381435150316310) = box242_gram114_run64 :=
  run_from_eq (encodedSigns sides) 32 45 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a6715470627631643175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a670627631643173a473947194a750945043a663816431603140317590908391538153a05380536381435150316310 box242_gram114_run0_eq (run_from_eq (encodedSigns sides) 32 13 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a6715470627631643175907540731071547062763175907540731043a673a4715470627631 box242_gram114_run32_eq (box242_gram114_run64_eq))

private def box242_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram114_run64 0 0 3 5 (-87219069413573) false).map Grid.toRows)
private def box242_gram114_left : Option (Grid 12) := box242_gram114_leftRows.map Grid.ofRows
private theorem box242_gram114_left_eq : splitChild? (encodedSigns sides) box242_gram114_run64 0 0 3 5 (-87219069413573) false = box242_gram114_left := by decide +kernel

private def box242_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram114_run64 0 0 3 5 (-87219069413573) true).map Grid.toRows)
private def box242_gram114_right : Option (Grid 12) := box242_gram114_rightRows.map Grid.ofRows
private theorem box242_gram114_right_eq : splitChild? (encodedSigns sides) box242_gram114_run64 0 0 3 5 (-87219069413573) true = box242_gram114_right := by decide +kernel

private def box242_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram114_left.bind (run (encodedSigns sides) 32 0xba9797a3a793a973a953975075407310a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5647154879390839853805370624351763165315031759075407310))).map Grid.toRows)
private def box242_gram115_run0 : Option (Grid 12) := box242_gram115_run0Rows.map Grid.ofRows
private theorem box242_gram115_run0_eq : (box242_gram114_left.bind (run (encodedSigns sides) 32 0xba9797a3a793a973a953975075407310a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5647154879390839853805370624351763165315031759075407310)) = box242_gram115_run0 := by decide +kernel

private def box242_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram115_run0.bind (run (encodedSigns sides) 12 0xba9797a3a793a973a953975075407310a5747154a793a953))).map Grid.toRows)
private def box242_gram115_run32 : Option (Grid 12) := box242_gram115_run32Rows.map Grid.ofRows
private theorem box242_gram115_run32_eq : (box242_gram115_run0.bind (run (encodedSigns sides) 12 0xba9797a3a793a973a953975075407310a5747154a793a953)) = box242_gram115_run32 := by decide +kernel

private theorem box242_gram115_run : box242_gram114_left.bind (run (encodedSigns sides) 44 0xba9797a3a793a973a953975075407310a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5647154879390839853805370624351763165315031759075407310) = box242_gram115_run32 :=
  run_from_eq (encodedSigns sides) 32 12 0xba9797a3a793a973a953975075407310a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5647154879390839853805370624351763165315031759075407310 box242_gram115_run0_eq (box242_gram115_run32_eq)

def box242_gram115 : Tree 12 := .close 44 0xba9797a3a793a973a953975075407310a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5647154879390839853805370624351763165315031759075407310
private theorem box242_gram115_checked : box242_gram115.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram114_left = true :=
  Tree.checkToFrom_close_eq box242_gram115_run (by decide +kernel)

private def box242_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram114_right.bind (run (encodedSigns sides) 18 0x73417130731043a6715470828731643175907540731073a4715481538053435150317590))).map Grid.toRows)
private def box242_gram116_run0 : Option (Grid 12) := box242_gram116_run0Rows.map Grid.ofRows
private theorem box242_gram116_run0_eq : (box242_gram114_right.bind (run (encodedSigns sides) 18 0x73417130731043a6715470828731643175907540731073a4715481538053435150317590)) = box242_gram116_run0 := by decide +kernel

private theorem box242_gram116_run : box242_gram114_right.bind (run (encodedSigns sides) 18 0x73417130731043a6715470828731643175907540731073a4715481538053435150317590) = box242_gram116_run0 :=
  box242_gram116_run0_eq

def box242_gram116 : Tree 12 := .close 18 0x73417130731043a6715470828731643175907540731073a4715481538053435150317590
private theorem box242_gram116_checked : box242_gram116.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram114_right = true :=
  Tree.checkToFrom_close_eq box242_gram116_run (by decide +kernel)

def box242_gram114 : Tree 12 := .split 77 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a6715470627631643175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a670627631643173a473947194a750945043a663816431603140317590908391538153a05380536381435150316310 3 5 (-87219069413573) box242_gram115 box242_gram116
private theorem box242_gram114_checked : box242_gram114.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram110_right = true :=
  Tree.checkToFrom_split_eq box242_gram114_run box242_gram114_left_eq box242_gram114_right_eq box242_gram115_checked box242_gram116_checked

def box242_gram110 : Tree 12 := .split 4 0xb3a5918398538153 1 3 (81856152330743) box242_gram111 box242_gram114
private theorem box242_gram110_checked : box242_gram110.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram109_left = true :=
  Tree.checkToFrom_split_eq box242_gram110_run box242_gram110_left_eq box242_gram110_right_eq box242_gram111_checked box242_gram114_checked

private def box242_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram109_right.bind (run (encodedSigns sides) 29 0x43a673a471547531643143a6643143a673a4643143a66381a731643143a6819591536431759073a4a79473949183908398538153805343515031))).map Grid.toRows)
private def box242_gram117_run0 : Option (Grid 12) := box242_gram117_run0Rows.map Grid.ofRows
private theorem box242_gram117_run0_eq : (box242_gram109_right.bind (run (encodedSigns sides) 29 0x43a673a471547531643143a6643143a673a4643143a66381a731643143a6819591536431759073a4a79473949183908398538153805343515031)) = box242_gram117_run0 := by decide +kernel

private theorem box242_gram117_run : box242_gram109_right.bind (run (encodedSigns sides) 29 0x43a673a471547531643143a6643143a673a4643143a66381a731643143a6819591536431759073a4a79473949183908398538153805343515031) = box242_gram117_run0 :=
  box242_gram117_run0_eq

private def box242_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram117_run0 0 0 1 3 (81856152330743) false).map Grid.toRows)
private def box242_gram117_left : Option (Grid 12) := box242_gram117_leftRows.map Grid.ofRows
private theorem box242_gram117_left_eq : splitChild? (encodedSigns sides) box242_gram117_run0 0 0 1 3 (81856152330743) false = box242_gram117_left := by decide +kernel

private def box242_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram117_run0 0 0 1 3 (81856152330743) true).map Grid.toRows)
private def box242_gram117_right : Option (Grid 12) := box242_gram117_rightRows.map Grid.ofRows
private theorem box242_gram117_right_eq : splitChild? (encodedSigns sides) box242_gram117_run0 0 0 1 3 (81856152330743) true = box242_gram117_right := by decide +kernel

private def box242_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram117_left.bind (run (encodedSigns sides) 32 0x50a990a7a097a9b6a7b6a56496836583a95398539743a643a543a0437082867253415041a7318731763165316431403143a6819573a463a47394715491534351753164316310))).map Grid.toRows)
private def box242_gram118_run0 : Option (Grid 12) := box242_gram118_run0Rows.map Grid.ofRows
private theorem box242_gram118_run0_eq : (box242_gram117_left.bind (run (encodedSigns sides) 32 0x50a990a7a097a9b6a7b6a56496836583a95398539743a643a543a0437082867253415041a7318731763165316431403143a6819573a463a47394715491534351753164316310)) = box242_gram118_run0 := by decide +kernel

private def box242_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram118_run0.bind (run (encodedSigns sides) 3 0x50a990a7a097))).map Grid.toRows)
private def box242_gram118_run32 : Option (Grid 12) := box242_gram118_run32Rows.map Grid.ofRows
private theorem box242_gram118_run32_eq : (box242_gram118_run0.bind (run (encodedSigns sides) 3 0x50a990a7a097)) = box242_gram118_run32 := by decide +kernel

private theorem box242_gram118_run : box242_gram117_left.bind (run (encodedSigns sides) 35 0x50a990a7a097a9b6a7b6a56496836583a95398539743a643a543a0437082867253415041a7318731763165316431403143a6819573a463a47394715491534351753164316310) = box242_gram118_run32 :=
  run_from_eq (encodedSigns sides) 32 3 0x50a990a7a097a9b6a7b6a56496836583a95398539743a643a543a0437082867253415041a7318731763165316431403143a6819573a463a47394715491534351753164316310 box242_gram118_run0_eq (box242_gram118_run32_eq)

def box242_gram118 : Tree 12 := .close 35 0x50a990a7a097a9b6a7b6a56496836583a95398539743a643a543a0437082867253415041a7318731763165316431403143a6819573a463a47394715491534351753164316310
private theorem box242_gram118_checked : box242_gram118.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram117_left = true :=
  Tree.checkToFrom_close_eq box242_gram118_run (by decide +kernel)

private def box242_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram117_right.bind (run (encodedSigns sides) 32 0x7053708273415041873140317540713043a6819573a4715491738053708250418731753164314031759043a6819573a47394715490839153805363814351a7317531643150316310))).map Grid.toRows)
private def box242_gram119_run0 : Option (Grid 12) := box242_gram119_run0Rows.map Grid.ofRows
private theorem box242_gram119_run0_eq : (box242_gram117_right.bind (run (encodedSigns sides) 32 0x7053708273415041873140317540713043a6819573a4715491738053708250418731753164314031759043a6819573a47394715490839153805363814351a7317531643150316310)) = box242_gram119_run0 := by decide +kernel

private def box242_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram119_run0.bind (run (encodedSigns sides) 4 0x7053708273415041))).map Grid.toRows)
private def box242_gram119_run32 : Option (Grid 12) := box242_gram119_run32Rows.map Grid.ofRows
private theorem box242_gram119_run32_eq : (box242_gram119_run0.bind (run (encodedSigns sides) 4 0x7053708273415041)) = box242_gram119_run32 := by decide +kernel

private theorem box242_gram119_run : box242_gram117_right.bind (run (encodedSigns sides) 36 0x7053708273415041873140317540713043a6819573a4715491738053708250418731753164314031759043a6819573a47394715490839153805363814351a7317531643150316310) = box242_gram119_run32 :=
  run_from_eq (encodedSigns sides) 32 4 0x7053708273415041873140317540713043a6819573a4715491738053708250418731753164314031759043a6819573a47394715490839153805363814351a7317531643150316310 box242_gram119_run0_eq (box242_gram119_run32_eq)

def box242_gram119 : Tree 12 := .close 36 0x7053708273415041873140317540713043a6819573a4715491738053708250418731753164314031759043a6819573a47394715490839153805363814351a7317531643150316310
private theorem box242_gram119_checked : box242_gram119.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram117_right = true :=
  Tree.checkToFrom_close_eq box242_gram119_run (by decide +kernel)

def box242_gram117 : Tree 12 := .split 29 0x43a673a471547531643143a6643143a673a4643143a66381a731643143a6819591536431759073a4a79473949183908398538153805343515031 1 3 (81856152330743) box242_gram118 box242_gram119
private theorem box242_gram117_checked : box242_gram117.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram109_right = true :=
  Tree.checkToFrom_split_eq box242_gram117_run box242_gram117_left_eq box242_gram117_right_eq box242_gram118_checked box242_gram119_checked

def box242_gram109 : Tree 12 := .split 7 0x6310608380538095a98550316310 3 5 (-81984110551640) box242_gram110 box242_gram117
private theorem box242_gram109_checked : box242_gram109.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram108_left = true :=
  Tree.checkToFrom_split_eq box242_gram109_run box242_gram109_left_eq box242_gram109_right_eq box242_gram110_checked box242_gram117_checked

private def box242_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram108_right.bind (run (encodedSigns sides) 17 0x328143a6a863216363813281a186816321633261863163108095a985602121307310))).map Grid.toRows)
private def box242_gram120_run0 : Option (Grid 12) := box242_gram120_run0Rows.map Grid.ofRows
private theorem box242_gram120_run0_eq : (box242_gram108_right.bind (run (encodedSigns sides) 17 0x328143a6a863216363813281a186816321633261863163108095a985602121307310)) = box242_gram120_run0 := by decide +kernel

private theorem box242_gram120_run : box242_gram108_right.bind (run (encodedSigns sides) 17 0x328143a6a863216363813281a186816321633261863163108095a985602121307310) = box242_gram120_run0 :=
  box242_gram120_run0_eq

private def box242_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram120_run0 0 0 3 5 (-81984110551640) false).map Grid.toRows)
private def box242_gram120_left : Option (Grid 12) := box242_gram120_leftRows.map Grid.ofRows
private theorem box242_gram120_left_eq : splitChild? (encodedSigns sides) box242_gram120_run0 0 0 3 5 (-81984110551640) false = box242_gram120_left := by decide +kernel

private def box242_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram120_run0 0 0 3 5 (-81984110551640) true).map Grid.toRows)
private def box242_gram120_right : Option (Grid 12) := box242_gram120_rightRows.map Grid.ofRows
private theorem box242_gram120_right_eq : splitChild? (encodedSigns sides) box242_gram120_run0 0 0 3 5 (-81984110551640) true = box242_gram120_right := by decide +kernel

private def box242_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram120_left.bind (run (encodedSigns sides) 21 0x731071a4a75075405061a0314031759065a873a460839853a153a0538053a78150614351653187212130))).map Grid.toRows)
private def box242_gram121_run0 : Option (Grid 12) := box242_gram121_run0Rows.map Grid.ofRows
private theorem box242_gram121_run0_eq : (box242_gram120_left.bind (run (encodedSigns sides) 21 0x731071a4a75075405061a0314031759065a873a460839853a153a0538053a78150614351653187212130)) = box242_gram121_run0 := by decide +kernel

private theorem box242_gram121_run : box242_gram120_left.bind (run (encodedSigns sides) 21 0x731071a4a75075405061a0314031759065a873a460839853a153a0538053a78150614351653187212130) = box242_gram121_run0 :=
  box242_gram121_run0_eq

private def box242_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram121_run0 0 0 1 3 (102744804490115) false).map Grid.toRows)
private def box242_gram121_left : Option (Grid 12) := box242_gram121_leftRows.map Grid.ofRows
private theorem box242_gram121_left_eq : splitChild? (encodedSigns sides) box242_gram121_run0 0 0 1 3 (102744804490115) false = box242_gram121_left := by decide +kernel

private def box242_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram121_run0 0 0 1 3 (102744804490115) true).map Grid.toRows)
private def box242_gram121_right : Option (Grid 12) := box242_gram121_rightRows.map Grid.ofRows
private theorem box242_gram121_right_eq : splitChild? (encodedSigns sides) box242_gram121_run0 0 0 1 3 (102744804490115) true = box242_gram121_right := by decide +kernel

private def box242_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram121_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a9537310a5747154a793a953706276317590975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763175909450754073104097715470627631759094507540731071a470626381506176314031a7507540a18673a4a564658390838163805376437062506164514351863176316531a031603140316310))).map Grid.toRows)
private def box242_gram122_run0 : Option (Grid 12) := box242_gram122_run0Rows.map Grid.ofRows
private theorem box242_gram122_run0_eq : (box242_gram121_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a9537310a5747154a793a953706276317590975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763175909450754073104097715470627631759094507540731071a470626381506176314031a7507540a18673a4a564658390838163805376437062506164514351863176316531a031603140316310)) = box242_gram122_run0 := by decide +kernel

private def box242_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram122_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a9537310a5747154a793a953706276317590975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a73176317590945075407310409771547062))).map Grid.toRows)
private def box242_gram122_run32 : Option (Grid 12) := box242_gram122_run32Rows.map Grid.ofRows
private theorem box242_gram122_run32_eq : (box242_gram122_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a9537310a5747154a793a953706276317590975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a73176317590945075407310409771547062)) = box242_gram122_run32 := by decide +kernel

private def box242_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram122_run32.bind (run (encodedSigns sides) 11 0x40a9a9b797a3a793a9537310a5747154a793a9537062))).map Grid.toRows)
private def box242_gram122_run64 : Option (Grid 12) := box242_gram122_run64Rows.map Grid.ofRows
private theorem box242_gram122_run64_eq : (box242_gram122_run32.bind (run (encodedSigns sides) 11 0x40a9a9b797a3a793a9537310a5747154a793a9537062)) = box242_gram122_run64 := by decide +kernel

private theorem box242_gram122_run : box242_gram121_left.bind (run (encodedSigns sides) 75 0x40a9a9b797a3a793a9537310a5747154a793a953706276317590975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763175909450754073104097715470627631759094507540731071a470626381506176314031a7507540a18673a4a564658390838163805376437062506164514351863176316531a031603140316310) = box242_gram122_run64 :=
  run_from_eq (encodedSigns sides) 32 43 0x40a9a9b797a3a793a9537310a5747154a793a953706276317590975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763175909450754073104097715470627631759094507540731071a470626381506176314031a7507540a18673a4a564658390838163805376437062506164514351863176316531a031603140316310 box242_gram122_run0_eq (run_from_eq (encodedSigns sides) 32 11 0x40a9a9b797a3a793a9537310a5747154a793a953706276317590975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a73176317590945075407310409771547062 box242_gram122_run32_eq (box242_gram122_run64_eq))

def box242_gram122 : Tree 12 := .close 75 0x40a9a9b797a3a793a9537310a5747154a793a953706276317590975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763175909450754073104097715470627631759094507540731071a470626381506176314031a7507540a18673a4a564658390838163805376437062506164514351863176316531a031603140316310
private theorem box242_gram122_checked : box242_gram122.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram121_left = true :=
  Tree.checkToFrom_close_eq box242_gram122_run (by decide +kernel)

private def box242_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram121_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box242_gram123_run0 : Option (Grid 12) := box242_gram123_run0Rows.map Grid.ofRows
private theorem box242_gram123_run0_eq : (box242_gram121_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box242_gram123_run0 := by decide +kernel

private theorem box242_gram123_run : box242_gram121_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box242_gram123_run0 :=
  box242_gram123_run0_eq

def box242_gram123 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box242_gram123_checked : box242_gram123.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram121_right = true :=
  Tree.checkToFrom_close_eq box242_gram123_run (by decide +kernel)

def box242_gram121 : Tree 12 := .split 21 0x731071a4a75075405061a0314031759065a873a460839853a153a0538053a78150614351653187212130 1 3 (102744804490115) box242_gram122 box242_gram123
private theorem box242_gram121_checked : box242_gram121.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram120_left = true :=
  Tree.checkToFrom_split_eq box242_gram121_run box242_gram121_left_eq box242_gram121_right_eq box242_gram122_checked box242_gram123_checked

private def box242_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram120_right.bind (run (encodedSigns sides) 3 0xa78187212130))).map Grid.toRows)
private def box242_gram124_run0 : Option (Grid 12) := box242_gram124_run0Rows.map Grid.ofRows
private theorem box242_gram124_run0_eq : (box242_gram120_right.bind (run (encodedSigns sides) 3 0xa78187212130)) = box242_gram124_run0 := by decide +kernel

private theorem box242_gram124_run : box242_gram120_right.bind (run (encodedSigns sides) 3 0xa78187212130) = box242_gram124_run0 :=
  box242_gram124_run0_eq

private def box242_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram124_run0 0 0 1 3 (102744804490115) false).map Grid.toRows)
private def box242_gram124_left : Option (Grid 12) := box242_gram124_leftRows.map Grid.ofRows
private theorem box242_gram124_left_eq : splitChild? (encodedSigns sides) box242_gram124_run0 0 0 1 3 (102744804490115) false = box242_gram124_left := by decide +kernel

private def box242_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box242_gram124_run0 0 0 1 3 (102744804490115) true).map Grid.toRows)
private def box242_gram124_right : Option (Grid 12) := box242_gram124_rightRows.map Grid.ofRows
private theorem box242_gram124_right_eq : splitChild? (encodedSigns sides) box242_gram124_run0 0 0 1 3 (102744804490115) true = box242_gram124_right := by decide +kernel

private def box242_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram124_left.bind (run (encodedSigns sides) 32 0x7341713073a470627631731043a673a471a47062638176316431a7507350754043a673a4a1638163a0437062763164314031759043a673a4a5646583a143645143516531603150316310))).map Grid.toRows)
private def box242_gram125_run0 : Option (Grid 12) := box242_gram125_run0Rows.map Grid.ofRows
private theorem box242_gram125_run0_eq : (box242_gram124_left.bind (run (encodedSigns sides) 32 0x7341713073a470627631731043a673a471a47062638176316431a7507350754043a673a4a1638163a0437062763164314031759043a673a4a5646583a143645143516531603150316310)) = box242_gram125_run0 := by decide +kernel

private def box242_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram125_run0.bind (run (encodedSigns sides) 5 0x7341713073a470627631))).map Grid.toRows)
private def box242_gram125_run32 : Option (Grid 12) := box242_gram125_run32Rows.map Grid.ofRows
private theorem box242_gram125_run32_eq : (box242_gram125_run0.bind (run (encodedSigns sides) 5 0x7341713073a470627631)) = box242_gram125_run32 := by decide +kernel

private theorem box242_gram125_run : box242_gram124_left.bind (run (encodedSigns sides) 37 0x7341713073a470627631731043a673a471a47062638176316431a7507350754043a673a4a1638163a0437062763164314031759043a673a4a5646583a143645143516531603150316310) = box242_gram125_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0x7341713073a470627631731043a673a471a47062638176316431a7507350754043a673a4a1638163a0437062763164314031759043a673a4a5646583a143645143516531603150316310 box242_gram125_run0_eq (box242_gram125_run32_eq)

def box242_gram125 : Tree 12 := .close 37 0x7341713073a470627631731043a673a471a47062638176316431a7507350754043a673a4a1638163a0437062763164314031759043a673a4a5646583a143645143516531603150316310
private theorem box242_gram125_checked : box242_gram125.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram124_left = true :=
  Tree.checkToFrom_close_eq box242_gram125_run (by decide +kernel)

private def box242_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box242_gram124_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box242_gram126_run0 : Option (Grid 12) := box242_gram126_run0Rows.map Grid.ofRows
private theorem box242_gram126_run0_eq : (box242_gram124_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box242_gram126_run0 := by decide +kernel

private theorem box242_gram126_run : box242_gram124_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box242_gram126_run0 :=
  box242_gram126_run0_eq

def box242_gram126 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box242_gram126_checked : box242_gram126.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram124_right = true :=
  Tree.checkToFrom_close_eq box242_gram126_run (by decide +kernel)

def box242_gram124 : Tree 12 := .split 3 0xa78187212130 1 3 (102744804490115) box242_gram125 box242_gram126
private theorem box242_gram124_checked : box242_gram124.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram120_right = true :=
  Tree.checkToFrom_split_eq box242_gram124_run box242_gram124_left_eq box242_gram124_right_eq box242_gram125_checked box242_gram126_checked

def box242_gram120 : Tree 12 := .split 17 0x328143a6a863216363813281a186816321633261863163108095a985602121307310 3 5 (-81984110551640) box242_gram121 box242_gram124
private theorem box242_gram120_checked : box242_gram120.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram108_right = true :=
  Tree.checkToFrom_split_eq box242_gram120_run box242_gram120_left_eq box242_gram120_right_eq box242_gram121_checked box242_gram124_checked

def box242_gram108 : Tree 12 := .split 1 0x9853 1 3 (92300478410429) box242_gram109 box242_gram120
theorem box242_gram108_checked : box242_gram108.checkToFrom (encodedSigns sides) (finish box242Bounds) box242_gram94_right = true :=
  Tree.checkToFrom_split_eq box242_gram108_run box242_gram108_left_eq box242_gram108_right_eq box242_gram109_checked box242_gram120_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
