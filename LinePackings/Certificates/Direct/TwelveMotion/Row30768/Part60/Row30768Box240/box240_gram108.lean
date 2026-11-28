module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box240.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box240.Bounds

/-! # Motion replay on coherence interval 240
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box240_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram94_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box240_gram108_run0 : Option (Grid 12) := box240_gram108_run0Rows.map Grid.ofRows
private theorem box240_gram108_run0_eq : (box240_gram94_right.bind (run (encodedSigns sides) 1 0x9853)) = box240_gram108_run0 := by decide +kernel

private theorem box240_gram108_run : box240_gram94_right.bind (run (encodedSigns sides) 1 0x9853) = box240_gram108_run0 :=
  box240_gram108_run0_eq

private def box240_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram108_run0 0 0 1 3 (92260253488976) false).map Grid.toRows)
private def box240_gram108_left : Option (Grid 12) := box240_gram108_leftRows.map Grid.ofRows
private theorem box240_gram108_left_eq : splitChild? (encodedSigns sides) box240_gram108_run0 0 0 1 3 (92260253488976) false = box240_gram108_left := by decide +kernel

private def box240_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram108_run0 0 0 1 3 (92260253488976) true).map Grid.toRows)
private def box240_gram108_right : Option (Grid 12) := box240_gram108_rightRows.map Grid.ofRows
private theorem box240_gram108_right_eq : splitChild? (encodedSigns sides) box240_gram108_run0 0 0 1 3 (92260253488976) true = box240_gram108_right := by decide +kernel

private def box240_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram108_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031))).map Grid.toRows)
private def box240_gram109_run0 : Option (Grid 12) := box240_gram109_run0Rows.map Grid.ofRows
private theorem box240_gram109_run0_eq : (box240_gram108_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031)) = box240_gram109_run0 := by decide +kernel

private theorem box240_gram109_run : box240_gram108_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031) = box240_gram109_run0 :=
  box240_gram109_run0_eq

private def box240_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram109_run0 0 0 3 5 (-81966020358133) false).map Grid.toRows)
private def box240_gram109_left : Option (Grid 12) := box240_gram109_leftRows.map Grid.ofRows
private theorem box240_gram109_left_eq : splitChild? (encodedSigns sides) box240_gram109_run0 0 0 3 5 (-81966020358133) false = box240_gram109_left := by decide +kernel

private def box240_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram109_run0 0 0 3 5 (-81966020358133) true).map Grid.toRows)
private def box240_gram109_right : Option (Grid 12) := box240_gram109_rightRows.map Grid.ofRows
private theorem box240_gram109_right_eq : splitChild? (encodedSigns sides) box240_gram109_run0 0 0 3 5 (-81966020358133) true = box240_gram109_right := by decide +kernel

private def box240_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153))).map Grid.toRows)
private def box240_gram110_run0 : Option (Grid 12) := box240_gram110_run0Rows.map Grid.ofRows
private theorem box240_gram110_run0_eq : (box240_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153)) = box240_gram110_run0 := by decide +kernel

private theorem box240_gram110_run : box240_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153) = box240_gram110_run0 :=
  box240_gram110_run0_eq

private def box240_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram110_run0 0 0 1 3 (81800269669648) false).map Grid.toRows)
private def box240_gram110_left : Option (Grid 12) := box240_gram110_leftRows.map Grid.ofRows
private theorem box240_gram110_left_eq : splitChild? (encodedSigns sides) box240_gram110_run0 0 0 1 3 (81800269669648) false = box240_gram110_left := by decide +kernel

private def box240_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram110_run0 0 0 1 3 (81800269669648) true).map Grid.toRows)
private def box240_gram110_right : Option (Grid 12) := box240_gram110_rightRows.map Grid.ofRows
private theorem box240_gram110_right_eq : splitChild? (encodedSigns sides) box240_gram110_run0 0 0 1 3 (81800269669648) true = box240_gram110_right := by decide +kernel

private def box240_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram110_left.bind (run (encodedSigns sides) 32 0xb3a943a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a471547082873175316431403143a673a47154643143a66381a73164317590819573a473949083a16391538053435150316310))).map Grid.toRows)
private def box240_gram111_run0 : Option (Grid 12) := box240_gram111_run0Rows.map Grid.ofRows
private theorem box240_gram111_run0_eq : (box240_gram110_left.bind (run (encodedSigns sides) 32 0xb3a943a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a471547082873175316431403143a673a47154643143a66381a73164317590819573a473949083a16391538053435150316310)) = box240_gram111_run0 := by decide +kernel

private def box240_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram111_run0.bind (run (encodedSigns sides) 32 0xb3a943a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a95370828731))).map Grid.toRows)
private def box240_gram111_run32 : Option (Grid 12) := box240_gram111_run32Rows.map Grid.ofRows
private theorem box240_gram111_run32_eq : (box240_gram111_run0.bind (run (encodedSigns sides) 32 0xb3a943a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a95370828731)) = box240_gram111_run32 := by decide +kernel

private def box240_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram111_run32.bind (run (encodedSigns sides) 11 0xb3a943a6819573a4a5747154a7939173a95370826381))).map Grid.toRows)
private def box240_gram111_run64 : Option (Grid 12) := box240_gram111_run64Rows.map Grid.ofRows
private theorem box240_gram111_run64_eq : (box240_gram111_run32.bind (run (encodedSigns sides) 11 0xb3a943a6819573a4a5747154a7939173a95370826381)) = box240_gram111_run64 := by decide +kernel

private theorem box240_gram111_run : box240_gram110_left.bind (run (encodedSigns sides) 75 0xb3a943a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a471547082873175316431403143a673a47154643143a66381a73164317590819573a473949083a16391538053435150316310) = box240_gram111_run64 :=
  run_from_eq (encodedSigns sides) 32 43 0xb3a943a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a471547082873175316431403143a673a47154643143a66381a73164317590819573a473949083a16391538053435150316310 box240_gram111_run0_eq (run_from_eq (encodedSigns sides) 32 11 0xb3a943a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a95370828731 box240_gram111_run32_eq (box240_gram111_run64_eq))

private def box240_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram111_run64 0 0 3 5 (-87212587336645) false).map Grid.toRows)
private def box240_gram111_left : Option (Grid 12) := box240_gram111_leftRows.map Grid.ofRows
private theorem box240_gram111_left_eq : splitChild? (encodedSigns sides) box240_gram111_run64 0 0 3 5 (-87212587336645) false = box240_gram111_left := by decide +kernel

private def box240_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram111_run64 0 0 3 5 (-87212587336645) true).map Grid.toRows)
private def box240_gram111_right : Option (Grid 12) := box240_gram111_rightRows.map Grid.ofRows
private theorem box240_gram111_right_eq : splitChild? (encodedSigns sides) box240_gram111_run64 0 0 3 5 (-87212587336645) true = box240_gram111_right := by decide +kernel

private def box240_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram111_left.bind (run (encodedSigns sides) 32 0xb197b186b8a5a574715497a375a3a893a793a9538672763197b0b5907590731097bab0a9a5747154a7938793a953a0537082b071b0618731759075407310b1a8b18673a4a5747154a793a95370828672b8916381873176314031759075407310b8a9b1a843a6819573a4a5747154b893a893a7939083a953985391538053a14370826381873175316431503140317540))).map Grid.toRows)
private def box240_gram112_run0 : Option (Grid 12) := box240_gram112_run0Rows.map Grid.ofRows
private theorem box240_gram112_run0_eq : (box240_gram111_left.bind (run (encodedSigns sides) 32 0xb197b186b8a5a574715497a375a3a893a793a9538672763197b0b5907590731097bab0a9a5747154a7938793a953a0537082b071b0618731759075407310b1a8b18673a4a5747154a793a95370828672b8916381873176314031759075407310b8a9b1a843a6819573a4a5747154b893a893a7939083a953985391538053a14370826381873175316431503140317540)) = box240_gram112_run0 := by decide +kernel

private def box240_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram112_run0.bind (run (encodedSigns sides) 32 0xb197b186b8a5a574715497a375a3a893a793a9538672763197b0b5907590731097bab0a9a5747154a7938793a953a0537082b071b0618731759075407310b1a8b18673a4a5747154a793a95370828672))).map Grid.toRows)
private def box240_gram112_run32 : Option (Grid 12) := box240_gram112_run32Rows.map Grid.ofRows
private theorem box240_gram112_run32_eq : (box240_gram112_run0.bind (run (encodedSigns sides) 32 0xb197b186b8a5a574715497a375a3a893a793a9538672763197b0b5907590731097bab0a9a5747154a7938793a953a0537082b071b0618731759075407310b1a8b18673a4a5747154a793a95370828672)) = box240_gram112_run32 := by decide +kernel

private def box240_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram112_run32.bind (run (encodedSigns sides) 8 0xb197b186b8a5a574715497a375a3a893))).map Grid.toRows)
private def box240_gram112_run64 : Option (Grid 12) := box240_gram112_run64Rows.map Grid.ofRows
private theorem box240_gram112_run64_eq : (box240_gram112_run32.bind (run (encodedSigns sides) 8 0xb197b186b8a5a574715497a375a3a893)) = box240_gram112_run64 := by decide +kernel

private theorem box240_gram112_run : box240_gram111_left.bind (run (encodedSigns sides) 72 0xb197b186b8a5a574715497a375a3a893a793a9538672763197b0b5907590731097bab0a9a5747154a7938793a953a0537082b071b0618731759075407310b1a8b18673a4a5747154a793a95370828672b8916381873176314031759075407310b8a9b1a843a6819573a4a5747154b893a893a7939083a953985391538053a14370826381873175316431503140317540) = box240_gram112_run64 :=
  run_from_eq (encodedSigns sides) 32 40 0xb197b186b8a5a574715497a375a3a893a793a9538672763197b0b5907590731097bab0a9a5747154a7938793a953a0537082b071b0618731759075407310b1a8b18673a4a5747154a793a95370828672b8916381873176314031759075407310b8a9b1a843a6819573a4a5747154b893a893a7939083a953985391538053a14370826381873175316431503140317540 box240_gram112_run0_eq (run_from_eq (encodedSigns sides) 32 8 0xb197b186b8a5a574715497a375a3a893a793a9538672763197b0b5907590731097bab0a9a5747154a7938793a953a0537082b071b0618731759075407310b1a8b18673a4a5747154a793a95370828672 box240_gram112_run32_eq (box240_gram112_run64_eq))

def box240_gram112 : Tree 12 := .close 72 0xb197b186b8a5a574715497a375a3a893a793a9538672763197b0b5907590731097bab0a9a5747154a7938793a953a0537082b071b0618731759075407310b1a8b18673a4a5747154a793a95370828672b8916381873176314031759075407310b8a9b1a843a6819573a4a5747154b893a893a7939083a953985391538053a14370826381873175316431503140317540
private theorem box240_gram112_checked : box240_gram112.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram111_left = true :=
  Tree.checkToFrom_close_eq box240_gram112_run (by decide +kernel)

private def box240_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram111_right.bind (run (encodedSigns sides) 14 0x743143703170713073107154708287317531819573a4915380534351))).map Grid.toRows)
private def box240_gram113_run0 : Option (Grid 12) := box240_gram113_run0Rows.map Grid.ofRows
private theorem box240_gram113_run0_eq : (box240_gram111_right.bind (run (encodedSigns sides) 14 0x743143703170713073107154708287317531819573a4915380534351)) = box240_gram113_run0 := by decide +kernel

private theorem box240_gram113_run : box240_gram111_right.bind (run (encodedSigns sides) 14 0x743143703170713073107154708287317531819573a4915380534351) = box240_gram113_run0 :=
  box240_gram113_run0_eq

def box240_gram113 : Tree 12 := .close 14 0x743143703170713073107154708287317531819573a4915380534351
private theorem box240_gram113_checked : box240_gram113.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram111_right = true :=
  Tree.checkToFrom_close_eq box240_gram113_run (by decide +kernel)

def box240_gram111 : Tree 12 := .split 75 0xb3a943a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a9537082638187317531643140317540731043a6819573a4a5747154a7939173a953708287317531643140317540731043a673a471547082873175316431403143a673a47154643143a66381a73164317590819573a473949083a16391538053435150316310 3 5 (-87212587336645) box240_gram112 box240_gram113
private theorem box240_gram111_checked : box240_gram111.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram110_left = true :=
  Tree.checkToFrom_split_eq box240_gram111_run box240_gram111_left_eq box240_gram111_right_eq box240_gram112_checked box240_gram113_checked

private def box240_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram110_right.bind (run (encodedSigns sides) 32 0xa5747154a7937062763175907540731071547062763175907540731071547062763175907540731073a47154a95370627631403175907540731043a6a5647154706276316431759075407310715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4719470627631643140319450731043a673a47194706276316531643160314031a750945043a673947154638164314031759073a4908391538153a053805363814351a731503173106310))).map Grid.toRows)
private def box240_gram114_run0 : Option (Grid 12) := box240_gram114_run0Rows.map Grid.ofRows
private theorem box240_gram114_run0_eq : (box240_gram110_right.bind (run (encodedSigns sides) 32 0xa5747154a7937062763175907540731071547062763175907540731071547062763175907540731073a47154a95370627631403175907540731043a6a5647154706276316431759075407310715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4719470627631643140319450731043a673a47194706276316531643160314031a750945043a673947154638164314031759073a4908391538153a053805363814351a731503173106310)) = box240_gram114_run0 := by decide +kernel

private def box240_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram114_run0.bind (run (encodedSigns sides) 32 0xa5747154a7937062763175907540731071547062763175907540731071547062763175907540731073a47154a95370627631403175907540731043a6a5647154706276316431759075407310715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a471947062763164314031))).map Grid.toRows)
private def box240_gram114_run32 : Option (Grid 12) := box240_gram114_run32Rows.map Grid.ofRows
private theorem box240_gram114_run32_eq : (box240_gram114_run0.bind (run (encodedSigns sides) 32 0xa5747154a7937062763175907540731071547062763175907540731071547062763175907540731073a47154a95370627631403175907540731043a6a5647154706276316431759075407310715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a471947062763164314031)) = box240_gram114_run32 := by decide +kernel

private def box240_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram114_run32.bind (run (encodedSigns sides) 32 0xa5747154a7937062763175907540731071547062763175907540731071547062763175907540731073a47154a95370627631403175907540731043a6a56471547062763164317590))).map Grid.toRows)
private def box240_gram114_run64 : Option (Grid 12) := box240_gram114_run64Rows.map Grid.ofRows
private theorem box240_gram114_run64_eq : (box240_gram114_run32.bind (run (encodedSigns sides) 32 0xa5747154a7937062763175907540731071547062763175907540731071547062763175907540731073a47154a95370627631403175907540731043a6a56471547062763164317590)) = box240_gram114_run64 := by decide +kernel

private def box240_gram114_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram114_run64.bind (run (encodedSigns sides) 4 0xa5747154a7937062))).map Grid.toRows)
private def box240_gram114_run96 : Option (Grid 12) := box240_gram114_run96Rows.map Grid.ofRows
private theorem box240_gram114_run96_eq : (box240_gram114_run64.bind (run (encodedSigns sides) 4 0xa5747154a7937062)) = box240_gram114_run96 := by decide +kernel

private theorem box240_gram114_run : box240_gram110_right.bind (run (encodedSigns sides) 100 0xa5747154a7937062763175907540731071547062763175907540731071547062763175907540731073a47154a95370627631403175907540731043a6a5647154706276316431759075407310715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4719470627631643140319450731043a673a47194706276316531643160314031a750945043a673947154638164314031759073a4908391538153a053805363814351a731503173106310) = box240_gram114_run96 :=
  run_from_eq (encodedSigns sides) 32 68 0xa5747154a7937062763175907540731071547062763175907540731071547062763175907540731073a47154a95370627631403175907540731043a6a5647154706276316431759075407310715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4719470627631643140319450731043a673a47194706276316531643160314031a750945043a673947154638164314031759073a4908391538153a053805363814351a731503173106310 box240_gram114_run0_eq (run_from_eq (encodedSigns sides) 32 36 0xa5747154a7937062763175907540731071547062763175907540731071547062763175907540731073a47154a95370627631403175907540731043a6a5647154706276316431759075407310715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a471947062763164314031 box240_gram114_run32_eq (run_from_eq (encodedSigns sides) 32 4 0xa5747154a7937062763175907540731071547062763175907540731071547062763175907540731073a47154a95370627631403175907540731043a6a56471547062763164317590 box240_gram114_run64_eq (box240_gram114_run96_eq)))

private def box240_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram114_run96 0 0 3 5 (-87212587336645) false).map Grid.toRows)
private def box240_gram114_left : Option (Grid 12) := box240_gram114_leftRows.map Grid.ofRows
private theorem box240_gram114_left_eq : splitChild? (encodedSigns sides) box240_gram114_run96 0 0 3 5 (-87212587336645) false = box240_gram114_left := by decide +kernel

private def box240_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram114_run96 0 0 3 5 (-87212587336645) true).map Grid.toRows)
private def box240_gram114_right : Option (Grid 12) := box240_gram114_rightRows.map Grid.ofRows
private theorem box240_gram114_right_eq : splitChild? (encodedSigns sides) box240_gram114_run96 0 0 3 5 (-87212587336645) true = box240_gram114_right := by decide +kernel

private def box240_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram114_left.bind (run (encodedSigns sides) 32 0xa593a973a953731097ba73bab3a9a9b7a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310))).map Grid.toRows)
private def box240_gram115_run0 : Option (Grid 12) := box240_gram115_run0Rows.map Grid.ofRows
private theorem box240_gram115_run0_eq : (box240_gram114_left.bind (run (encodedSigns sides) 32 0xa593a973a953731097ba73bab3a9a9b7a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310)) = box240_gram115_run0 := by decide +kernel

private def box240_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram115_run0.bind (run (encodedSigns sides) 13 0xa593a973a953731097ba73bab3a9a9b7a5747154a793a9537082))).map Grid.toRows)
private def box240_gram115_run32 : Option (Grid 12) := box240_gram115_run32Rows.map Grid.ofRows
private theorem box240_gram115_run32_eq : (box240_gram115_run0.bind (run (encodedSigns sides) 13 0xa593a973a953731097ba73bab3a9a9b7a5747154a793a9537082)) = box240_gram115_run32 := by decide +kernel

private theorem box240_gram115_run : box240_gram114_left.bind (run (encodedSigns sides) 45 0xa593a973a953731097ba73bab3a9a9b7a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310) = box240_gram115_run32 :=
  run_from_eq (encodedSigns sides) 32 13 0xa593a973a953731097ba73bab3a9a9b7a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310 box240_gram115_run0_eq (box240_gram115_run32_eq)

def box240_gram115 : Tree 12 := .close 45 0xa593a973a953731097ba73bab3a9a9b7a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310
private theorem box240_gram115_checked : box240_gram115.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram114_left = true :=
  Tree.checkToFrom_close_eq box240_gram115_run (by decide +kernel)

private def box240_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram114_right.bind (run (encodedSigns sides) 11 0x73417130731043a670828731643173a4815380534351))).map Grid.toRows)
private def box240_gram116_run0 : Option (Grid 12) := box240_gram116_run0Rows.map Grid.ofRows
private theorem box240_gram116_run0_eq : (box240_gram114_right.bind (run (encodedSigns sides) 11 0x73417130731043a670828731643173a4815380534351)) = box240_gram116_run0 := by decide +kernel

private theorem box240_gram116_run : box240_gram114_right.bind (run (encodedSigns sides) 11 0x73417130731043a670828731643173a4815380534351) = box240_gram116_run0 :=
  box240_gram116_run0_eq

def box240_gram116 : Tree 12 := .close 11 0x73417130731043a670828731643173a4815380534351
private theorem box240_gram116_checked : box240_gram116.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram114_right = true :=
  Tree.checkToFrom_close_eq box240_gram116_run (by decide +kernel)

def box240_gram114 : Tree 12 := .split 100 0xa5747154a7937062763175907540731071547062763175907540731071547062763175907540731073a47154a95370627631403175907540731043a6a5647154706276316431759075407310715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4719470627631643140319450731043a673a47194706276316531643160314031a750945043a673947154638164314031759073a4908391538153a053805363814351a731503173106310 3 5 (-87212587336645) box240_gram115 box240_gram116
private theorem box240_gram114_checked : box240_gram114.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram110_right = true :=
  Tree.checkToFrom_split_eq box240_gram114_run box240_gram114_left_eq box240_gram114_right_eq box240_gram115_checked box240_gram116_checked

def box240_gram110 : Tree 12 := .split 3 0x918398538153 1 3 (81800269669648) box240_gram111 box240_gram114
private theorem box240_gram110_checked : box240_gram110.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram109_left = true :=
  Tree.checkToFrom_split_eq box240_gram110_run box240_gram110_left_eq box240_gram110_right_eq box240_gram111_checked box240_gram114_checked

private def box240_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram109_right.bind (run (encodedSigns sides) 16 0x43a673a4643143a66381a7316431759073a4a794739491839083985381534351))).map Grid.toRows)
private def box240_gram117_run0 : Option (Grid 12) := box240_gram117_run0Rows.map Grid.ofRows
private theorem box240_gram117_run0_eq : (box240_gram109_right.bind (run (encodedSigns sides) 16 0x43a673a4643143a66381a7316431759073a4a794739491839083985381534351)) = box240_gram117_run0 := by decide +kernel

private theorem box240_gram117_run : box240_gram109_right.bind (run (encodedSigns sides) 16 0x43a673a4643143a66381a7316431759073a4a794739491839083985381534351) = box240_gram117_run0 :=
  box240_gram117_run0_eq

private def box240_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram117_run0 0 0 1 3 (81800269669648) false).map Grid.toRows)
private def box240_gram117_left : Option (Grid 12) := box240_gram117_leftRows.map Grid.ofRows
private theorem box240_gram117_left_eq : splitChild? (encodedSigns sides) box240_gram117_run0 0 0 1 3 (81800269669648) false = box240_gram117_left := by decide +kernel

private def box240_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram117_run0 0 0 1 3 (81800269669648) true).map Grid.toRows)
private def box240_gram117_right : Option (Grid 12) := box240_gram117_rightRows.map Grid.ofRows
private theorem box240_gram117_right_eq : splitChild? (encodedSigns sides) box240_gram117_run0 0 0 1 3 (81800269669648) true = box240_gram117_right := by decide +kernel

private def box240_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram117_left.bind (run (encodedSigns sides) 30 0x90a7a9b6a7b6968390838053a943a643a043708286725041a731873176316431403143a6819573a463a4739471549153805343517531643150316310))).map Grid.toRows)
private def box240_gram118_run0 : Option (Grid 12) := box240_gram118_run0Rows.map Grid.ofRows
private theorem box240_gram118_run0_eq : (box240_gram117_left.bind (run (encodedSigns sides) 30 0x90a7a9b6a7b6968390838053a943a643a043708286725041a731873176316431403143a6819573a463a4739471549153805343517531643150316310)) = box240_gram118_run0 := by decide +kernel

private theorem box240_gram118_run : box240_gram117_left.bind (run (encodedSigns sides) 30 0x90a7a9b6a7b6968390838053a943a643a043708286725041a731873176316431403143a6819573a463a4739471549153805343517531643150316310) = box240_gram118_run0 :=
  box240_gram118_run0_eq

def box240_gram118 : Tree 12 := .close 30 0x90a7a9b6a7b6968390838053a943a643a043708286725041a731873176316431403143a6819573a463a4739471549153805343517531643150316310
private theorem box240_gram118_checked : box240_gram118.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram117_left = true :=
  Tree.checkToFrom_close_eq box240_gram118_run (by decide +kernel)

private def box240_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram117_right.bind (run (encodedSigns sides) 26 0x73417130731043a673a471547082873175316431759043a6819573a47154879390839153805363814351a7317531643150316310))).map Grid.toRows)
private def box240_gram119_run0 : Option (Grid 12) := box240_gram119_run0Rows.map Grid.ofRows
private theorem box240_gram119_run0_eq : (box240_gram117_right.bind (run (encodedSigns sides) 26 0x73417130731043a673a471547082873175316431759043a6819573a47154879390839153805363814351a7317531643150316310)) = box240_gram119_run0 := by decide +kernel

private theorem box240_gram119_run : box240_gram117_right.bind (run (encodedSigns sides) 26 0x73417130731043a673a471547082873175316431759043a6819573a47154879390839153805363814351a7317531643150316310) = box240_gram119_run0 :=
  box240_gram119_run0_eq

def box240_gram119 : Tree 12 := .close 26 0x73417130731043a673a471547082873175316431759043a6819573a47154879390839153805363814351a7317531643150316310
private theorem box240_gram119_checked : box240_gram119.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram117_right = true :=
  Tree.checkToFrom_close_eq box240_gram119_run (by decide +kernel)

def box240_gram117 : Tree 12 := .split 16 0x43a673a4643143a66381a7316431759073a4a794739491839083985381534351 1 3 (81800269669648) box240_gram118 box240_gram119
private theorem box240_gram117_checked : box240_gram117.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram109_right = true :=
  Tree.checkToFrom_split_eq box240_gram117_run box240_gram117_left_eq box240_gram117_right_eq box240_gram118_checked box240_gram119_checked

def box240_gram109 : Tree 12 := .split 7 0x6310a98560838053631080955031 3 5 (-81966020358133) box240_gram110 box240_gram117
private theorem box240_gram109_checked : box240_gram109.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram108_left = true :=
  Tree.checkToFrom_split_eq box240_gram109_run box240_gram109_left_eq box240_gram109_right_eq box240_gram110_checked box240_gram117_checked

private def box240_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram108_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1868163863163108095a985602121307310))).map Grid.toRows)
private def box240_gram120_run0 : Option (Grid 12) := box240_gram120_run0Rows.map Grid.ofRows
private theorem box240_gram120_run0_eq : (box240_gram108_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1868163863163108095a985602121307310)) = box240_gram120_run0 := by decide +kernel

private theorem box240_gram120_run : box240_gram108_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1868163863163108095a985602121307310) = box240_gram120_run0 :=
  box240_gram120_run0_eq

private def box240_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram120_run0 0 0 3 5 (-81966020358133) false).map Grid.toRows)
private def box240_gram120_left : Option (Grid 12) := box240_gram120_leftRows.map Grid.ofRows
private theorem box240_gram120_left_eq : splitChild? (encodedSigns sides) box240_gram120_run0 0 0 3 5 (-81966020358133) false = box240_gram120_left := by decide +kernel

private def box240_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram120_run0 0 0 3 5 (-81966020358133) true).map Grid.toRows)
private def box240_gram120_right : Option (Grid 12) := box240_gram120_rightRows.map Grid.ofRows
private theorem box240_gram120_right_eq : splitChild? (encodedSigns sides) box240_gram120_run0 0 0 3 5 (-81966020358133) true = box240_gram120_right := by decide +kernel

private def box240_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram120_left.bind (run (encodedSigns sides) 21 0x731071a47590a75075405061a0314031759065a873a4a89390836083a9539853a153a053805343516531))).map Grid.toRows)
private def box240_gram121_run0 : Option (Grid 12) := box240_gram121_run0Rows.map Grid.ofRows
private theorem box240_gram121_run0_eq : (box240_gram120_left.bind (run (encodedSigns sides) 21 0x731071a47590a75075405061a0314031759065a873a4a89390836083a9539853a153a053805343516531)) = box240_gram121_run0 := by decide +kernel

private theorem box240_gram121_run : box240_gram120_left.bind (run (encodedSigns sides) 21 0x731071a47590a75075405061a0314031759065a873a4a89390836083a9539853a153a053805343516531) = box240_gram121_run0 :=
  box240_gram121_run0_eq

private def box240_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram121_run0 0 0 1 3 (102720237308304) false).map Grid.toRows)
private def box240_gram121_left : Option (Grid 12) := box240_gram121_leftRows.map Grid.ofRows
private theorem box240_gram121_left_eq : splitChild? (encodedSigns sides) box240_gram121_run0 0 0 1 3 (102720237308304) false = box240_gram121_left := by decide +kernel

private def box240_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram121_run0 0 0 1 3 (102720237308304) true).map Grid.toRows)
private def box240_gram121_right : Option (Grid 12) := box240_gram121_rightRows.map Grid.ofRows
private theorem box240_gram121_right_eq : splitChild? (encodedSigns sides) box240_gram121_run0 0 0 1 3 (102720237308304) true = box240_gram121_right := by decide +kernel

private def box240_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram121_left.bind (run (encodedSigns sides) 32 0x739575a4a574a75475a3a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a47154706250617631759094507540731043a671a4658370626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310))).map Grid.toRows)
private def box240_gram122_run0 : Option (Grid 12) := box240_gram122_run0Rows.map Grid.ofRows
private theorem box240_gram122_run0_eq : (box240_gram121_left.bind (run (encodedSigns sides) 32 0x739575a4a574a75475a3a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a47154706250617631759094507540731043a671a4658370626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310)) = box240_gram122_run0 := by decide +kernel

private def box240_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram122_run0.bind (run (encodedSigns sides) 32 0x739575a4a574a75475a3a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a4715470625061))).map Grid.toRows)
private def box240_gram122_run32 : Option (Grid 12) := box240_gram122_run32Rows.map Grid.ofRows
private theorem box240_gram122_run32_eq : (box240_gram122_run0.bind (run (encodedSigns sides) 32 0x739575a4a574a75475a3a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a4715470625061)) = box240_gram122_run32 := by decide +kernel

private def box240_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram122_run32.bind (run (encodedSigns sides) 21 0x739575a4a574a75475a3a793a593a973a953759097507540731073a5a5747154a793a953706276317590))).map Grid.toRows)
private def box240_gram122_run64 : Option (Grid 12) := box240_gram122_run64Rows.map Grid.ofRows
private theorem box240_gram122_run64_eq : (box240_gram122_run32.bind (run (encodedSigns sides) 21 0x739575a4a574a75475a3a793a593a973a953759097507540731073a5a5747154a793a953706276317590)) = box240_gram122_run64 := by decide +kernel

private theorem box240_gram122_run : box240_gram121_left.bind (run (encodedSigns sides) 85 0x739575a4a574a75475a3a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a47154706250617631759094507540731043a671a4658370626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310) = box240_gram122_run64 :=
  run_from_eq (encodedSigns sides) 32 53 0x739575a4a574a75475a3a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a47154706250617631759094507540731043a671a4658370626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310 box240_gram122_run0_eq (run_from_eq (encodedSigns sides) 32 21 0x739575a4a574a75475a3a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a4715470625061 box240_gram122_run32_eq (box240_gram122_run64_eq))

def box240_gram122 : Tree 12 := .close 85 0x739575a4a574a75475a3a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a47154706250617631759094507540731043a671a4658370626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310
private theorem box240_gram122_checked : box240_gram122.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram121_left = true :=
  Tree.checkToFrom_close_eq box240_gram122_run (by decide +kernel)

private def box240_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram121_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box240_gram123_run0 : Option (Grid 12) := box240_gram123_run0Rows.map Grid.ofRows
private theorem box240_gram123_run0_eq : (box240_gram121_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box240_gram123_run0 := by decide +kernel

private theorem box240_gram123_run : box240_gram121_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box240_gram123_run0 :=
  box240_gram123_run0_eq

def box240_gram123 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box240_gram123_checked : box240_gram123.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram121_right = true :=
  Tree.checkToFrom_close_eq box240_gram123_run (by decide +kernel)

def box240_gram121 : Tree 12 := .split 21 0x731071a47590a75075405061a0314031759065a873a4a89390836083a9539853a153a053805343516531 1 3 (102720237308304) box240_gram122 box240_gram123
private theorem box240_gram121_checked : box240_gram121.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram120_left = true :=
  Tree.checkToFrom_split_eq box240_gram121_run box240_gram121_left_eq box240_gram121_right_eq box240_gram122_checked box240_gram123_checked

private theorem box240_gram124_run : box240_gram120_right.bind (run (encodedSigns sides) 0 0x0) = box240_gram120_right :=
  run_from_zero (encodedSigns sides) 0 box240_gram120_right

private def box240_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram120_right 0 0 1 3 (102720237308304) false).map Grid.toRows)
private def box240_gram124_left : Option (Grid 12) := box240_gram124_leftRows.map Grid.ofRows
private theorem box240_gram124_left_eq : splitChild? (encodedSigns sides) box240_gram120_right 0 0 1 3 (102720237308304) false = box240_gram124_left := by decide +kernel

private def box240_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram120_right 0 0 1 3 (102720237308304) true).map Grid.toRows)
private def box240_gram124_right : Option (Grid 12) := box240_gram124_rightRows.map Grid.ofRows
private theorem box240_gram124_right_eq : splitChild? (encodedSigns sides) box240_gram120_right 0 0 1 3 (102720237308304) true = box240_gram124_right := by decide +kernel

private def box240_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram124_left.bind (run (encodedSigns sides) 27 0x73417130731073a47062764376316431a7507350754043a673a47062763164314031759043a673a4a043645143516531603150316310))).map Grid.toRows)
private def box240_gram125_run0 : Option (Grid 12) := box240_gram125_run0Rows.map Grid.ofRows
private theorem box240_gram125_run0_eq : (box240_gram124_left.bind (run (encodedSigns sides) 27 0x73417130731073a47062764376316431a7507350754043a673a47062763164314031759043a673a4a043645143516531603150316310)) = box240_gram125_run0 := by decide +kernel

private theorem box240_gram125_run : box240_gram124_left.bind (run (encodedSigns sides) 27 0x73417130731073a47062764376316431a7507350754043a673a47062763164314031759043a673a4a043645143516531603150316310) = box240_gram125_run0 :=
  box240_gram125_run0_eq

def box240_gram125 : Tree 12 := .close 27 0x73417130731073a47062764376316431a7507350754043a673a47062763164314031759043a673a4a043645143516531603150316310
private theorem box240_gram125_checked : box240_gram125.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram124_left = true :=
  Tree.checkToFrom_close_eq box240_gram125_run (by decide +kernel)

private def box240_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram124_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box240_gram126_run0 : Option (Grid 12) := box240_gram126_run0Rows.map Grid.ofRows
private theorem box240_gram126_run0_eq : (box240_gram124_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box240_gram126_run0 := by decide +kernel

private theorem box240_gram126_run : box240_gram124_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box240_gram126_run0 :=
  box240_gram126_run0_eq

def box240_gram126 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box240_gram126_checked : box240_gram126.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram124_right = true :=
  Tree.checkToFrom_close_eq box240_gram126_run (by decide +kernel)

def box240_gram124 : Tree 12 := .split 0 0x0 1 3 (102720237308304) box240_gram125 box240_gram126
private theorem box240_gram124_checked : box240_gram124.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram120_right = true :=
  Tree.checkToFrom_split_eq box240_gram124_run box240_gram124_left_eq box240_gram124_right_eq box240_gram125_checked box240_gram126_checked

def box240_gram120 : Tree 12 := .split 12 0x43a66381a731a1868163863163108095a985602121307310 3 5 (-81966020358133) box240_gram121 box240_gram124
private theorem box240_gram120_checked : box240_gram120.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram108_right = true :=
  Tree.checkToFrom_split_eq box240_gram120_run box240_gram120_left_eq box240_gram120_right_eq box240_gram121_checked box240_gram124_checked

def box240_gram108 : Tree 12 := .split 1 0x9853 1 3 (92260253488976) box240_gram109 box240_gram120
theorem box240_gram108_checked : box240_gram108.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram94_right = true :=
  Tree.checkToFrom_split_eq box240_gram108_run box240_gram108_left_eq box240_gram108_right_eq box240_gram109_checked box240_gram120_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
