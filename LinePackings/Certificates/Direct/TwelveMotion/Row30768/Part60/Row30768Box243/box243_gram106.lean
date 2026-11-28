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

private def box243_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram92_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box243_gram106_run0 : Option (Grid 12) := box243_gram106_run0Rows.map Grid.ofRows
private theorem box243_gram106_run0_eq : (box243_gram92_right.bind (run (encodedSigns sides) 1 0x9853)) = box243_gram106_run0 := by decide +kernel

private theorem box243_gram106_run : box243_gram92_right.bind (run (encodedSigns sides) 1 0x9853) = box243_gram106_run0 :=
  box243_gram106_run0_eq

private def box243_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram106_run0 0 0 1 3 (92320567209386) false).map Grid.toRows)
private def box243_gram106_left : Option (Grid 12) := box243_gram106_leftRows.map Grid.ofRows
private theorem box243_gram106_left_eq : splitChild? (encodedSigns sides) box243_gram106_run0 0 0 1 3 (92320567209386) false = box243_gram106_left := by decide +kernel

private def box243_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram106_run0 0 0 1 3 (92320567209386) true).map Grid.toRows)
private def box243_gram106_right : Option (Grid 12) := box243_gram106_rightRows.map Grid.ofRows
private theorem box243_gram106_right_eq : splitChild? (encodedSigns sides) box243_gram106_run0 0 0 1 3 (92320567209386) true = box243_gram106_right := by decide +kernel

private def box243_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram106_left.bind (run (encodedSigns sides) 7 0x6310608380538095a98550316310))).map Grid.toRows)
private def box243_gram107_run0 : Option (Grid 12) := box243_gram107_run0Rows.map Grid.ofRows
private theorem box243_gram107_run0_eq : (box243_gram106_left.bind (run (encodedSigns sides) 7 0x6310608380538095a98550316310)) = box243_gram107_run0 := by decide +kernel

private theorem box243_gram107_run : box243_gram106_left.bind (run (encodedSigns sides) 7 0x6310608380538095a98550316310) = box243_gram107_run0 :=
  box243_gram107_run0_eq

private def box243_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram107_run0 0 0 3 5 (-81993135231786) false).map Grid.toRows)
private def box243_gram107_left : Option (Grid 12) := box243_gram107_leftRows.map Grid.ofRows
private theorem box243_gram107_left_eq : splitChild? (encodedSigns sides) box243_gram107_run0 0 0 3 5 (-81993135231786) false = box243_gram107_left := by decide +kernel

private def box243_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram107_run0 0 0 3 5 (-81993135231786) true).map Grid.toRows)
private def box243_gram107_right : Option (Grid 12) := box243_gram107_rightRows.map Grid.ofRows
private theorem box243_gram107_right_eq : splitChild? (encodedSigns sides) box243_gram107_run0 0 0 3 5 (-81993135231786) true = box243_gram107_right := by decide +kernel

private def box243_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram107_left.bind (run (encodedSigns sides) 5 0x918398538153a0534351))).map Grid.toRows)
private def box243_gram108_run0 : Option (Grid 12) := box243_gram108_run0Rows.map Grid.ofRows
private theorem box243_gram108_run0_eq : (box243_gram107_left.bind (run (encodedSigns sides) 5 0x918398538153a0534351)) = box243_gram108_run0 := by decide +kernel

private theorem box243_gram108_run : box243_gram107_left.bind (run (encodedSigns sides) 5 0x918398538153a0534351) = box243_gram108_run0 :=
  box243_gram108_run0_eq

private def box243_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram108_run0 0 0 1 3 (81884075751780) false).map Grid.toRows)
private def box243_gram108_left : Option (Grid 12) := box243_gram108_leftRows.map Grid.ofRows
private theorem box243_gram108_left_eq : splitChild? (encodedSigns sides) box243_gram108_run0 0 0 1 3 (81884075751780) false = box243_gram108_left := by decide +kernel

private def box243_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram108_run0 0 0 1 3 (81884075751780) true).map Grid.toRows)
private def box243_gram108_right : Option (Grid 12) := box243_gram108_rightRows.map Grid.ofRows
private theorem box243_gram108_right_eq : splitChild? (encodedSigns sides) box243_gram108_run0 0 0 1 3 (81884075751780) true = box243_gram108_right := by decide +kernel

private def box243_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram108_left.bind (run (encodedSigns sides) 32 0x73a4a57471547082a7318731753140317310b3a943a673a47154a953a1437082a73187317531643143a673a4a564715475316531643143a673a46381a73164317590819573a47394908391538053435150316310))).map Grid.toRows)
private def box243_gram109_run0 : Option (Grid 12) := box243_gram109_run0Rows.map Grid.ofRows
private theorem box243_gram109_run0_eq : (box243_gram108_left.bind (run (encodedSigns sides) 32 0x73a4a57471547082a7318731753140317310b3a943a673a47154a953a1437082a73187317531643143a673a4a564715475316531643143a673a46381a73164317590819573a47394908391538053435150316310)) = box243_gram109_run0 := by decide +kernel

private def box243_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram109_run0.bind (run (encodedSigns sides) 10 0x73a4a57471547082a7318731753140317310b3a9))).map Grid.toRows)
private def box243_gram109_run32 : Option (Grid 12) := box243_gram109_run32Rows.map Grid.ofRows
private theorem box243_gram109_run32_eq : (box243_gram109_run0.bind (run (encodedSigns sides) 10 0x73a4a57471547082a7318731753140317310b3a9)) = box243_gram109_run32 := by decide +kernel

private theorem box243_gram109_run : box243_gram108_left.bind (run (encodedSigns sides) 42 0x73a4a57471547082a7318731753140317310b3a943a673a47154a953a1437082a73187317531643143a673a4a564715475316531643143a673a46381a73164317590819573a47394908391538053435150316310) = box243_gram109_run32 :=
  run_from_eq (encodedSigns sides) 32 10 0x73a4a57471547082a7318731753140317310b3a943a673a47154a953a1437082a73187317531643143a673a4a564715475316531643143a673a46381a73164317590819573a47394908391538053435150316310 box243_gram109_run0_eq (box243_gram109_run32_eq)

private def box243_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram109_run32 0 0 3 5 (-87222286908590) false).map Grid.toRows)
private def box243_gram109_left : Option (Grid 12) := box243_gram109_leftRows.map Grid.ofRows
private theorem box243_gram109_left_eq : splitChild? (encodedSigns sides) box243_gram109_run32 0 0 3 5 (-87222286908590) false = box243_gram109_left := by decide +kernel

private def box243_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram109_run32 0 0 3 5 (-87222286908590) true).map Grid.toRows)
private def box243_gram109_right : Option (Grid 12) := box243_gram109_rightRows.map Grid.ofRows
private theorem box243_gram109_right_eq : splitChild? (encodedSigns sides) box243_gram109_run32 0 0 3 5 (-87222286908590) true = box243_gram109_right := by decide +kernel

private def box243_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram109_left.bind (run (encodedSigns sides) 32 0x704140313170713073ba43a6b3a5a5747154a793a9537082b3716431b59075907540731097ba73bab3a9a6b8b1a843a6b186a5747154a893a7938793a95370828672b891b371b071763164314031759075407310b1a843a6b18673a4a5747154a893a7938793a953a14370828672b8918731763164314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b89163818731763164314031759075407310b8a9b0a9b1a843a68195a5747154b893a893a7939083a9539853a153915380537082873175316431503175407310))).map Grid.toRows)
private def box243_gram110_run0 : Option (Grid 12) := box243_gram110_run0Rows.map Grid.ofRows
private theorem box243_gram110_run0_eq : (box243_gram109_left.bind (run (encodedSigns sides) 32 0x704140313170713073ba43a6b3a5a5747154a793a9537082b3716431b59075907540731097ba73bab3a9a6b8b1a843a6b186a5747154a893a7938793a95370828672b891b371b071763164314031759075407310b1a843a6b18673a4a5747154a893a7938793a953a14370828672b8918731763164314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b89163818731763164314031759075407310b8a9b0a9b1a843a68195a5747154b893a893a7939083a9539853a153915380537082873175316431503175407310)) = box243_gram110_run0 := by decide +kernel

private def box243_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram110_run0.bind (run (encodedSigns sides) 32 0x704140313170713073ba43a6b3a5a5747154a793a9537082b3716431b59075907540731097ba73bab3a9a6b8b1a843a6b186a5747154a893a7938793a95370828672b891b371b071763164314031759075407310b1a843a6b18673a4a5747154a893a7938793a953a14370828672b8918731763164314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672))).map Grid.toRows)
private def box243_gram110_run32 : Option (Grid 12) := box243_gram110_run32Rows.map Grid.ofRows
private theorem box243_gram110_run32_eq : (box243_gram110_run0.bind (run (encodedSigns sides) 32 0x704140313170713073ba43a6b3a5a5747154a793a9537082b3716431b59075907540731097ba73bab3a9a6b8b1a843a6b186a5747154a893a7938793a95370828672b891b371b071763164314031759075407310b1a843a6b18673a4a5747154a893a7938793a953a14370828672b8918731763164314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672)) = box243_gram110_run32 := by decide +kernel

private def box243_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram110_run32.bind (run (encodedSigns sides) 32 0x704140313170713073ba43a6b3a5a5747154a793a9537082b3716431b59075907540731097ba73bab3a9a6b8b1a843a6b186a5747154a893a7938793a95370828672b891b371b071763164314031759075407310b1a8))).map Grid.toRows)
private def box243_gram110_run64 : Option (Grid 12) := box243_gram110_run64Rows.map Grid.ofRows
private theorem box243_gram110_run64_eq : (box243_gram110_run32.bind (run (encodedSigns sides) 32 0x704140313170713073ba43a6b3a5a5747154a793a9537082b3716431b59075907540731097ba73bab3a9a6b8b1a843a6b186a5747154a893a7938793a95370828672b891b371b071763164314031759075407310b1a8)) = box243_gram110_run64 := by decide +kernel

private def box243_gram110_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram110_run64.bind (run (encodedSigns sides) 11 0x704140313170713073ba43a6b3a5a5747154a793a953))).map Grid.toRows)
private def box243_gram110_run96 : Option (Grid 12) := box243_gram110_run96Rows.map Grid.ofRows
private theorem box243_gram110_run96_eq : (box243_gram110_run64.bind (run (encodedSigns sides) 11 0x704140313170713073ba43a6b3a5a5747154a793a953)) = box243_gram110_run96 := by decide +kernel

private theorem box243_gram110_run : box243_gram109_left.bind (run (encodedSigns sides) 107 0x704140313170713073ba43a6b3a5a5747154a793a9537082b3716431b59075907540731097ba73bab3a9a6b8b1a843a6b186a5747154a893a7938793a95370828672b891b371b071763164314031759075407310b1a843a6b18673a4a5747154a893a7938793a953a14370828672b8918731763164314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b89163818731763164314031759075407310b8a9b0a9b1a843a68195a5747154b893a893a7939083a9539853a153915380537082873175316431503175407310) = box243_gram110_run96 :=
  run_from_eq (encodedSigns sides) 32 75 0x704140313170713073ba43a6b3a5a5747154a793a9537082b3716431b59075907540731097ba73bab3a9a6b8b1a843a6b186a5747154a893a7938793a95370828672b891b371b071763164314031759075407310b1a843a6b18673a4a5747154a893a7938793a953a14370828672b8918731763164314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b89163818731763164314031759075407310b8a9b0a9b1a843a68195a5747154b893a893a7939083a9539853a153915380537082873175316431503175407310 box243_gram110_run0_eq (run_from_eq (encodedSigns sides) 32 43 0x704140313170713073ba43a6b3a5a5747154a793a9537082b3716431b59075907540731097ba73bab3a9a6b8b1a843a6b186a5747154a893a7938793a95370828672b891b371b071763164314031759075407310b1a843a6b18673a4a5747154a893a7938793a953a14370828672b8918731763164314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672 box243_gram110_run32_eq (run_from_eq (encodedSigns sides) 32 11 0x704140313170713073ba43a6b3a5a5747154a793a9537082b3716431b59075907540731097ba73bab3a9a6b8b1a843a6b186a5747154a893a7938793a95370828672b891b371b071763164314031759075407310b1a8 box243_gram110_run64_eq (box243_gram110_run96_eq)))

def box243_gram110 : Tree 12 := .close 107 0x704140313170713073ba43a6b3a5a5747154a793a9537082b3716431b59075907540731097ba73bab3a9a6b8b1a843a6b186a5747154a893a7938793a95370828672b891b371b071763164314031759075407310b1a843a6b18673a4a5747154a893a7938793a953a14370828672b8918731763164314031759075407310b1a843a6b18673a4a5747154a893a793a953a14370828672b89163818731763164314031759075407310b8a9b0a9b1a843a68195a5747154b893a893a7939083a9539853a153915380537082873175316431503175407310
private theorem box243_gram110_checked : box243_gram110.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram109_left = true :=
  Tree.checkToFrom_close_eq box243_gram110_run (by decide +kernel)

private def box243_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram109_right.bind (run (encodedSigns sides) 12 0x7041403143707130715470828731753173a4815380534351))).map Grid.toRows)
private def box243_gram111_run0 : Option (Grid 12) := box243_gram111_run0Rows.map Grid.ofRows
private theorem box243_gram111_run0_eq : (box243_gram109_right.bind (run (encodedSigns sides) 12 0x7041403143707130715470828731753173a4815380534351)) = box243_gram111_run0 := by decide +kernel

private theorem box243_gram111_run : box243_gram109_right.bind (run (encodedSigns sides) 12 0x7041403143707130715470828731753173a4815380534351) = box243_gram111_run0 :=
  box243_gram111_run0_eq

def box243_gram111 : Tree 12 := .close 12 0x7041403143707130715470828731753173a4815380534351
private theorem box243_gram111_checked : box243_gram111.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram109_right = true :=
  Tree.checkToFrom_close_eq box243_gram111_run (by decide +kernel)

def box243_gram109 : Tree 12 := .split 42 0x73a4a57471547082a7318731753140317310b3a943a673a47154a953a1437082a73187317531643143a673a4a564715475316531643143a673a46381a73164317590819573a47394908391538053435150316310 3 5 (-87222286908590) box243_gram110 box243_gram111
private theorem box243_gram109_checked : box243_gram109.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram108_left = true :=
  Tree.checkToFrom_split_eq box243_gram109_run box243_gram109_left_eq box243_gram109_right_eq box243_gram110_checked box243_gram111_checked

private def box243_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram108_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731071547062763175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a4719470627631643140319450731043a673a4719470627631643160314031a750945043a6739471546381643140317590945073a4908391538153a053805363814351a73150314031a13073106310))).map Grid.toRows)
private def box243_gram112_run0 : Option (Grid 12) := box243_gram112_run0Rows.map Grid.ofRows
private theorem box243_gram112_run0_eq : (box243_gram108_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731071547062763175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a4719470627631643140319450731043a673a4719470627631643160314031a750945043a6739471546381643140317590945073a4908391538153a053805363814351a73150314031a13073106310)) = box243_gram112_run0 := by decide +kernel

private def box243_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram112_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731071547062763175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a47194706276316431403194507310))).map Grid.toRows)
private def box243_gram112_run32 : Option (Grid 12) := box243_gram112_run32Rows.map Grid.ofRows
private theorem box243_gram112_run32_eq : (box243_gram112_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731071547062763175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a47194706276316431403194507310)) = box243_gram112_run32 := by decide +kernel

private def box243_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram112_run32.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731071547062763175907540731043a673a4))).map Grid.toRows)
private def box243_gram112_run64 : Option (Grid 12) := box243_gram112_run64Rows.map Grid.ofRows
private theorem box243_gram112_run64_eq : (box243_gram112_run32.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731071547062763175907540731043a673a4)) = box243_gram112_run64 := by decide +kernel

private def box243_gram112_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram112_run64.bind (run (encodedSigns sides) 2 0x71547062))).map Grid.toRows)
private def box243_gram112_run96 : Option (Grid 12) := box243_gram112_run96Rows.map Grid.ofRows
private theorem box243_gram112_run96_eq : (box243_gram112_run64.bind (run (encodedSigns sides) 2 0x71547062)) = box243_gram112_run96 := by decide +kernel

private theorem box243_gram112_run : box243_gram108_right.bind (run (encodedSigns sides) 98 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731071547062763175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a4719470627631643140319450731043a673a4719470627631643160314031a750945043a6739471546381643140317590945073a4908391538153a053805363814351a73150314031a13073106310) = box243_gram112_run96 :=
  run_from_eq (encodedSigns sides) 32 66 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731071547062763175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a4719470627631643140319450731043a673a4719470627631643160314031a750945043a6739471546381643140317590945073a4908391538153a053805363814351a73150314031a13073106310 box243_gram112_run0_eq (run_from_eq (encodedSigns sides) 32 34 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731071547062763175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a47194706276316431403194507310 box243_gram112_run32_eq (run_from_eq (encodedSigns sides) 32 2 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731071547062763175907540731043a673a4 box243_gram112_run64_eq (box243_gram112_run96_eq)))

private def box243_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram112_run96 0 0 3 5 (-87222286908590) false).map Grid.toRows)
private def box243_gram112_left : Option (Grid 12) := box243_gram112_leftRows.map Grid.ofRows
private theorem box243_gram112_left_eq : splitChild? (encodedSigns sides) box243_gram112_run96 0 0 3 5 (-87222286908590) false = box243_gram112_left := by decide +kernel

private def box243_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram112_run96 0 0 3 5 (-87222286908590) true).map Grid.toRows)
private def box243_gram112_right : Option (Grid 12) := box243_gram112_rightRows.map Grid.ofRows
private theorem box243_gram112_right_eq : splitChild? (encodedSigns sides) box243_gram112_run96 0 0 3 5 (-87222286908590) true = box243_gram112_right := by decide +kernel

private def box243_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram112_left.bind (run (encodedSigns sides) 32 0x75a37590731097baa5747154a793a953708275909750754073104097a5747154a7938793a953708275909750945075407310a5747154a7938793a9537082403175907540731073a4a5647154879390839853805370624351763165315031759075407310))).map Grid.toRows)
private def box243_gram113_run0 : Option (Grid 12) := box243_gram113_run0Rows.map Grid.ofRows
private theorem box243_gram113_run0_eq : (box243_gram112_left.bind (run (encodedSigns sides) 32 0x75a37590731097baa5747154a793a953708275909750754073104097a5747154a7938793a953708275909750945075407310a5747154a7938793a9537082403175907540731073a4a5647154879390839853805370624351763165315031759075407310)) = box243_gram113_run0 := by decide +kernel

private def box243_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram113_run0.bind (run (encodedSigns sides) 18 0x75a37590731097baa5747154a793a953708275909750754073104097a5747154a7938793))).map Grid.toRows)
private def box243_gram113_run32 : Option (Grid 12) := box243_gram113_run32Rows.map Grid.ofRows
private theorem box243_gram113_run32_eq : (box243_gram113_run0.bind (run (encodedSigns sides) 18 0x75a37590731097baa5747154a793a953708275909750754073104097a5747154a7938793)) = box243_gram113_run32 := by decide +kernel

private theorem box243_gram113_run : box243_gram112_left.bind (run (encodedSigns sides) 50 0x75a37590731097baa5747154a793a953708275909750754073104097a5747154a7938793a953708275909750945075407310a5747154a7938793a9537082403175907540731073a4a5647154879390839853805370624351763165315031759075407310) = box243_gram113_run32 :=
  run_from_eq (encodedSigns sides) 32 18 0x75a37590731097baa5747154a793a953708275909750754073104097a5747154a7938793a953708275909750945075407310a5747154a7938793a9537082403175907540731073a4a5647154879390839853805370624351763165315031759075407310 box243_gram113_run0_eq (box243_gram113_run32_eq)

def box243_gram113 : Tree 12 := .close 50 0x75a37590731097baa5747154a793a953708275909750754073104097a5747154a7938793a953708275909750945075407310a5747154a7938793a9537082403175907540731073a4a5647154879390839853805370624351763165315031759075407310
private theorem box243_gram113_checked : box243_gram113.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram112_left = true :=
  Tree.checkToFrom_close_eq box243_gram113_run (by decide +kernel)

private def box243_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram112_right.bind (run (encodedSigns sides) 30 0x74a3a793a9539753a57173517541a73175407130731043a671547082873164317590754073a487939083985381538053a14370624351763150317310))).map Grid.toRows)
private def box243_gram114_run0 : Option (Grid 12) := box243_gram114_run0Rows.map Grid.ofRows
private theorem box243_gram114_run0_eq : (box243_gram112_right.bind (run (encodedSigns sides) 30 0x74a3a793a9539753a57173517541a73175407130731043a671547082873164317590754073a487939083985381538053a14370624351763150317310)) = box243_gram114_run0 := by decide +kernel

private theorem box243_gram114_run : box243_gram112_right.bind (run (encodedSigns sides) 30 0x74a3a793a9539753a57173517541a73175407130731043a671547082873164317590754073a487939083985381538053a14370624351763150317310) = box243_gram114_run0 :=
  box243_gram114_run0_eq

def box243_gram114 : Tree 12 := .close 30 0x74a3a793a9539753a57173517541a73175407130731043a671547082873164317590754073a487939083985381538053a14370624351763150317310
private theorem box243_gram114_checked : box243_gram114.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram112_right = true :=
  Tree.checkToFrom_close_eq box243_gram114_run (by decide +kernel)

def box243_gram112 : Tree 12 := .split 98 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731071547062763175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4715470627631643175907540731043a673a4719470627631643140319450731043a673a4719470627631643160314031a750945043a6739471546381643140317590945073a4908391538153a053805363814351a73150314031a13073106310 3 5 (-87222286908590) box243_gram113 box243_gram114
private theorem box243_gram112_checked : box243_gram112.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram108_right = true :=
  Tree.checkToFrom_split_eq box243_gram112_run box243_gram112_left_eq box243_gram112_right_eq box243_gram113_checked box243_gram114_checked

def box243_gram108 : Tree 12 := .split 5 0x918398538153a0534351 1 3 (81884075751780) box243_gram109 box243_gram112
private theorem box243_gram108_checked : box243_gram108.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram107_left = true :=
  Tree.checkToFrom_split_eq box243_gram108_run box243_gram108_left_eq box243_gram108_right_eq box243_gram109_checked box243_gram112_checked

private def box243_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram107_right.bind (run (encodedSigns sides) 30 0x43a673a471547531643143a673a4643143a66381a731643143a6819573a49153638164317590a75043a673949183908398538153a053805343515031))).map Grid.toRows)
private def box243_gram115_run0 : Option (Grid 12) := box243_gram115_run0Rows.map Grid.ofRows
private theorem box243_gram115_run0_eq : (box243_gram107_right.bind (run (encodedSigns sides) 30 0x43a673a471547531643143a673a4643143a66381a731643143a6819573a49153638164317590a75043a673949183908398538153a053805343515031)) = box243_gram115_run0 := by decide +kernel

private theorem box243_gram115_run : box243_gram107_right.bind (run (encodedSigns sides) 30 0x43a673a471547531643143a673a4643143a66381a731643143a6819573a49153638164317590a75043a673949183908398538153a053805343515031) = box243_gram115_run0 :=
  box243_gram115_run0_eq

private def box243_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram115_run0 0 0 1 3 (81884075751780) false).map Grid.toRows)
private def box243_gram115_left : Option (Grid 12) := box243_gram115_leftRows.map Grid.ofRows
private theorem box243_gram115_left_eq : splitChild? (encodedSigns sides) box243_gram115_run0 0 0 1 3 (81884075751780) false = box243_gram115_left := by decide +kernel

private def box243_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram115_run0 0 0 1 3 (81884075751780) true).map Grid.toRows)
private def box243_gram115_right : Option (Grid 12) := box243_gram115_rightRows.map Grid.ofRows
private theorem box243_gram115_right_eq : splitChild? (encodedSigns sides) box243_gram115_run0 0 0 1 3 (81884075751780) true = box243_gram115_right := by decide +kernel

private def box243_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram115_left.bind (run (encodedSigns sides) 32 0x50a990a7a097a9b6a7b6a57496839083a953985380539743a643a543a0437082867253415041a7318731763175316431403143a673a463a47394715481538053a14343517531643150316310))).map Grid.toRows)
private def box243_gram116_run0 : Option (Grid 12) := box243_gram116_run0Rows.map Grid.ofRows
private theorem box243_gram116_run0_eq : (box243_gram115_left.bind (run (encodedSigns sides) 32 0x50a990a7a097a9b6a7b6a57496839083a953985380539743a643a543a0437082867253415041a7318731763175316431403143a673a463a47394715481538053a14343517531643150316310)) = box243_gram116_run0 := by decide +kernel

private def box243_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram116_run0.bind (run (encodedSigns sides) 6 0x50a990a7a097a9b6a7b6a574))).map Grid.toRows)
private def box243_gram116_run32 : Option (Grid 12) := box243_gram116_run32Rows.map Grid.ofRows
private theorem box243_gram116_run32_eq : (box243_gram116_run0.bind (run (encodedSigns sides) 6 0x50a990a7a097a9b6a7b6a574)) = box243_gram116_run32 := by decide +kernel

private theorem box243_gram116_run : box243_gram115_left.bind (run (encodedSigns sides) 38 0x50a990a7a097a9b6a7b6a57496839083a953985380539743a643a543a0437082867253415041a7318731763175316431403143a673a463a47394715481538053a14343517531643150316310) = box243_gram116_run32 :=
  run_from_eq (encodedSigns sides) 32 6 0x50a990a7a097a9b6a7b6a57496839083a953985380539743a643a543a0437082867253415041a7318731763175316431403143a673a463a47394715481538053a14343517531643150316310 box243_gram116_run0_eq (box243_gram116_run32_eq)

def box243_gram116 : Tree 12 := .close 38 0x50a990a7a097a9b6a7b6a57496839083a953985380539743a643a543a0437082867253415041a7318731763175316431403143a673a463a47394715481538053a14343517531643150316310
private theorem box243_gram116_checked : box243_gram116.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram115_left = true :=
  Tree.checkToFrom_close_eq box243_gram116_run (by decide +kernel)

private def box243_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram115_right.bind (run (encodedSigns sides) 32 0x105450734073708273418731403175407130731043a6819573a4715491738053708250418731753164314031759043a6819573a473947154908391538053638143517531643150316310))).map Grid.toRows)
private def box243_gram117_run0 : Option (Grid 12) := box243_gram117_run0Rows.map Grid.ofRows
private theorem box243_gram117_run0_eq : (box243_gram115_right.bind (run (encodedSigns sides) 32 0x105450734073708273418731403175407130731043a6819573a4715491738053708250418731753164314031759043a6819573a473947154908391538053638143517531643150316310)) = box243_gram117_run0 := by decide +kernel

private def box243_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram117_run0.bind (run (encodedSigns sides) 5 0x10545073407370827341))).map Grid.toRows)
private def box243_gram117_run32 : Option (Grid 12) := box243_gram117_run32Rows.map Grid.ofRows
private theorem box243_gram117_run32_eq : (box243_gram117_run0.bind (run (encodedSigns sides) 5 0x10545073407370827341)) = box243_gram117_run32 := by decide +kernel

private theorem box243_gram117_run : box243_gram115_right.bind (run (encodedSigns sides) 37 0x105450734073708273418731403175407130731043a6819573a4715491738053708250418731753164314031759043a6819573a473947154908391538053638143517531643150316310) = box243_gram117_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0x105450734073708273418731403175407130731043a6819573a4715491738053708250418731753164314031759043a6819573a473947154908391538053638143517531643150316310 box243_gram117_run0_eq (box243_gram117_run32_eq)

def box243_gram117 : Tree 12 := .close 37 0x105450734073708273418731403175407130731043a6819573a4715491738053708250418731753164314031759043a6819573a473947154908391538053638143517531643150316310
private theorem box243_gram117_checked : box243_gram117.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram115_right = true :=
  Tree.checkToFrom_close_eq box243_gram117_run (by decide +kernel)

def box243_gram115 : Tree 12 := .split 30 0x43a673a471547531643143a673a4643143a66381a731643143a6819573a49153638164317590a75043a673949183908398538153a053805343515031 1 3 (81884075751780) box243_gram116 box243_gram117
private theorem box243_gram115_checked : box243_gram115.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram107_right = true :=
  Tree.checkToFrom_split_eq box243_gram115_run box243_gram115_left_eq box243_gram115_right_eq box243_gram116_checked box243_gram117_checked

def box243_gram107 : Tree 12 := .split 7 0x6310608380538095a98550316310 3 5 (-81993135231786) box243_gram108 box243_gram115
private theorem box243_gram107_checked : box243_gram107.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram106_left = true :=
  Tree.checkToFrom_split_eq box243_gram107_run box243_gram107_left_eq box243_gram107_right_eq box243_gram108_checked box243_gram115_checked

private def box243_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram106_right.bind (run (encodedSigns sides) 13 0x43a66381a731a186a985a8638163863163108095602121307310))).map Grid.toRows)
private def box243_gram118_run0 : Option (Grid 12) := box243_gram118_run0Rows.map Grid.ofRows
private theorem box243_gram118_run0_eq : (box243_gram106_right.bind (run (encodedSigns sides) 13 0x43a66381a731a186a985a8638163863163108095602121307310)) = box243_gram118_run0 := by decide +kernel

private theorem box243_gram118_run : box243_gram106_right.bind (run (encodedSigns sides) 13 0x43a66381a731a186a985a8638163863163108095602121307310) = box243_gram118_run0 :=
  box243_gram118_run0_eq

private def box243_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram118_run0 0 0 3 5 (-81993135231786) false).map Grid.toRows)
private def box243_gram118_left : Option (Grid 12) := box243_gram118_leftRows.map Grid.ofRows
private theorem box243_gram118_left_eq : splitChild? (encodedSigns sides) box243_gram118_run0 0 0 3 5 (-81993135231786) false = box243_gram118_left := by decide +kernel

private def box243_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram118_run0 0 0 3 5 (-81993135231786) true).map Grid.toRows)
private def box243_gram118_right : Option (Grid 12) := box243_gram118_rightRows.map Grid.ofRows
private theorem box243_gram118_right_eq : splitChild? (encodedSigns sides) box243_gram118_run0 0 0 3 5 (-81993135231786) true = box243_gram118_right := by decide +kernel

private def box243_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram118_left.bind (run (encodedSigns sides) 32 0x71a432812163328132102163328132102163328132102163328121633281321021633281216332817590a75075403210216332815061a03140317590321065a873a4a89360832163a9539853a153a053905380533281506143516531))).map Grid.toRows)
private def box243_gram119_run0 : Option (Grid 12) := box243_gram119_run0Rows.map Grid.ofRows
private theorem box243_gram119_run0_eq : (box243_gram118_left.bind (run (encodedSigns sides) 32 0x71a432812163328132102163328132102163328132102163328121633281321021633281216332817590a75075403210216332815061a03140317590321065a873a4a89360832163a9539853a153a053905380533281506143516531)) = box243_gram119_run0 := by decide +kernel

private def box243_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram119_run0.bind (run (encodedSigns sides) 14 0x71a43281216332813210216332813210216332813210216332812163))).map Grid.toRows)
private def box243_gram119_run32 : Option (Grid 12) := box243_gram119_run32Rows.map Grid.ofRows
private theorem box243_gram119_run32_eq : (box243_gram119_run0.bind (run (encodedSigns sides) 14 0x71a43281216332813210216332813210216332813210216332812163)) = box243_gram119_run32 := by decide +kernel

private theorem box243_gram119_run : box243_gram118_left.bind (run (encodedSigns sides) 46 0x71a432812163328132102163328132102163328132102163328121633281321021633281216332817590a75075403210216332815061a03140317590321065a873a4a89360832163a9539853a153a053905380533281506143516531) = box243_gram119_run32 :=
  run_from_eq (encodedSigns sides) 32 14 0x71a432812163328132102163328132102163328132102163328121633281321021633281216332817590a75075403210216332815061a03140317590321065a873a4a89360832163a9539853a153a053905380533281506143516531 box243_gram119_run0_eq (box243_gram119_run32_eq)

private def box243_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram119_run32 0 0 1 3 (102757058666992) false).map Grid.toRows)
private def box243_gram119_left : Option (Grid 12) := box243_gram119_leftRows.map Grid.ofRows
private theorem box243_gram119_left_eq : splitChild? (encodedSigns sides) box243_gram119_run32 0 0 1 3 (102757058666992) false = box243_gram119_left := by decide +kernel

private def box243_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram119_run32 0 0 1 3 (102757058666992) true).map Grid.toRows)
private def box243_gram119_right : Option (Grid 12) := box243_gram119_rightRows.map Grid.ofRows
private theorem box243_gram119_right_eq : splitChild? (encodedSigns sides) box243_gram119_run32 0 0 1 3 (102757058666992) true = box243_gram119_right := by decide +kernel

private def box243_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram119_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a4706250617631a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310))).map Grid.toRows)
private def box243_gram120_run0 : Option (Grid 12) := box243_gram120_run0Rows.map Grid.ofRows
private theorem box243_gram120_run0_eq : (box243_gram119_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a4706250617631a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310)) = box243_gram120_run0 := by decide +kernel

private def box243_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram120_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a4706250617631a75094507540731043a671a4))).map Grid.toRows)
private def box243_gram120_run32 : Option (Grid 12) := box243_gram120_run32Rows.map Grid.ofRows
private theorem box243_gram120_run32_eq : (box243_gram120_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a4706250617631a75094507540731043a671a4)) = box243_gram120_run32 := by decide +kernel

private def box243_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram120_run32.bind (run (encodedSigns sides) 21 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793))).map Grid.toRows)
private def box243_gram120_run64 : Option (Grid 12) := box243_gram120_run64Rows.map Grid.ofRows
private theorem box243_gram120_run64_eq : (box243_gram120_run32.bind (run (encodedSigns sides) 21 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793)) = box243_gram120_run64 := by decide +kernel

private theorem box243_gram120_run : box243_gram119_left.bind (run (encodedSigns sides) 85 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a4706250617631a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310) = box243_gram120_run64 :=
  run_from_eq (encodedSigns sides) 32 53 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a4706250617631a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310 box243_gram120_run0_eq (run_from_eq (encodedSigns sides) 32 21 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a4706250617631a75094507540731043a671a4 box243_gram120_run32_eq (box243_gram120_run64_eq))

def box243_gram120 : Tree 12 := .close 85 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a4706250617631a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310
private theorem box243_gram120_checked : box243_gram120.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram119_left = true :=
  Tree.checkToFrom_close_eq box243_gram120_run (by decide +kernel)

private def box243_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram119_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310))).map Grid.toRows)
private def box243_gram121_run0 : Option (Grid 12) := box243_gram121_run0Rows.map Grid.ofRows
private theorem box243_gram121_run0_eq : (box243_gram119_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310)) = box243_gram121_run0 := by decide +kernel

private theorem box243_gram121_run : box243_gram119_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310) = box243_gram121_run0 :=
  box243_gram121_run0_eq

def box243_gram121 : Tree 12 := .close 8 0x81636382816263813261863121306310
private theorem box243_gram121_checked : box243_gram121.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram119_right = true :=
  Tree.checkToFrom_close_eq box243_gram121_run (by decide +kernel)

def box243_gram119 : Tree 12 := .split 46 0x71a432812163328132102163328132102163328132102163328121633281321021633281216332817590a75075403210216332815061a03140317590321065a873a4a89360832163a9539853a153a053905380533281506143516531 1 3 (102757058666992) box243_gram120 box243_gram121
private theorem box243_gram119_checked : box243_gram119.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram118_left = true :=
  Tree.checkToFrom_split_eq box243_gram119_run box243_gram119_left_eq box243_gram119_right_eq box243_gram120_checked box243_gram121_checked

private def box243_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram118_right.bind (run (encodedSigns sides) 25 0x3281216332813210216332813210216332813210216332813210216332813210216332813210216332102163328121633281))).map Grid.toRows)
private def box243_gram122_run0 : Option (Grid 12) := box243_gram122_run0Rows.map Grid.ofRows
private theorem box243_gram122_run0_eq : (box243_gram118_right.bind (run (encodedSigns sides) 25 0x3281216332813210216332813210216332813210216332813210216332813210216332813210216332102163328121633281)) = box243_gram122_run0 := by decide +kernel

private theorem box243_gram122_run : box243_gram118_right.bind (run (encodedSigns sides) 25 0x3281216332813210216332813210216332813210216332813210216332813210216332813210216332102163328121633281) = box243_gram122_run0 :=
  box243_gram122_run0_eq

private def box243_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram122_run0 0 0 1 3 (102757058666992) false).map Grid.toRows)
private def box243_gram122_left : Option (Grid 12) := box243_gram122_leftRows.map Grid.ofRows
private theorem box243_gram122_left_eq : splitChild? (encodedSigns sides) box243_gram122_run0 0 0 1 3 (102757058666992) false = box243_gram122_left := by decide +kernel

private def box243_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box243_gram122_run0 0 0 1 3 (102757058666992) true).map Grid.toRows)
private def box243_gram122_right : Option (Grid 12) := box243_gram122_rightRows.map Grid.ofRows
private theorem box243_gram122_right_eq : splitChild? (encodedSigns sides) box243_gram122_run0 0 0 1 3 (102757058666992) true = box243_gram122_right := by decide +kernel

private def box243_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram122_left.bind (run (encodedSigns sides) 32 0xa74343717341713073a471547062763175907540731043a673a471a4a1637062763164314031a750754043a673a4a56465837643a143a04370626381763164314031759043a673a4908381638053645143516531603150316310))).map Grid.toRows)
private def box243_gram123_run0 : Option (Grid 12) := box243_gram123_run0Rows.map Grid.ofRows
private theorem box243_gram123_run0_eq : (box243_gram122_left.bind (run (encodedSigns sides) 32 0xa74343717341713073a471547062763175907540731043a673a471a4a1637062763164314031a750754043a673a4a56465837643a143a04370626381763164314031759043a673a4908381638053645143516531603150316310)) = box243_gram123_run0 := by decide +kernel

private def box243_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram123_run0.bind (run (encodedSigns sides) 13 0xa74343717341713073a471547062763175907540731043a673a4))).map Grid.toRows)
private def box243_gram123_run32 : Option (Grid 12) := box243_gram123_run32Rows.map Grid.ofRows
private theorem box243_gram123_run32_eq : (box243_gram123_run0.bind (run (encodedSigns sides) 13 0xa74343717341713073a471547062763175907540731043a673a4)) = box243_gram123_run32 := by decide +kernel

private theorem box243_gram123_run : box243_gram122_left.bind (run (encodedSigns sides) 45 0xa74343717341713073a471547062763175907540731043a673a471a4a1637062763164314031a750754043a673a4a56465837643a143a04370626381763164314031759043a673a4908381638053645143516531603150316310) = box243_gram123_run32 :=
  run_from_eq (encodedSigns sides) 32 13 0xa74343717341713073a471547062763175907540731043a673a471a4a1637062763164314031a750754043a673a4a56465837643a143a04370626381763164314031759043a673a4908381638053645143516531603150316310 box243_gram123_run0_eq (box243_gram123_run32_eq)

def box243_gram123 : Tree 12 := .close 45 0xa74343717341713073a471547062763175907540731043a673a471a4a1637062763164314031a750754043a673a4a56465837643a143a04370626381763164314031759043a673a4908381638053645143516531603150316310
private theorem box243_gram123_checked : box243_gram123.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram122_left = true :=
  Tree.checkToFrom_close_eq box243_gram123_run (by decide +kernel)

private def box243_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box243_gram122_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310))).map Grid.toRows)
private def box243_gram124_run0 : Option (Grid 12) := box243_gram124_run0Rows.map Grid.ofRows
private theorem box243_gram124_run0_eq : (box243_gram122_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310)) = box243_gram124_run0 := by decide +kernel

private theorem box243_gram124_run : box243_gram122_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310) = box243_gram124_run0 :=
  box243_gram124_run0_eq

def box243_gram124 : Tree 12 := .close 8 0x81636382816263813261863121306310
private theorem box243_gram124_checked : box243_gram124.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram122_right = true :=
  Tree.checkToFrom_close_eq box243_gram124_run (by decide +kernel)

def box243_gram122 : Tree 12 := .split 25 0x3281216332813210216332813210216332813210216332813210216332813210216332813210216332102163328121633281 1 3 (102757058666992) box243_gram123 box243_gram124
private theorem box243_gram122_checked : box243_gram122.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram118_right = true :=
  Tree.checkToFrom_split_eq box243_gram122_run box243_gram122_left_eq box243_gram122_right_eq box243_gram123_checked box243_gram124_checked

def box243_gram118 : Tree 12 := .split 13 0x43a66381a731a186a985a8638163863163108095602121307310 3 5 (-81993135231786) box243_gram119 box243_gram122
private theorem box243_gram118_checked : box243_gram118.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram106_right = true :=
  Tree.checkToFrom_split_eq box243_gram118_run box243_gram118_left_eq box243_gram118_right_eq box243_gram119_checked box243_gram122_checked

def box243_gram106 : Tree 12 := .split 1 0x9853 1 3 (92320567209386) box243_gram107 box243_gram118
theorem box243_gram106_checked : box243_gram106.checkToFrom (encodedSigns sides) (finish box243Bounds) box243_gram92_right = true :=
  Tree.checkToFrom_split_eq box243_gram106_run box243_gram106_left_eq box243_gram106_right_eq box243_gram107_checked box243_gram118_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
