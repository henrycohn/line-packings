module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box244.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box244.Bounds

/-! # Motion replay on coherence interval 244
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box244_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram94_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box244_gram108_run0 : Option (Grid 12) := box244_gram108_run0Rows.map Grid.ofRows
private theorem box244_gram108_run0_eq : (box244_gram94_right.bind (run (encodedSigns sides) 1 0x9853)) = box244_gram108_run0 := by decide +kernel

private theorem box244_gram108_run : box244_gram94_right.bind (run (encodedSigns sides) 1 0x9853) = box244_gram108_run0 :=
  box244_gram108_run0_eq

private def box244_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram108_run0 0 0 1 3 (92340640195161) false).map Grid.toRows)
private def box244_gram108_left : Option (Grid 12) := box244_gram108_leftRows.map Grid.ofRows
private theorem box244_gram108_left_eq : splitChild? (encodedSigns sides) box244_gram108_run0 0 0 1 3 (92340640195161) false = box244_gram108_left := by decide +kernel

private def box244_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram108_run0 0 0 1 3 (92340640195161) true).map Grid.toRows)
private def box244_gram108_right : Option (Grid 12) := box244_gram108_rightRows.map Grid.ofRows
private theorem box244_gram108_right_eq : splitChild? (encodedSigns sides) box244_gram108_run0 0 0 1 3 (92340640195161) true = box244_gram108_right := by decide +kernel

private def box244_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram108_left.bind (run (encodedSigns sides) 8 0xa9856310608380536381809550316310))).map Grid.toRows)
private def box244_gram109_run0 : Option (Grid 12) := box244_gram109_run0Rows.map Grid.ofRows
private theorem box244_gram109_run0_eq : (box244_gram108_left.bind (run (encodedSigns sides) 8 0xa9856310608380536381809550316310)) = box244_gram109_run0 := by decide +kernel

private theorem box244_gram109_run : box244_gram108_left.bind (run (encodedSigns sides) 8 0xa9856310608380536381809550316310) = box244_gram109_run0 :=
  box244_gram109_run0_eq

private def box244_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram109_run0 0 0 3 5 (-82002146285602) false).map Grid.toRows)
private def box244_gram109_left : Option (Grid 12) := box244_gram109_leftRows.map Grid.ofRows
private theorem box244_gram109_left_eq : splitChild? (encodedSigns sides) box244_gram109_run0 0 0 3 5 (-82002146285602) false = box244_gram109_left := by decide +kernel

private def box244_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram109_run0 0 0 3 5 (-82002146285602) true).map Grid.toRows)
private def box244_gram109_right : Option (Grid 12) := box244_gram109_rightRows.map Grid.ofRows
private theorem box244_gram109_right_eq : splitChild? (encodedSigns sides) box244_gram109_run0 0 0 3 5 (-82002146285602) true = box244_gram109_right := by decide +kernel

private def box244_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153))).map Grid.toRows)
private def box244_gram110_run0 : Option (Grid 12) := box244_gram110_run0Rows.map Grid.ofRows
private theorem box244_gram110_run0_eq : (box244_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153)) = box244_gram110_run0 := by decide +kernel

private theorem box244_gram110_run : box244_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153) = box244_gram110_run0 :=
  box244_gram110_run0_eq

private def box244_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram110_run0 0 0 1 3 (81911987200920) false).map Grid.toRows)
private def box244_gram110_left : Option (Grid 12) := box244_gram110_leftRows.map Grid.ofRows
private theorem box244_gram110_left_eq : splitChild? (encodedSigns sides) box244_gram110_run0 0 0 1 3 (81911987200920) false = box244_gram110_left := by decide +kernel

private def box244_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram110_run0 0 0 1 3 (81911987200920) true).map Grid.toRows)
private def box244_gram110_right : Option (Grid 12) := box244_gram110_rightRows.map Grid.ofRows
private theorem box244_gram110_right_eq : splitChild? (encodedSigns sides) box244_gram110_run0 0 0 1 3 (81911987200920) true = box244_gram110_right := by decide +kernel

private def box244_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram110_left.bind (run (encodedSigns sides) 32 0xb8a94031819573a4a5747154b893a8939173a95370828731753175407310b3a943a6819573a4a57471549173a9537082a7318731753164314031731043a673a4a5747154a1437082a7318731753164317310b1a843a673a47154a143708287317531643143a673a46381a73164317590819573a47394908391538053435150316310))).map Grid.toRows)
private def box244_gram111_run0 : Option (Grid 12) := box244_gram111_run0Rows.map Grid.ofRows
private theorem box244_gram111_run0_eq : (box244_gram110_left.bind (run (encodedSigns sides) 32 0xb8a94031819573a4a5747154b893a8939173a95370828731753175407310b3a943a6819573a4a57471549173a9537082a7318731753164314031731043a673a4a5747154a1437082a7318731753164317310b1a843a673a47154a143708287317531643143a673a46381a73164317590819573a47394908391538053435150316310)) = box244_gram111_run0 := by decide +kernel

private def box244_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram111_run0.bind (run (encodedSigns sides) 32 0xb8a94031819573a4a5747154b893a8939173a95370828731753175407310b3a943a6819573a4a57471549173a9537082a7318731753164314031731043a673a4a574))).map Grid.toRows)
private def box244_gram111_run32 : Option (Grid 12) := box244_gram111_run32Rows.map Grid.ofRows
private theorem box244_gram111_run32_eq : (box244_gram111_run0.bind (run (encodedSigns sides) 32 0xb8a94031819573a4a5747154b893a8939173a95370828731753175407310b3a943a6819573a4a57471549173a9537082a7318731753164314031731043a673a4a574)) = box244_gram111_run32 := by decide +kernel

private def box244_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram111_run32.bind (run (encodedSigns sides) 1 0xb8a9))).map Grid.toRows)
private def box244_gram111_run64 : Option (Grid 12) := box244_gram111_run64Rows.map Grid.ofRows
private theorem box244_gram111_run64_eq : (box244_gram111_run32.bind (run (encodedSigns sides) 1 0xb8a9)) = box244_gram111_run64 := by decide +kernel

private theorem box244_gram111_run : box244_gram110_left.bind (run (encodedSigns sides) 65 0xb8a94031819573a4a5747154b893a8939173a95370828731753175407310b3a943a6819573a4a57471549173a9537082a7318731753164314031731043a673a4a5747154a1437082a7318731753164317310b1a843a673a47154a143708287317531643143a673a46381a73164317590819573a47394908391538053435150316310) = box244_gram111_run64 :=
  run_from_eq (encodedSigns sides) 32 33 0xb8a94031819573a4a5747154b893a8939173a95370828731753175407310b3a943a6819573a4a57471549173a9537082a7318731753164314031731043a673a4a5747154a1437082a7318731753164317310b1a843a673a47154a143708287317531643143a673a46381a73164317590819573a47394908391538053435150316310 box244_gram111_run0_eq (run_from_eq (encodedSigns sides) 32 1 0xb8a94031819573a4a5747154b893a8939173a95370828731753175407310b3a943a6819573a4a57471549173a9537082a7318731753164314031731043a673a4a574 box244_gram111_run32_eq (box244_gram111_run64_eq))

private def box244_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram111_run64 0 0 3 5 (-87225488691191) false).map Grid.toRows)
private def box244_gram111_left : Option (Grid 12) := box244_gram111_leftRows.map Grid.ofRows
private theorem box244_gram111_left_eq : splitChild? (encodedSigns sides) box244_gram111_run64 0 0 3 5 (-87225488691191) false = box244_gram111_left := by decide +kernel

private def box244_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram111_run64 0 0 3 5 (-87225488691191) true).map Grid.toRows)
private def box244_gram111_right : Option (Grid 12) := box244_gram111_rightRows.map Grid.ofRows
private theorem box244_gram111_right_eq : splitChild? (encodedSigns sides) box244_gram111_run64 0 0 3 5 (-87225488691191) true = box244_gram111_right := by decide +kernel

private def box244_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram111_left.bind (run (encodedSigns sides) 32 0x107371437082437143517341873131707130731073ba43a6b3a5a5747154a793a9537082b371b59075907540731097baa6b8b1a8b186a5747154a893a7938793a95370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154a893a793a95370828672b8916381873176314031759075407310b8a9b186819573a4a5747154a893a7939083a953985391538053a143708286724351873176317531503175407310))).map Grid.toRows)
private def box244_gram112_run0 : Option (Grid 12) := box244_gram112_run0Rows.map Grid.ofRows
private theorem box244_gram112_run0_eq : (box244_gram111_left.bind (run (encodedSigns sides) 32 0x107371437082437143517341873131707130731073ba43a6b3a5a5747154a793a9537082b371b59075907540731097baa6b8b1a8b186a5747154a893a7938793a95370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154a893a793a95370828672b8916381873176314031759075407310b8a9b186819573a4a5747154a893a7939083a953985391538053a143708286724351873176317531503175407310)) = box244_gram112_run0 := by decide +kernel

private def box244_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram112_run0.bind (run (encodedSigns sides) 32 0x107371437082437143517341873131707130731073ba43a6b3a5a5747154a793a9537082b371b59075907540731097baa6b8b1a8b186a5747154a893a7938793a95370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154a893a793a9537082))).map Grid.toRows)
private def box244_gram112_run32 : Option (Grid 12) := box244_gram112_run32Rows.map Grid.ofRows
private theorem box244_gram112_run32_eq : (box244_gram112_run0.bind (run (encodedSigns sides) 32 0x107371437082437143517341873131707130731073ba43a6b3a5a5747154a793a9537082b371b59075907540731097baa6b8b1a8b186a5747154a893a7938793a95370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154a893a793a9537082)) = box244_gram112_run32 := by decide +kernel

private def box244_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram112_run32.bind (run (encodedSigns sides) 32 0x107371437082437143517341873131707130731073ba43a6b3a5a5747154a793a9537082b371b59075907540731097baa6b8b1a8b186a5747154a893a7938793a95370828672b891))).map Grid.toRows)
private def box244_gram112_run64 : Option (Grid 12) := box244_gram112_run64Rows.map Grid.ofRows
private theorem box244_gram112_run64_eq : (box244_gram112_run32.bind (run (encodedSigns sides) 32 0x107371437082437143517341873131707130731073ba43a6b3a5a5747154a793a9537082b371b59075907540731097baa6b8b1a8b186a5747154a893a7938793a95370828672b891)) = box244_gram112_run64 := by decide +kernel

private def box244_gram112_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram112_run64.bind (run (encodedSigns sides) 4 0x1073714370824371))).map Grid.toRows)
private def box244_gram112_run96 : Option (Grid 12) := box244_gram112_run96Rows.map Grid.ofRows
private theorem box244_gram112_run96_eq : (box244_gram112_run64.bind (run (encodedSigns sides) 4 0x1073714370824371)) = box244_gram112_run96 := by decide +kernel

private theorem box244_gram112_run : box244_gram111_left.bind (run (encodedSigns sides) 100 0x107371437082437143517341873131707130731073ba43a6b3a5a5747154a793a9537082b371b59075907540731097baa6b8b1a8b186a5747154a893a7938793a95370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154a893a793a95370828672b8916381873176314031759075407310b8a9b186819573a4a5747154a893a7939083a953985391538053a143708286724351873176317531503175407310) = box244_gram112_run96 :=
  run_from_eq (encodedSigns sides) 32 68 0x107371437082437143517341873131707130731073ba43a6b3a5a5747154a793a9537082b371b59075907540731097baa6b8b1a8b186a5747154a893a7938793a95370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154a893a793a95370828672b8916381873176314031759075407310b8a9b186819573a4a5747154a893a7939083a953985391538053a143708286724351873176317531503175407310 box244_gram112_run0_eq (run_from_eq (encodedSigns sides) 32 36 0x107371437082437143517341873131707130731073ba43a6b3a5a5747154a793a9537082b371b59075907540731097baa6b8b1a8b186a5747154a893a7938793a95370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154a893a793a9537082 box244_gram112_run32_eq (run_from_eq (encodedSigns sides) 32 4 0x107371437082437143517341873131707130731073ba43a6b3a5a5747154a793a9537082b371b59075907540731097baa6b8b1a8b186a5747154a893a7938793a95370828672b891 box244_gram112_run64_eq (box244_gram112_run96_eq)))

def box244_gram112 : Tree 12 := .close 100 0x107371437082437143517341873131707130731073ba43a6b3a5a5747154a793a9537082b371b59075907540731097baa6b8b1a8b186a5747154a893a7938793a95370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154a893a793a95370828672b8916381873176314031759075407310b8a9b186819573a4a5747154a893a7939083a953985391538053a143708286724351873176317531503175407310
private theorem box244_gram112_checked : box244_gram112.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram111_left = true :=
  Tree.checkToFrom_close_eq box244_gram112_run (by decide +kernel)

private def box244_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram111_right.bind (run (encodedSigns sides) 13 0x70414031437031707130715470828731753173a4815380534351))).map Grid.toRows)
private def box244_gram113_run0 : Option (Grid 12) := box244_gram113_run0Rows.map Grid.ofRows
private theorem box244_gram113_run0_eq : (box244_gram111_right.bind (run (encodedSigns sides) 13 0x70414031437031707130715470828731753173a4815380534351)) = box244_gram113_run0 := by decide +kernel

private theorem box244_gram113_run : box244_gram111_right.bind (run (encodedSigns sides) 13 0x70414031437031707130715470828731753173a4815380534351) = box244_gram113_run0 :=
  box244_gram113_run0_eq

def box244_gram113 : Tree 12 := .close 13 0x70414031437031707130715470828731753173a4815380534351
private theorem box244_gram113_checked : box244_gram113.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram111_right = true :=
  Tree.checkToFrom_close_eq box244_gram113_run (by decide +kernel)

def box244_gram111 : Tree 12 := .split 65 0xb8a94031819573a4a5747154b893a8939173a95370828731753175407310b3a943a6819573a4a57471549173a9537082a7318731753164314031731043a673a4a5747154a1437082a7318731753164317310b1a843a673a47154a143708287317531643143a673a46381a73164317590819573a47394908391538053435150316310 3 5 (-87225488691191) box244_gram112 box244_gram113
private theorem box244_gram111_checked : box244_gram111.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram110_left = true :=
  Tree.checkToFrom_split_eq box244_gram111_run box244_gram111_left_eq box244_gram111_right_eq box244_gram112_checked box244_gram113_checked

private def box244_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram110_right.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a471547062763175907540731043a6715470627631643175907540731073a4715470627631759075407310706276314031731043a673a471947062763164319450731043a673a4719464314031a750945043a6a043706263817631643160314031759073a47394908391538153805363814351a731503173106310))).map Grid.toRows)
private def box244_gram114_run0 : Option (Grid 12) := box244_gram114_run0Rows.map Grid.ofRows
private theorem box244_gram114_run0_eq : (box244_gram110_right.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a471547062763175907540731043a6715470627631643175907540731073a4715470627631759075407310706276314031731043a673a471947062763164319450731043a673a4719464314031a750945043a6a043706263817631643160314031759073a47394908391538153805363814351a731503173106310)) = box244_gram114_run0 := by decide +kernel

private def box244_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram114_run0.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a471547062763175907540731043a6715470627631643175907540731073a4715470627631759075407310706276314031731043a673a471947062))).map Grid.toRows)
private def box244_gram114_run32 : Option (Grid 12) := box244_gram114_run32Rows.map Grid.ofRows
private theorem box244_gram114_run32_eq : (box244_gram114_run0.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a471547062763175907540731043a6715470627631643175907540731073a4715470627631759075407310706276314031731043a673a471947062)) = box244_gram114_run32 := by decide +kernel

private def box244_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram114_run32.bind (run (encodedSigns sides) 23 0x71547062763175907540731071547062763175907540731071547062763175907540731071547062763140317590))).map Grid.toRows)
private def box244_gram114_run64 : Option (Grid 12) := box244_gram114_run64Rows.map Grid.ofRows
private theorem box244_gram114_run64_eq : (box244_gram114_run32.bind (run (encodedSigns sides) 23 0x71547062763175907540731071547062763175907540731071547062763175907540731071547062763140317590)) = box244_gram114_run64 := by decide +kernel

private theorem box244_gram114_run : box244_gram110_right.bind (run (encodedSigns sides) 87 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a471547062763175907540731043a6715470627631643175907540731073a4715470627631759075407310706276314031731043a673a471947062763164319450731043a673a4719464314031a750945043a6a043706263817631643160314031759073a47394908391538153805363814351a731503173106310) = box244_gram114_run64 :=
  run_from_eq (encodedSigns sides) 32 55 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a471547062763175907540731043a6715470627631643175907540731073a4715470627631759075407310706276314031731043a673a471947062763164319450731043a673a4719464314031a750945043a6a043706263817631643160314031759073a47394908391538153805363814351a731503173106310 box244_gram114_run0_eq (run_from_eq (encodedSigns sides) 32 23 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a471547062763175907540731043a6715470627631643175907540731073a4715470627631759075407310706276314031731043a673a471947062 box244_gram114_run32_eq (box244_gram114_run64_eq))

private def box244_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram114_run64 0 0 3 5 (-87225488691191) false).map Grid.toRows)
private def box244_gram114_left : Option (Grid 12) := box244_gram114_leftRows.map Grid.ofRows
private theorem box244_gram114_left_eq : splitChild? (encodedSigns sides) box244_gram114_run64 0 0 3 5 (-87225488691191) false = box244_gram114_left := by decide +kernel

private def box244_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram114_run64 0 0 3 5 (-87225488691191) true).map Grid.toRows)
private def box244_gram114_right : Option (Grid 12) := box244_gram114_rightRows.map Grid.ofRows
private theorem box244_gram114_right_eq : splitChild? (encodedSigns sides) box244_gram114_run64 0 0 3 5 (-87225488691191) true = box244_gram114_right := by decide +kernel

private def box244_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram114_left.bind (run (encodedSigns sides) 32 0x73a575a4a574a75475a3a793a593a973a95375909750754073104097a5747154a793a953708275909750754073104097a5747154a7938793a95370827590945075407310a564715487937082873164314031759075407310819573a47154908398539153805370624351763165315031759075407310))).map Grid.toRows)
private def box244_gram115_run0 : Option (Grid 12) := box244_gram115_run0Rows.map Grid.ofRows
private theorem box244_gram115_run0_eq : (box244_gram114_left.bind (run (encodedSigns sides) 32 0x73a575a4a574a75475a3a793a593a973a95375909750754073104097a5747154a793a953708275909750754073104097a5747154a7938793a95370827590945075407310a564715487937082873164314031759075407310819573a47154908398539153805370624351763165315031759075407310)) = box244_gram115_run0 := by decide +kernel

private def box244_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram115_run0.bind (run (encodedSigns sides) 27 0x73a575a4a574a75475a3a793a593a973a95375909750754073104097a5747154a793a953708275909750754073104097a5747154a793))).map Grid.toRows)
private def box244_gram115_run32 : Option (Grid 12) := box244_gram115_run32Rows.map Grid.ofRows
private theorem box244_gram115_run32_eq : (box244_gram115_run0.bind (run (encodedSigns sides) 27 0x73a575a4a574a75475a3a793a593a973a95375909750754073104097a5747154a793a953708275909750754073104097a5747154a793)) = box244_gram115_run32 := by decide +kernel

private theorem box244_gram115_run : box244_gram114_left.bind (run (encodedSigns sides) 59 0x73a575a4a574a75475a3a793a593a973a95375909750754073104097a5747154a793a953708275909750754073104097a5747154a7938793a95370827590945075407310a564715487937082873164314031759075407310819573a47154908398539153805370624351763165315031759075407310) = box244_gram115_run32 :=
  run_from_eq (encodedSigns sides) 32 27 0x73a575a4a574a75475a3a793a593a973a95375909750754073104097a5747154a793a953708275909750754073104097a5747154a7938793a95370827590945075407310a564715487937082873164314031759075407310819573a47154908398539153805370624351763165315031759075407310 box244_gram115_run0_eq (box244_gram115_run32_eq)

def box244_gram115 : Tree 12 := .close 59 0x73a575a4a574a75475a3a793a593a973a95375909750754073104097a5747154a793a953708275909750754073104097a5747154a7938793a95370827590945075407310a564715487937082873164314031759075407310819573a47154908398539153805370624351763165315031759075407310
private theorem box244_gram115_checked : box244_gram115.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram114_left = true :=
  Tree.checkToFrom_close_eq box244_gram115_run (by decide +kernel)

private def box244_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram114_right.bind (run (encodedSigns sides) 20 0x73417130731073a47143708287317130731043a6708287316431879073a498538153805343515031))).map Grid.toRows)
private def box244_gram116_run0 : Option (Grid 12) := box244_gram116_run0Rows.map Grid.ofRows
private theorem box244_gram116_run0_eq : (box244_gram114_right.bind (run (encodedSigns sides) 20 0x73417130731073a47143708287317130731043a6708287316431879073a498538153805343515031)) = box244_gram116_run0 := by decide +kernel

private theorem box244_gram116_run : box244_gram114_right.bind (run (encodedSigns sides) 20 0x73417130731073a47143708287317130731043a6708287316431879073a498538153805343515031) = box244_gram116_run0 :=
  box244_gram116_run0_eq

def box244_gram116 : Tree 12 := .close 20 0x73417130731073a47143708287317130731043a6708287316431879073a498538153805343515031
private theorem box244_gram116_checked : box244_gram116.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram114_right = true :=
  Tree.checkToFrom_close_eq box244_gram116_run (by decide +kernel)

def box244_gram114 : Tree 12 := .split 87 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a471547062763175907540731043a6715470627631643175907540731073a4715470627631759075407310706276314031731043a673a471947062763164319450731043a673a4719464314031a750945043a6a043706263817631643160314031759073a47394908391538153805363814351a731503173106310 3 5 (-87225488691191) box244_gram115 box244_gram116
private theorem box244_gram114_checked : box244_gram114.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram110_right = true :=
  Tree.checkToFrom_split_eq box244_gram114_run box244_gram114_left_eq box244_gram114_right_eq box244_gram115_checked box244_gram116_checked

def box244_gram110 : Tree 12 := .split 3 0x918398538153 1 3 (81911987200920) box244_gram111 box244_gram114
private theorem box244_gram110_checked : box244_gram110.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram109_left = true :=
  Tree.checkToFrom_split_eq box244_gram110_run box244_gram110_left_eq box244_gram110_right_eq box244_gram111_checked box244_gram114_checked

private def box244_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram109_right.bind (run (encodedSigns sides) 27 0x43a673a471547531643143a673a46381a731643143a6819573a4a1639153638164317590a75073949183908398538153a05380534351))).map Grid.toRows)
private def box244_gram117_run0 : Option (Grid 12) := box244_gram117_run0Rows.map Grid.ofRows
private theorem box244_gram117_run0_eq : (box244_gram109_right.bind (run (encodedSigns sides) 27 0x43a673a471547531643143a673a46381a731643143a6819573a4a1639153638164317590a75073949183908398538153a05380534351)) = box244_gram117_run0 := by decide +kernel

private theorem box244_gram117_run : box244_gram109_right.bind (run (encodedSigns sides) 27 0x43a673a471547531643143a673a46381a731643143a6819573a4a1639153638164317590a75073949183908398538153a05380534351) = box244_gram117_run0 :=
  box244_gram117_run0_eq

private def box244_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram117_run0 0 0 1 3 (81911987200920) false).map Grid.toRows)
private def box244_gram117_left : Option (Grid 12) := box244_gram117_leftRows.map Grid.ofRows
private theorem box244_gram117_left_eq : splitChild? (encodedSigns sides) box244_gram117_run0 0 0 1 3 (81911987200920) false = box244_gram117_left := by decide +kernel

private def box244_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram117_run0 0 0 1 3 (81911987200920) true).map Grid.toRows)
private def box244_gram117_right : Option (Grid 12) := box244_gram117_rightRows.map Grid.ofRows
private theorem box244_gram117_right_eq : splitChild? (encodedSigns sides) box244_gram117_run0 0 0 1 3 (81911987200920) true = box244_gram117_right := by decide +kernel

private def box244_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram117_left.bind (run (encodedSigns sides) 23 0x704140313170713043a673a47154708287317531643143a673a463a4739471548153805343517531643150316310))).map Grid.toRows)
private def box244_gram118_run0 : Option (Grid 12) := box244_gram118_run0Rows.map Grid.ofRows
private theorem box244_gram118_run0_eq : (box244_gram117_left.bind (run (encodedSigns sides) 23 0x704140313170713043a673a47154708287317531643143a673a463a4739471548153805343517531643150316310)) = box244_gram118_run0 := by decide +kernel

private theorem box244_gram118_run : box244_gram117_left.bind (run (encodedSigns sides) 23 0x704140313170713043a673a47154708287317531643143a673a463a4739471548153805343517531643150316310) = box244_gram118_run0 :=
  box244_gram118_run0_eq

def box244_gram118 : Tree 12 := .close 23 0x704140313170713043a673a47154708287317531643143a673a463a4739471548153805343517531643150316310
private theorem box244_gram118_checked : box244_gram118.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram117_left = true :=
  Tree.checkToFrom_close_eq box244_gram118_run (by decide +kernel)

private def box244_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram117_right.bind (run (encodedSigns sides) 32 0x7310715470827341873175317540713043a6819573a471549173805370825041873175316431403143a6819573a47394715491538053638143517531643150316310))).map Grid.toRows)
private def box244_gram119_run0 : Option (Grid 12) := box244_gram119_run0Rows.map Grid.ofRows
private theorem box244_gram119_run0_eq : (box244_gram117_right.bind (run (encodedSigns sides) 32 0x7310715470827341873175317540713043a6819573a471549173805370825041873175316431403143a6819573a47394715491538053638143517531643150316310)) = box244_gram119_run0 := by decide +kernel

private def box244_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram119_run0.bind (run (encodedSigns sides) 1 0x7310))).map Grid.toRows)
private def box244_gram119_run32 : Option (Grid 12) := box244_gram119_run32Rows.map Grid.ofRows
private theorem box244_gram119_run32_eq : (box244_gram119_run0.bind (run (encodedSigns sides) 1 0x7310)) = box244_gram119_run32 := by decide +kernel

private theorem box244_gram119_run : box244_gram117_right.bind (run (encodedSigns sides) 33 0x7310715470827341873175317540713043a6819573a471549173805370825041873175316431403143a6819573a47394715491538053638143517531643150316310) = box244_gram119_run32 :=
  run_from_eq (encodedSigns sides) 32 1 0x7310715470827341873175317540713043a6819573a471549173805370825041873175316431403143a6819573a47394715491538053638143517531643150316310 box244_gram119_run0_eq (box244_gram119_run32_eq)

def box244_gram119 : Tree 12 := .close 33 0x7310715470827341873175317540713043a6819573a471549173805370825041873175316431403143a6819573a47394715491538053638143517531643150316310
private theorem box244_gram119_checked : box244_gram119.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram117_right = true :=
  Tree.checkToFrom_close_eq box244_gram119_run (by decide +kernel)

def box244_gram117 : Tree 12 := .split 27 0x43a673a471547531643143a673a46381a731643143a6819573a4a1639153638164317590a75073949183908398538153a05380534351 1 3 (81911987200920) box244_gram118 box244_gram119
private theorem box244_gram117_checked : box244_gram117.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram109_right = true :=
  Tree.checkToFrom_split_eq box244_gram117_run box244_gram117_left_eq box244_gram117_right_eq box244_gram118_checked box244_gram119_checked

def box244_gram109 : Tree 12 := .split 8 0xa9856310608380536381809550316310 3 5 (-82002146285602) box244_gram110 box244_gram117
private theorem box244_gram109_checked : box244_gram109.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram108_left = true :=
  Tree.checkToFrom_split_eq box244_gram109_run box244_gram109_left_eq box244_gram109_right_eq box244_gram110_checked box244_gram117_checked

private def box244_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram108_right.bind (run (encodedSigns sides) 14 0x43a66381a731a186a985a86381636381863163108095602121307310))).map Grid.toRows)
private def box244_gram120_run0 : Option (Grid 12) := box244_gram120_run0Rows.map Grid.ofRows
private theorem box244_gram120_run0_eq : (box244_gram108_right.bind (run (encodedSigns sides) 14 0x43a66381a731a186a985a86381636381863163108095602121307310)) = box244_gram120_run0 := by decide +kernel

private theorem box244_gram120_run : box244_gram108_right.bind (run (encodedSigns sides) 14 0x43a66381a731a186a985a86381636381863163108095602121307310) = box244_gram120_run0 :=
  box244_gram120_run0_eq

private def box244_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram120_run0 0 0 3 5 (-82002146285602) false).map Grid.toRows)
private def box244_gram120_left : Option (Grid 12) := box244_gram120_leftRows.map Grid.ofRows
private theorem box244_gram120_left_eq : splitChild? (encodedSigns sides) box244_gram120_run0 0 0 3 5 (-82002146285602) false = box244_gram120_left := by decide +kernel

private def box244_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram120_run0 0 0 3 5 (-82002146285602) true).map Grid.toRows)
private def box244_gram120_right : Option (Grid 12) := box244_gram120_rightRows.map Grid.ofRows
private theorem box244_gram120_right_eq : splitChild? (encodedSigns sides) box244_gram120_run0 0 0 3 5 (-82002146285602) true = box244_gram120_right := by decide +kernel

private def box244_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram120_left.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a4216332813210216332813210216332813210216332813210216332813210216332817590a750754032102163328150617590a0314031321065a873a4a89360832163a9539853a153a053905380533281506143516531))).map Grid.toRows)
private def box244_gram121_run0 : Option (Grid 12) := box244_gram121_run0Rows.map Grid.ofRows
private theorem box244_gram121_run0_eq : (box244_gram120_left.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a4216332813210216332813210216332813210216332813210216332813210216332817590a750754032102163328150617590a0314031321065a873a4a89360832163a9539853a153a053905380533281506143516531)) = box244_gram121_run0 := by decide +kernel

private def box244_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram121_run0.bind (run (encodedSigns sides) 28 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a421633281321021633281321021633281321021633281))).map Grid.toRows)
private def box244_gram121_run32 : Option (Grid 12) := box244_gram121_run32Rows.map Grid.ofRows
private theorem box244_gram121_run32_eq : (box244_gram121_run0.bind (run (encodedSigns sides) 28 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a421633281321021633281321021633281321021633281)) = box244_gram121_run32 := by decide +kernel

private theorem box244_gram121_run : box244_gram120_left.bind (run (encodedSigns sides) 60 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a4216332813210216332813210216332813210216332813210216332813210216332817590a750754032102163328150617590a0314031321065a873a4a89360832163a9539853a153a053905380533281506143516531) = box244_gram121_run32 :=
  run_from_eq (encodedSigns sides) 32 28 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a4216332813210216332813210216332813210216332813210216332813210216332817590a750754032102163328150617590a0314031321065a873a4a89360832163a9539853a153a053905380533281506143516531 box244_gram121_run0_eq (box244_gram121_run32_eq)

private def box244_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram121_run32 0 0 1 3 (102769293189402) false).map Grid.toRows)
private def box244_gram121_left : Option (Grid 12) := box244_gram121_leftRows.map Grid.ofRows
private theorem box244_gram121_left_eq : splitChild? (encodedSigns sides) box244_gram121_run32 0 0 1 3 (102769293189402) false = box244_gram121_left := by decide +kernel

private def box244_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram121_run32 0 0 1 3 (102769293189402) true).map Grid.toRows)
private def box244_gram121_right : Option (Grid 12) := box244_gram121_rightRows.map Grid.ofRows
private theorem box244_gram121_right_eq : splitChild? (encodedSigns sides) box244_gram121_run32 0 0 1 3 (102769293189402) true = box244_gram121_right := by decide +kernel

private def box244_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram121_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310))).map Grid.toRows)
private def box244_gram122_run0 : Option (Grid 12) := box244_gram122_run0Rows.map Grid.ofRows
private theorem box244_gram122_run0_eq : (box244_gram121_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310)) = box244_gram122_run0 := by decide +kernel

private def box244_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram122_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4))).map Grid.toRows)
private def box244_gram122_run32 : Option (Grid 12) := box244_gram122_run32Rows.map Grid.ofRows
private theorem box244_gram122_run32_eq : (box244_gram122_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4)) = box244_gram122_run32 := by decide +kernel

private def box244_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram122_run32.bind (run (encodedSigns sides) 22 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a953))).map Grid.toRows)
private def box244_gram122_run64 : Option (Grid 12) := box244_gram122_run64Rows.map Grid.ofRows
private theorem box244_gram122_run64_eq : (box244_gram122_run32.bind (run (encodedSigns sides) 22 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a953)) = box244_gram122_run64 := by decide +kernel

private theorem box244_gram122_run : box244_gram121_left.bind (run (encodedSigns sides) 86 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310) = box244_gram122_run64 :=
  run_from_eq (encodedSigns sides) 32 54 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310 box244_gram122_run0_eq (run_from_eq (encodedSigns sides) 32 22 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4 box244_gram122_run32_eq (box244_gram122_run64_eq))

def box244_gram122 : Tree 12 := .close 86 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310
private theorem box244_gram122_checked : box244_gram122.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram121_left = true :=
  Tree.checkToFrom_close_eq box244_gram122_run (by decide +kernel)

private def box244_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram121_right.bind (run (encodedSigns sides) 7 0x8163638281623261863121306310))).map Grid.toRows)
private def box244_gram123_run0 : Option (Grid 12) := box244_gram123_run0Rows.map Grid.ofRows
private theorem box244_gram123_run0_eq : (box244_gram121_right.bind (run (encodedSigns sides) 7 0x8163638281623261863121306310)) = box244_gram123_run0 := by decide +kernel

private theorem box244_gram123_run : box244_gram121_right.bind (run (encodedSigns sides) 7 0x8163638281623261863121306310) = box244_gram123_run0 :=
  box244_gram123_run0_eq

def box244_gram123 : Tree 12 := .close 7 0x8163638281623261863121306310
private theorem box244_gram123_checked : box244_gram123.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram121_right = true :=
  Tree.checkToFrom_close_eq box244_gram123_run (by decide +kernel)

def box244_gram121 : Tree 12 := .split 60 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a4216332813210216332813210216332813210216332813210216332813210216332817590a750754032102163328150617590a0314031321065a873a4a89360832163a9539853a153a053905380533281506143516531 1 3 (102769293189402) box244_gram122 box244_gram123
private theorem box244_gram121_checked : box244_gram121.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram120_left = true :=
  Tree.checkToFrom_split_eq box244_gram121_run box244_gram121_left_eq box244_gram121_right_eq box244_gram122_checked box244_gram123_checked

private def box244_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram120_right.bind (run (encodedSigns sides) 16 0x3281216332813210216332813210216332813210216332102163328121633281))).map Grid.toRows)
private def box244_gram124_run0 : Option (Grid 12) := box244_gram124_run0Rows.map Grid.ofRows
private theorem box244_gram124_run0_eq : (box244_gram120_right.bind (run (encodedSigns sides) 16 0x3281216332813210216332813210216332813210216332102163328121633281)) = box244_gram124_run0 := by decide +kernel

private theorem box244_gram124_run : box244_gram120_right.bind (run (encodedSigns sides) 16 0x3281216332813210216332813210216332813210216332102163328121633281) = box244_gram124_run0 :=
  box244_gram124_run0_eq

private def box244_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram124_run0 0 0 1 3 (102769293189402) false).map Grid.toRows)
private def box244_gram124_left : Option (Grid 12) := box244_gram124_leftRows.map Grid.ofRows
private theorem box244_gram124_left_eq : splitChild? (encodedSigns sides) box244_gram124_run0 0 0 1 3 (102769293189402) false = box244_gram124_left := by decide +kernel

private def box244_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box244_gram124_run0 0 0 1 3 (102769293189402) true).map Grid.toRows)
private def box244_gram124_right : Option (Grid 12) := box244_gram124_rightRows.map Grid.ofRows
private theorem box244_gram124_right_eq : splitChild? (encodedSigns sides) box244_gram124_run0 0 0 1 3 (102769293189402) true = box244_gram124_right := by decide +kernel

private def box244_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram124_left.bind (run (encodedSigns sides) 32 0xa073a053a743a04370624371734176317130731073a4715470627631403175907540731043a673a471a47062763164314031a7507350754043a673a4a5646583a04370626381763164314031759043a673a49083a16381638053645143516531603150316310))).map Grid.toRows)
private def box244_gram125_run0 : Option (Grid 12) := box244_gram125_run0Rows.map Grid.ofRows
private theorem box244_gram125_run0_eq : (box244_gram124_left.bind (run (encodedSigns sides) 32 0xa073a053a743a04370624371734176317130731073a4715470627631403175907540731043a673a471a47062763164314031a7507350754043a673a4a5646583a04370626381763164314031759043a673a49083a16381638053645143516531603150316310)) = box244_gram125_run0 := by decide +kernel

private def box244_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram125_run0.bind (run (encodedSigns sides) 19 0xa073a053a743a04370624371734176317130731073a4715470627631403175907540731043a6))).map Grid.toRows)
private def box244_gram125_run32 : Option (Grid 12) := box244_gram125_run32Rows.map Grid.ofRows
private theorem box244_gram125_run32_eq : (box244_gram125_run0.bind (run (encodedSigns sides) 19 0xa073a053a743a04370624371734176317130731073a4715470627631403175907540731043a6)) = box244_gram125_run32 := by decide +kernel

private theorem box244_gram125_run : box244_gram124_left.bind (run (encodedSigns sides) 51 0xa073a053a743a04370624371734176317130731073a4715470627631403175907540731043a673a471a47062763164314031a7507350754043a673a4a5646583a04370626381763164314031759043a673a49083a16381638053645143516531603150316310) = box244_gram125_run32 :=
  run_from_eq (encodedSigns sides) 32 19 0xa073a053a743a04370624371734176317130731073a4715470627631403175907540731043a673a471a47062763164314031a7507350754043a673a4a5646583a04370626381763164314031759043a673a49083a16381638053645143516531603150316310 box244_gram125_run0_eq (box244_gram125_run32_eq)

def box244_gram125 : Tree 12 := .close 51 0xa073a053a743a04370624371734176317130731073a4715470627631403175907540731043a673a471a47062763164314031a7507350754043a673a4a5646583a04370626381763164314031759043a673a49083a16381638053645143516531603150316310
private theorem box244_gram125_checked : box244_gram125.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram124_left = true :=
  Tree.checkToFrom_close_eq box244_gram125_run (by decide +kernel)

private def box244_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram124_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310))).map Grid.toRows)
private def box244_gram126_run0 : Option (Grid 12) := box244_gram126_run0Rows.map Grid.ofRows
private theorem box244_gram126_run0_eq : (box244_gram124_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310)) = box244_gram126_run0 := by decide +kernel

private theorem box244_gram126_run : box244_gram124_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310) = box244_gram126_run0 :=
  box244_gram126_run0_eq

def box244_gram126 : Tree 12 := .close 8 0x81636382816263813261863121306310
private theorem box244_gram126_checked : box244_gram126.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram124_right = true :=
  Tree.checkToFrom_close_eq box244_gram126_run (by decide +kernel)

def box244_gram124 : Tree 12 := .split 16 0x3281216332813210216332813210216332813210216332102163328121633281 1 3 (102769293189402) box244_gram125 box244_gram126
private theorem box244_gram124_checked : box244_gram124.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram120_right = true :=
  Tree.checkToFrom_split_eq box244_gram124_run box244_gram124_left_eq box244_gram124_right_eq box244_gram125_checked box244_gram126_checked

def box244_gram120 : Tree 12 := .split 14 0x43a66381a731a186a985a86381636381863163108095602121307310 3 5 (-82002146285602) box244_gram121 box244_gram124
private theorem box244_gram120_checked : box244_gram120.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram108_right = true :=
  Tree.checkToFrom_split_eq box244_gram120_run box244_gram120_left_eq box244_gram120_right_eq box244_gram121_checked box244_gram124_checked

def box244_gram108 : Tree 12 := .split 1 0x9853 1 3 (92340640195161) box244_gram109 box244_gram120
theorem box244_gram108_checked : box244_gram108.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram94_right = true :=
  Tree.checkToFrom_split_eq box244_gram108_run box244_gram108_left_eq box244_gram108_right_eq box244_gram109_checked box244_gram120_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
