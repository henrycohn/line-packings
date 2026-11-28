module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box241.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box241.Bounds

/-! # Motion replay on coherence interval 241
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box241_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram94_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box241_gram108_run0 : Option (Grid 12) := box241_gram108_run0Rows.map Grid.ofRows
private theorem box241_gram108_run0_eq : (box241_gram94_right.bind (run (encodedSigns sides) 1 0x9853)) = box241_gram108_run0 := by decide +kernel

private theorem box241_gram108_run : box241_gram94_right.bind (run (encodedSigns sides) 1 0x9853) = box241_gram108_run0 :=
  box241_gram108_run0_eq

private def box241_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram108_run0 0 0 1 3 (92280373827314) false).map Grid.toRows)
private def box241_gram108_left : Option (Grid 12) := box241_gram108_leftRows.map Grid.ofRows
private theorem box241_gram108_left_eq : splitChild? (encodedSigns sides) box241_gram108_run0 0 0 1 3 (92280373827314) false = box241_gram108_left := by decide +kernel

private def box241_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram108_run0 0 0 1 3 (92280373827314) true).map Grid.toRows)
private def box241_gram108_right : Option (Grid 12) := box241_gram108_rightRows.map Grid.ofRows
private theorem box241_gram108_right_eq : splitChild? (encodedSigns sides) box241_gram108_run0 0 0 1 3 (92280373827314) true = box241_gram108_right := by decide +kernel

private def box241_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram108_left.bind (run (encodedSigns sides) 7 0x6310608380538095a98550316310))).map Grid.toRows)
private def box241_gram109_run0 : Option (Grid 12) := box241_gram109_run0Rows.map Grid.ofRows
private theorem box241_gram109_run0_eq : (box241_gram108_left.bind (run (encodedSigns sides) 7 0x6310608380538095a98550316310)) = box241_gram109_run0 := by decide +kernel

private theorem box241_gram109_run : box241_gram108_left.bind (run (encodedSigns sides) 7 0x6310608380538095a98550316310) = box241_gram109_run0 :=
  box241_gram109_run0_eq

private def box241_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram109_run0 0 0 3 5 (-81975072256618) false).map Grid.toRows)
private def box241_gram109_left : Option (Grid 12) := box241_gram109_leftRows.map Grid.ofRows
private theorem box241_gram109_left_eq : splitChild? (encodedSigns sides) box241_gram109_run0 0 0 3 5 (-81975072256618) false = box241_gram109_left := by decide +kernel

private def box241_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram109_run0 0 0 3 5 (-81975072256618) true).map Grid.toRows)
private def box241_gram109_right : Option (Grid 12) := box241_gram109_rightRows.map Grid.ofRows
private theorem box241_gram109_right_eq : splitChild? (encodedSigns sides) box241_gram109_run0 0 0 3 5 (-81975072256618) true = box241_gram109_right := by decide +kernel

private def box241_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153))).map Grid.toRows)
private def box241_gram110_run0 : Option (Grid 12) := box241_gram110_run0Rows.map Grid.ofRows
private theorem box241_gram110_run0_eq : (box241_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153)) = box241_gram110_run0 := by decide +kernel

private theorem box241_gram110_run : box241_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153) = box241_gram110_run0 :=
  box241_gram110_run0_eq

private def box241_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram110_run0 0 0 1 3 (81828216961994) false).map Grid.toRows)
private def box241_gram110_left : Option (Grid 12) := box241_gram110_leftRows.map Grid.ofRows
private theorem box241_gram110_left_eq : splitChild? (encodedSigns sides) box241_gram110_run0 0 0 1 3 (81828216961994) false = box241_gram110_left := by decide +kernel

private def box241_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram110_run0 0 0 1 3 (81828216961994) true).map Grid.toRows)
private def box241_gram110_right : Option (Grid 12) := box241_gram110_rightRows.map Grid.ofRows
private theorem box241_gram110_right_eq : splitChild? (encodedSigns sides) box241_gram110_run0 0 0 1 3 (81828216961994) true = box241_gram110_right := by decide +kernel

private def box241_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram110_left.bind (run (encodedSigns sides) 32 0x4031b3a943a6819573a4a5747154917370826381a7318731753164317540731043a6819573a471549173a953a14370828731753164314031731043a673a471547082a73187317531643143a673a46381a73164317590819573a47394908391538053435150316310))).map Grid.toRows)
private def box241_gram111_run0 : Option (Grid 12) := box241_gram111_run0Rows.map Grid.ofRows
private theorem box241_gram111_run0_eq : (box241_gram110_left.bind (run (encodedSigns sides) 32 0x4031b3a943a6819573a4a5747154917370826381a7318731753164317540731043a6819573a471549173a953a14370828731753164314031731043a673a471547082a73187317531643143a673a46381a73164317590819573a47394908391538053435150316310)) = box241_gram111_run0 := by decide +kernel

private def box241_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram111_run0.bind (run (encodedSigns sides) 20 0x4031b3a943a6819573a4a5747154917370826381a7318731753164317540731043a6819573a47154))).map Grid.toRows)
private def box241_gram111_run32 : Option (Grid 12) := box241_gram111_run32Rows.map Grid.ofRows
private theorem box241_gram111_run32_eq : (box241_gram111_run0.bind (run (encodedSigns sides) 20 0x4031b3a943a6819573a4a5747154917370826381a7318731753164317540731043a6819573a47154)) = box241_gram111_run32 := by decide +kernel

private theorem box241_gram111_run : box241_gram110_left.bind (run (encodedSigns sides) 52 0x4031b3a943a6819573a4a5747154917370826381a7318731753164317540731043a6819573a471549173a953a14370828731753164314031731043a673a471547082a73187317531643143a673a46381a73164317590819573a47394908391538053435150316310) = box241_gram111_run32 :=
  run_from_eq (encodedSigns sides) 32 20 0x4031b3a943a6819573a4a5747154917370826381a7318731753164317540731043a6819573a471549173a953a14370828731753164314031731043a673a471547082a73187317531643143a673a46381a73164317590819573a47394908391538053435150316310 box241_gram111_run0_eq (box241_gram111_run32_eq)

private def box241_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram111_run32 0 0 3 5 (-87215836218740) false).map Grid.toRows)
private def box241_gram111_left : Option (Grid 12) := box241_gram111_leftRows.map Grid.ofRows
private theorem box241_gram111_left_eq : splitChild? (encodedSigns sides) box241_gram111_run32 0 0 3 5 (-87215836218740) false = box241_gram111_left := by decide +kernel

private def box241_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram111_run32 0 0 3 5 (-87215836218740) true).map Grid.toRows)
private def box241_gram111_right : Option (Grid 12) := box241_gram111_rightRows.map Grid.ofRows
private theorem box241_gram111_right_eq : splitChild? (encodedSigns sides) box241_gram111_run32 0 0 3 5 (-87215836218740) true = box241_gram111_right := by decide +kernel

private def box241_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram111_left.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b7b3a773a4715497a3a793a9537082b371403175907540731097ba43a6b186a5747154a7938793a95370828672b891873176316431759075407310b1a8b18673a4a5747154a793a95370828672b8916381873176314031759075407310b8a9b1a843a6819573a4a5747154b893a893a7939083a9539853a153915380537082873175316431503175407310))).map Grid.toRows)
private def box241_gram112_run0 : Option (Grid 12) := box241_gram112_run0Rows.map Grid.ofRows
private theorem box241_gram112_run0_eq : (box241_gram111_left.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b7b3a773a4715497a3a793a9537082b371403175907540731097ba43a6b186a5747154a7938793a95370828672b891873176316431759075407310b1a8b18673a4a5747154a793a95370828672b8916381873176314031759075407310b8a9b1a843a6819573a4a5747154b893a893a7939083a9539853a153915380537082873175316431503175407310)) = box241_gram112_run0 := by decide +kernel

private def box241_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram112_run0.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b7b3a773a4715497a3a793a9537082b371403175907540731097ba43a6b186a5747154a7938793a95370828672b891873176316431759075407310b1a8b18673a4a5747154a793a9537082))).map Grid.toRows)
private def box241_gram112_run32 : Option (Grid 12) := box241_gram112_run32Rows.map Grid.ofRows
private theorem box241_gram112_run32_eq : (box241_gram112_run0.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b7b3a773a4715497a3a793a9537082b371403175907540731097ba43a6b186a5747154a7938793a95370828672b891873176316431759075407310b1a8b18673a4a5747154a793a9537082)) = box241_gram112_run32 := by decide +kernel

private def box241_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram112_run32.bind (run (encodedSigns sides) 13 0x7431437031707130731073bab3a9a9b7b3a773a4715497a3a793))).map Grid.toRows)
private def box241_gram112_run64 : Option (Grid 12) := box241_gram112_run64Rows.map Grid.ofRows
private theorem box241_gram112_run64_eq : (box241_gram112_run32.bind (run (encodedSigns sides) 13 0x7431437031707130731073bab3a9a9b7b3a773a4715497a3a793)) = box241_gram112_run64 := by decide +kernel

private theorem box241_gram112_run : box241_gram111_left.bind (run (encodedSigns sides) 77 0x7431437031707130731073bab3a9a9b7b3a773a4715497a3a793a9537082b371403175907540731097ba43a6b186a5747154a7938793a95370828672b891873176316431759075407310b1a8b18673a4a5747154a793a95370828672b8916381873176314031759075407310b8a9b1a843a6819573a4a5747154b893a893a7939083a9539853a153915380537082873175316431503175407310) = box241_gram112_run64 :=
  run_from_eq (encodedSigns sides) 32 45 0x7431437031707130731073bab3a9a9b7b3a773a4715497a3a793a9537082b371403175907540731097ba43a6b186a5747154a7938793a95370828672b891873176316431759075407310b1a8b18673a4a5747154a793a95370828672b8916381873176314031759075407310b8a9b1a843a6819573a4a5747154b893a893a7939083a9539853a153915380537082873175316431503175407310 box241_gram112_run0_eq (run_from_eq (encodedSigns sides) 32 13 0x7431437031707130731073bab3a9a9b7b3a773a4715497a3a793a9537082b371403175907540731097ba43a6b186a5747154a7938793a95370828672b891873176316431759075407310b1a8b18673a4a5747154a793a9537082 box241_gram112_run32_eq (box241_gram112_run64_eq))

def box241_gram112 : Tree 12 := .close 77 0x7431437031707130731073bab3a9a9b7b3a773a4715497a3a793a9537082b371403175907540731097ba43a6b186a5747154a7938793a95370828672b891873176316431759075407310b1a8b18673a4a5747154a793a95370828672b8916381873176314031759075407310b8a9b1a843a6819573a4a5747154b893a893a7939083a9539853a153915380537082873175316431503175407310
private theorem box241_gram112_checked : box241_gram112.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram111_left = true :=
  Tree.checkToFrom_close_eq box241_gram112_run (by decide +kernel)

private def box241_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram111_right.bind (run (encodedSigns sides) 15 0x743143703170713073107154708287317531819573a49853915380534351))).map Grid.toRows)
private def box241_gram113_run0 : Option (Grid 12) := box241_gram113_run0Rows.map Grid.ofRows
private theorem box241_gram113_run0_eq : (box241_gram111_right.bind (run (encodedSigns sides) 15 0x743143703170713073107154708287317531819573a49853915380534351)) = box241_gram113_run0 := by decide +kernel

private theorem box241_gram113_run : box241_gram111_right.bind (run (encodedSigns sides) 15 0x743143703170713073107154708287317531819573a49853915380534351) = box241_gram113_run0 :=
  box241_gram113_run0_eq

def box241_gram113 : Tree 12 := .close 15 0x743143703170713073107154708287317531819573a49853915380534351
private theorem box241_gram113_checked : box241_gram113.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram111_right = true :=
  Tree.checkToFrom_close_eq box241_gram113_run (by decide +kernel)

def box241_gram111 : Tree 12 := .split 52 0x4031b3a943a6819573a4a5747154917370826381a7318731753164317540731043a6819573a471549173a953a14370828731753164314031731043a673a471547082a73187317531643143a673a46381a73164317590819573a47394908391538053435150316310 3 5 (-87215836218740) box241_gram112 box241_gram113
private theorem box241_gram111_checked : box241_gram111.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram110_left = true :=
  Tree.checkToFrom_split_eq box241_gram111_run box241_gram111_left_eq box241_gram111_right_eq box241_gram112_checked box241_gram113_checked

private def box241_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram110_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a67154706276316431759075407310715470627631403175907540731043a6715470627631643175907540731073a4706276314031731043a673a47194706276316431a750945043a673a4638164316031403175907394908391538153a053805363814351a731503173106310))).map Grid.toRows)
private def box241_gram114_run0 : Option (Grid 12) := box241_gram114_run0Rows.map Grid.ofRows
private theorem box241_gram114_run0_eq : (box241_gram110_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a67154706276316431759075407310715470627631403175907540731043a6715470627631643175907540731073a4706276314031731043a673a47194706276316431a750945043a673a4638164316031403175907394908391538153a053805363814351a731503173106310)) = box241_gram114_run0 := by decide +kernel

private def box241_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram114_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a67154706276316431759075407310715470627631403175907540731043a67154706276316431759075407310))).map Grid.toRows)
private def box241_gram114_run32 : Option (Grid 12) := box241_gram114_run32Rows.map Grid.ofRows
private theorem box241_gram114_run32_eq : (box241_gram114_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a67154706276316431759075407310715470627631403175907540731043a67154706276316431759075407310)) = box241_gram114_run32 := by decide +kernel

private def box241_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram114_run32.bind (run (encodedSigns sides) 17 0x71547062763175907540731071547062763175907540731071547062763175907540))).map Grid.toRows)
private def box241_gram114_run64 : Option (Grid 12) := box241_gram114_run64Rows.map Grid.ofRows
private theorem box241_gram114_run64_eq : (box241_gram114_run32.bind (run (encodedSigns sides) 17 0x71547062763175907540731071547062763175907540731071547062763175907540)) = box241_gram114_run64 := by decide +kernel

private theorem box241_gram114_run : box241_gram110_right.bind (run (encodedSigns sides) 81 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a67154706276316431759075407310715470627631403175907540731043a6715470627631643175907540731073a4706276314031731043a673a47194706276316431a750945043a673a4638164316031403175907394908391538153a053805363814351a731503173106310) = box241_gram114_run64 :=
  run_from_eq (encodedSigns sides) 32 49 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a67154706276316431759075407310715470627631403175907540731043a6715470627631643175907540731073a4706276314031731043a673a47194706276316431a750945043a673a4638164316031403175907394908391538153a053805363814351a731503173106310 box241_gram114_run0_eq (run_from_eq (encodedSigns sides) 32 17 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a67154706276316431759075407310715470627631403175907540731043a67154706276316431759075407310 box241_gram114_run32_eq (box241_gram114_run64_eq))

private def box241_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram114_run64 0 0 3 5 (-87215836218740) false).map Grid.toRows)
private def box241_gram114_left : Option (Grid 12) := box241_gram114_leftRows.map Grid.ofRows
private theorem box241_gram114_left_eq : splitChild? (encodedSigns sides) box241_gram114_run64 0 0 3 5 (-87215836218740) false = box241_gram114_left := by decide +kernel

private def box241_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram114_run64 0 0 3 5 (-87215836218740) true).map Grid.toRows)
private def box241_gram114_right : Option (Grid 12) := box241_gram114_rightRows.map Grid.ofRows
private theorem box241_gram114_right_eq : splitChild? (encodedSigns sides) box241_gram114_run64 0 0 3 5 (-87215836218740) true = box241_gram114_right := by decide +kernel

private def box241_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram114_left.bind (run (encodedSigns sides) 32 0xa154a593a973a953a1537310a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5647154879390839853805370624351763165315031759075407310))).map Grid.toRows)
private def box241_gram115_run0 : Option (Grid 12) := box241_gram115_run0Rows.map Grid.ofRows
private theorem box241_gram115_run0_eq : (box241_gram114_left.bind (run (encodedSigns sides) 32 0xa154a593a973a953a1537310a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5647154879390839853805370624351763165315031759075407310)) = box241_gram115_run0 := by decide +kernel

private def box241_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram115_run0.bind (run (encodedSigns sides) 10 0xa154a593a973a953a1537310a5747154a793a953))).map Grid.toRows)
private def box241_gram115_run32 : Option (Grid 12) := box241_gram115_run32Rows.map Grid.ofRows
private theorem box241_gram115_run32_eq : (box241_gram115_run0.bind (run (encodedSigns sides) 10 0xa154a593a973a953a1537310a5747154a793a953)) = box241_gram115_run32 := by decide +kernel

private theorem box241_gram115_run : box241_gram114_left.bind (run (encodedSigns sides) 42 0xa154a593a973a953a1537310a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5647154879390839853805370624351763165315031759075407310) = box241_gram115_run32 :=
  run_from_eq (encodedSigns sides) 32 10 0xa154a593a973a953a1537310a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5647154879390839853805370624351763165315031759075407310 box241_gram115_run0_eq (box241_gram115_run32_eq)

def box241_gram115 : Tree 12 := .close 42 0xa154a593a973a953a1537310a5747154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5647154879390839853805370624351763165315031759075407310
private theorem box241_gram115_checked : box241_gram115.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram114_left = true :=
  Tree.checkToFrom_close_eq box241_gram115_run (by decide +kernel)

private def box241_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram114_right.bind (run (encodedSigns sides) 10 0x7341713073107082873173a48153805343515031))).map Grid.toRows)
private def box241_gram116_run0 : Option (Grid 12) := box241_gram116_run0Rows.map Grid.ofRows
private theorem box241_gram116_run0_eq : (box241_gram114_right.bind (run (encodedSigns sides) 10 0x7341713073107082873173a48153805343515031)) = box241_gram116_run0 := by decide +kernel

private theorem box241_gram116_run : box241_gram114_right.bind (run (encodedSigns sides) 10 0x7341713073107082873173a48153805343515031) = box241_gram116_run0 :=
  box241_gram116_run0_eq

def box241_gram116 : Tree 12 := .close 10 0x7341713073107082873173a48153805343515031
private theorem box241_gram116_checked : box241_gram116.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram114_right = true :=
  Tree.checkToFrom_close_eq box241_gram116_run (by decide +kernel)

def box241_gram114 : Tree 12 := .split 81 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a67154706276316431759075407310715470627631403175907540731043a6715470627631643175907540731073a4706276314031731043a673a47194706276316431a750945043a673a4638164316031403175907394908391538153a053805363814351a731503173106310 3 5 (-87215836218740) box241_gram115 box241_gram116
private theorem box241_gram114_checked : box241_gram114.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram110_right = true :=
  Tree.checkToFrom_split_eq box241_gram114_run box241_gram114_left_eq box241_gram114_right_eq box241_gram115_checked box241_gram116_checked

def box241_gram110 : Tree 12 := .split 3 0x918398538153 1 3 (81828216961994) box241_gram111 box241_gram114
private theorem box241_gram110_checked : box241_gram110.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram109_left = true :=
  Tree.checkToFrom_split_eq box241_gram110_run box241_gram110_left_eq box241_gram110_right_eq box241_gram111_checked box241_gram114_checked

private def box241_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram109_right.bind (run (encodedSigns sides) 21 0x43a673a4643143a66381643143a6819591536381a7316431759073a4a794739491839083985381534351))).map Grid.toRows)
private def box241_gram117_run0 : Option (Grid 12) := box241_gram117_run0Rows.map Grid.ofRows
private theorem box241_gram117_run0_eq : (box241_gram109_right.bind (run (encodedSigns sides) 21 0x43a673a4643143a66381643143a6819591536381a7316431759073a4a794739491839083985381534351)) = box241_gram117_run0 := by decide +kernel

private theorem box241_gram117_run : box241_gram109_right.bind (run (encodedSigns sides) 21 0x43a673a4643143a66381643143a6819591536381a7316431759073a4a794739491839083985381534351) = box241_gram117_run0 :=
  box241_gram117_run0_eq

private def box241_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram117_run0 0 0 1 3 (81828216961994) false).map Grid.toRows)
private def box241_gram117_left : Option (Grid 12) := box241_gram117_leftRows.map Grid.ofRows
private theorem box241_gram117_left_eq : splitChild? (encodedSigns sides) box241_gram117_run0 0 0 1 3 (81828216961994) false = box241_gram117_left := by decide +kernel

private def box241_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram117_run0 0 0 1 3 (81828216961994) true).map Grid.toRows)
private def box241_gram117_right : Option (Grid 12) := box241_gram117_rightRows.map Grid.ofRows
private theorem box241_gram117_right_eq : splitChild? (encodedSigns sides) box241_gram117_run0 0 0 1 3 (81828216961994) true = box241_gram117_right := by decide +kernel

private def box241_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram117_left.bind (run (encodedSigns sides) 32 0x90a7a9b6a7b696839083a95398538053a643a0437082867253415041a731873176316431403143a6819573a463a4739471549153805394514351a7317531643150316310))).map Grid.toRows)
private def box241_gram118_run0 : Option (Grid 12) := box241_gram118_run0Rows.map Grid.ofRows
private theorem box241_gram118_run0_eq : (box241_gram117_left.bind (run (encodedSigns sides) 32 0x90a7a9b6a7b696839083a95398538053a643a0437082867253415041a731873176316431403143a6819573a463a4739471549153805394514351a7317531643150316310)) = box241_gram118_run0 := by decide +kernel

private def box241_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram118_run0.bind (run (encodedSigns sides) 2 0x90a7a9b6))).map Grid.toRows)
private def box241_gram118_run32 : Option (Grid 12) := box241_gram118_run32Rows.map Grid.ofRows
private theorem box241_gram118_run32_eq : (box241_gram118_run0.bind (run (encodedSigns sides) 2 0x90a7a9b6)) = box241_gram118_run32 := by decide +kernel

private theorem box241_gram118_run : box241_gram117_left.bind (run (encodedSigns sides) 34 0x90a7a9b6a7b696839083a95398538053a643a0437082867253415041a731873176316431403143a6819573a463a4739471549153805394514351a7317531643150316310) = box241_gram118_run32 :=
  run_from_eq (encodedSigns sides) 32 2 0x90a7a9b6a7b696839083a95398538053a643a0437082867253415041a731873176316431403143a6819573a463a4739471549153805394514351a7317531643150316310 box241_gram118_run0_eq (box241_gram118_run32_eq)

def box241_gram118 : Tree 12 := .close 34 0x90a7a9b6a7b696839083a95398538053a643a0437082867253415041a731873176316431403143a6819573a463a4739471549153805394514351a7317531643150316310
private theorem box241_gram118_checked : box241_gram118.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram117_left = true :=
  Tree.checkToFrom_close_eq box241_gram118_run (by decide +kernel)

private def box241_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram117_right.bind (run (encodedSigns sides) 26 0x73417130731043a673a471547082873175316431759043a6819573a47154879390839153805363814351a7317531643150316310))).map Grid.toRows)
private def box241_gram119_run0 : Option (Grid 12) := box241_gram119_run0Rows.map Grid.ofRows
private theorem box241_gram119_run0_eq : (box241_gram117_right.bind (run (encodedSigns sides) 26 0x73417130731043a673a471547082873175316431759043a6819573a47154879390839153805363814351a7317531643150316310)) = box241_gram119_run0 := by decide +kernel

private theorem box241_gram119_run : box241_gram117_right.bind (run (encodedSigns sides) 26 0x73417130731043a673a471547082873175316431759043a6819573a47154879390839153805363814351a7317531643150316310) = box241_gram119_run0 :=
  box241_gram119_run0_eq

def box241_gram119 : Tree 12 := .close 26 0x73417130731043a673a471547082873175316431759043a6819573a47154879390839153805363814351a7317531643150316310
private theorem box241_gram119_checked : box241_gram119.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram117_right = true :=
  Tree.checkToFrom_close_eq box241_gram119_run (by decide +kernel)

def box241_gram117 : Tree 12 := .split 21 0x43a673a4643143a66381643143a6819591536381a7316431759073a4a794739491839083985381534351 1 3 (81828216961994) box241_gram118 box241_gram119
private theorem box241_gram117_checked : box241_gram117.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram109_right = true :=
  Tree.checkToFrom_split_eq box241_gram117_run box241_gram117_left_eq box241_gram117_right_eq box241_gram118_checked box241_gram119_checked

def box241_gram109 : Tree 12 := .split 7 0x6310608380538095a98550316310 3 5 (-81975072256618) box241_gram110 box241_gram117
private theorem box241_gram109_checked : box241_gram109.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram108_left = true :=
  Tree.checkToFrom_split_eq box241_gram109_run box241_gram109_left_eq box241_gram109_right_eq box241_gram110_checked box241_gram117_checked

private def box241_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram108_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1868163863163108095a985602121307310))).map Grid.toRows)
private def box241_gram120_run0 : Option (Grid 12) := box241_gram120_run0Rows.map Grid.ofRows
private theorem box241_gram120_run0_eq : (box241_gram108_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1868163863163108095a985602121307310)) = box241_gram120_run0 := by decide +kernel

private theorem box241_gram120_run : box241_gram108_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1868163863163108095a985602121307310) = box241_gram120_run0 :=
  box241_gram120_run0_eq

private def box241_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram120_run0 0 0 3 5 (-81975072256618) false).map Grid.toRows)
private def box241_gram120_left : Option (Grid 12) := box241_gram120_leftRows.map Grid.ofRows
private theorem box241_gram120_left_eq : splitChild? (encodedSigns sides) box241_gram120_run0 0 0 3 5 (-81975072256618) false = box241_gram120_left := by decide +kernel

private def box241_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram120_run0 0 0 3 5 (-81975072256618) true).map Grid.toRows)
private def box241_gram120_right : Option (Grid 12) := box241_gram120_rightRows.map Grid.ofRows
private theorem box241_gram120_right_eq : splitChild? (encodedSigns sides) box241_gram120_run0 0 0 3 5 (-81975072256618) true = box241_gram120_right := by decide +kernel

private def box241_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram120_left.bind (run (encodedSigns sides) 21 0x731071a47590a75075405061a0314031759065a873a4a89390836083a9539853a153a053805343516531))).map Grid.toRows)
private def box241_gram121_run0 : Option (Grid 12) := box241_gram121_run0Rows.map Grid.ofRows
private theorem box241_gram121_run0_eq : (box241_gram120_left.bind (run (encodedSigns sides) 21 0x731071a47590a75075405061a0314031759065a873a4a89390836083a9539853a153a053805343516531)) = box241_gram121_run0 := by decide +kernel

private theorem box241_gram121_run : box241_gram120_left.bind (run (encodedSigns sides) 21 0x731071a47590a75075405061a0314031759065a873a4a89390836083a9539853a153a053805343516531) = box241_gram121_run0 :=
  box241_gram121_run0_eq

private def box241_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram121_run0 0 0 1 3 (102732530692633) false).map Grid.toRows)
private def box241_gram121_left : Option (Grid 12) := box241_gram121_leftRows.map Grid.ofRows
private theorem box241_gram121_left_eq : splitChild? (encodedSigns sides) box241_gram121_run0 0 0 1 3 (102732530692633) false = box241_gram121_left := by decide +kernel

private def box241_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram121_run0 0 0 1 3 (102732530692633) true).map Grid.toRows)
private def box241_gram121_right : Option (Grid 12) := box241_gram121_rightRows.map Grid.ofRows
private theorem box241_gram121_right_eq : splitChild? (encodedSigns sides) box241_gram121_run0 0 0 1 3 (102732530692633) true = box241_gram121_right := by decide +kernel

private def box241_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram121_left.bind (run (encodedSigns sides) 32 0xba9797a3a973a953975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176317590945075407310409773a471546583706276314031759094507540731043a671a470626381506176314031a7507540a18673a4a564658390838163805376437062506164514351863176316531a031603140316310))).map Grid.toRows)
private def box241_gram122_run0 : Option (Grid 12) := box241_gram122_run0Rows.map Grid.ofRows
private theorem box241_gram122_run0_eq : (box241_gram121_left.bind (run (encodedSigns sides) 32 0xba9797a3a973a953975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176317590945075407310409773a471546583706276314031759094507540731043a671a470626381506176314031a7507540a18673a4a564658390838163805376437062506164514351863176316531a031603140316310)) = box241_gram122_run0 := by decide +kernel

private def box241_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram122_run0.bind (run (encodedSigns sides) 32 0xba9797a3a973a953975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176317590945075407310409773a471546583706276314031))).map Grid.toRows)
private def box241_gram122_run32 : Option (Grid 12) := box241_gram122_run32Rows.map Grid.ofRows
private theorem box241_gram122_run32_eq : (box241_gram122_run0.bind (run (encodedSigns sides) 32 0xba9797a3a973a953975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176317590945075407310409773a471546583706276314031)) = box241_gram122_run32 := by decide +kernel

private def box241_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram122_run32.bind (run (encodedSigns sides) 20 0xba9797a3a973a953975075407310409773a5a5747154a793a9537062763175909750945075407310))).map Grid.toRows)
private def box241_gram122_run64 : Option (Grid 12) := box241_gram122_run64Rows.map Grid.ofRows
private theorem box241_gram122_run64_eq : (box241_gram122_run32.bind (run (encodedSigns sides) 20 0xba9797a3a973a953975075407310409773a5a5747154a793a9537062763175909750945075407310)) = box241_gram122_run64 := by decide +kernel

private theorem box241_gram122_run : box241_gram121_left.bind (run (encodedSigns sides) 84 0xba9797a3a973a953975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176317590945075407310409773a471546583706276314031759094507540731043a671a470626381506176314031a7507540a18673a4a564658390838163805376437062506164514351863176316531a031603140316310) = box241_gram122_run64 :=
  run_from_eq (encodedSigns sides) 32 52 0xba9797a3a973a953975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176317590945075407310409773a471546583706276314031759094507540731043a671a470626381506176314031a7507540a18673a4a564658390838163805376437062506164514351863176316531a031603140316310 box241_gram122_run0_eq (run_from_eq (encodedSigns sides) 32 20 0xba9797a3a973a953975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176317590945075407310409773a471546583706276314031 box241_gram122_run32_eq (box241_gram122_run64_eq))

def box241_gram122 : Tree 12 := .close 84 0xba9797a3a973a953975075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176317590945075407310409773a471546583706276314031759094507540731043a671a470626381506176314031a7507540a18673a4a564658390838163805376437062506164514351863176316531a031603140316310
private theorem box241_gram122_checked : box241_gram122.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram121_left = true :=
  Tree.checkToFrom_close_eq box241_gram122_run (by decide +kernel)

private def box241_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram121_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box241_gram123_run0 : Option (Grid 12) := box241_gram123_run0Rows.map Grid.ofRows
private theorem box241_gram123_run0_eq : (box241_gram121_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box241_gram123_run0 := by decide +kernel

private theorem box241_gram123_run : box241_gram121_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box241_gram123_run0 :=
  box241_gram123_run0_eq

def box241_gram123 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box241_gram123_checked : box241_gram123.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram121_right = true :=
  Tree.checkToFrom_close_eq box241_gram123_run (by decide +kernel)

def box241_gram121 : Tree 12 := .split 21 0x731071a47590a75075405061a0314031759065a873a4a89390836083a9539853a153a053805343516531 1 3 (102732530692633) box241_gram122 box241_gram123
private theorem box241_gram121_checked : box241_gram121.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram120_left = true :=
  Tree.checkToFrom_split_eq box241_gram121_run box241_gram121_left_eq box241_gram121_right_eq box241_gram122_checked box241_gram123_checked

private theorem box241_gram124_run : box241_gram120_right.bind (run (encodedSigns sides) 0 0x0) = box241_gram120_right :=
  run_from_zero (encodedSigns sides) 0 box241_gram120_right

private def box241_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram120_right 0 0 1 3 (102732530692633) false).map Grid.toRows)
private def box241_gram124_left : Option (Grid 12) := box241_gram124_leftRows.map Grid.ofRows
private theorem box241_gram124_left_eq : splitChild? (encodedSigns sides) box241_gram120_right 0 0 1 3 (102732530692633) false = box241_gram124_left := by decide +kernel

private def box241_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box241_gram120_right 0 0 1 3 (102732530692633) true).map Grid.toRows)
private def box241_gram124_right : Option (Grid 12) := box241_gram124_rightRows.map Grid.ofRows
private theorem box241_gram124_right_eq : splitChild? (encodedSigns sides) box241_gram120_right 0 0 1 3 (102732530692633) true = box241_gram124_right := by decide +kernel

private def box241_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram124_left.bind (run (encodedSigns sides) 30 0x7341713073a470627631731043a673a471a46431a750754043a6a564a163a143a0437062763164314031759043a673a4645143516531603150316310))).map Grid.toRows)
private def box241_gram125_run0 : Option (Grid 12) := box241_gram125_run0Rows.map Grid.ofRows
private theorem box241_gram125_run0_eq : (box241_gram124_left.bind (run (encodedSigns sides) 30 0x7341713073a470627631731043a673a471a46431a750754043a6a564a163a143a0437062763164314031759043a673a4645143516531603150316310)) = box241_gram125_run0 := by decide +kernel

private theorem box241_gram125_run : box241_gram124_left.bind (run (encodedSigns sides) 30 0x7341713073a470627631731043a673a471a46431a750754043a6a564a163a143a0437062763164314031759043a673a4645143516531603150316310) = box241_gram125_run0 :=
  box241_gram125_run0_eq

def box241_gram125 : Tree 12 := .close 30 0x7341713073a470627631731043a673a471a46431a750754043a6a564a163a143a0437062763164314031759043a673a4645143516531603150316310
private theorem box241_gram125_checked : box241_gram125.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram124_left = true :=
  Tree.checkToFrom_close_eq box241_gram125_run (by decide +kernel)

private def box241_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram124_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box241_gram126_run0 : Option (Grid 12) := box241_gram126_run0Rows.map Grid.ofRows
private theorem box241_gram126_run0_eq : (box241_gram124_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box241_gram126_run0 := by decide +kernel

private theorem box241_gram126_run : box241_gram124_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box241_gram126_run0 :=
  box241_gram126_run0_eq

def box241_gram126 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box241_gram126_checked : box241_gram126.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram124_right = true :=
  Tree.checkToFrom_close_eq box241_gram126_run (by decide +kernel)

def box241_gram124 : Tree 12 := .split 0 0x0 1 3 (102732530692633) box241_gram125 box241_gram126
private theorem box241_gram124_checked : box241_gram124.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram120_right = true :=
  Tree.checkToFrom_split_eq box241_gram124_run box241_gram124_left_eq box241_gram124_right_eq box241_gram125_checked box241_gram126_checked

def box241_gram120 : Tree 12 := .split 12 0x43a66381a731a1868163863163108095a985602121307310 3 5 (-81975072256618) box241_gram121 box241_gram124
private theorem box241_gram120_checked : box241_gram120.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram108_right = true :=
  Tree.checkToFrom_split_eq box241_gram120_run box241_gram120_left_eq box241_gram120_right_eq box241_gram121_checked box241_gram124_checked

def box241_gram108 : Tree 12 := .split 1 0x9853 1 3 (92280373827314) box241_gram109 box241_gram120
theorem box241_gram108_checked : box241_gram108.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram94_right = true :=
  Tree.checkToFrom_split_eq box241_gram108_run box241_gram108_left_eq box241_gram108_right_eq box241_gram109_checked box241_gram120_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
