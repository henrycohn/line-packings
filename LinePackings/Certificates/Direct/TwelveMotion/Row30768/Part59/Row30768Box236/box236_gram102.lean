module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box236.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box236.Bounds

/-! # Motion replay on coherence interval 236
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box236_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram88_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box236_gram102_run0 : Option (Grid 12) := box236_gram102_run0Rows.map Grid.ofRows
private theorem box236_gram102_run0_eq : (box236_gram88_right.bind (run (encodedSigns sides) 1 0x9853)) = box236_gram102_run0 := by decide +kernel

private theorem box236_gram102_run : box236_gram88_right.bind (run (encodedSigns sides) 1 0x9853) = box236_gram102_run0 :=
  box236_gram102_run0_eq

private def box236_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram102_run0 0 0 1 3 (92179615159301) false).map Grid.toRows)
private def box236_gram102_left : Option (Grid 12) := box236_gram102_leftRows.map Grid.ofRows
private theorem box236_gram102_left_eq : splitChild? (encodedSigns sides) box236_gram102_run0 0 0 1 3 (92179615159301) false = box236_gram102_left := by decide +kernel

private def box236_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram102_run0 0 0 1 3 (92179615159301) true).map Grid.toRows)
private def box236_gram102_right : Option (Grid 12) := box236_gram102_rightRows.map Grid.ofRows
private theorem box236_gram102_right_eq : splitChild? (encodedSigns sides) box236_gram102_run0 0 0 1 3 (92179615159301) true = box236_gram102_right := by decide +kernel

private def box236_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram102_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031))).map Grid.toRows)
private def box236_gram103_run0 : Option (Grid 12) := box236_gram103_run0Rows.map Grid.ofRows
private theorem box236_gram103_run0_eq : (box236_gram102_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031)) = box236_gram103_run0 := by decide +kernel

private theorem box236_gram103_run : box236_gram102_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031) = box236_gram103_run0 :=
  box236_gram103_run0_eq

private def box236_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram103_run0 0 0 3 5 (-81929676957038) false).map Grid.toRows)
private def box236_gram103_left : Option (Grid 12) := box236_gram103_leftRows.map Grid.ofRows
private theorem box236_gram103_left_eq : splitChild? (encodedSigns sides) box236_gram103_run0 0 0 3 5 (-81929676957038) false = box236_gram103_left := by decide +kernel

private def box236_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram103_run0 0 0 3 5 (-81929676957038) true).map Grid.toRows)
private def box236_gram103_right : Option (Grid 12) := box236_gram103_rightRows.map Grid.ofRows
private theorem box236_gram103_right_eq : splitChild? (encodedSigns sides) box236_gram103_run0 0 0 3 5 (-81929676957038) true = box236_gram103_right := by decide +kernel

private def box236_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram103_left.bind (run (encodedSigns sides) 3 0x918398538153))).map Grid.toRows)
private def box236_gram104_run0 : Option (Grid 12) := box236_gram104_run0Rows.map Grid.ofRows
private theorem box236_gram104_run0_eq : (box236_gram103_left.bind (run (encodedSigns sides) 3 0x918398538153)) = box236_gram104_run0 := by decide +kernel

private theorem box236_gram104_run : box236_gram103_left.bind (run (encodedSigns sides) 3 0x918398538153) = box236_gram104_run0 :=
  box236_gram104_run0_eq

private def box236_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram104_run0 0 0 1 3 (81688361744202) false).map Grid.toRows)
private def box236_gram104_left : Option (Grid 12) := box236_gram104_leftRows.map Grid.ofRows
private theorem box236_gram104_left_eq : splitChild? (encodedSigns sides) box236_gram104_run0 0 0 1 3 (81688361744202) false = box236_gram104_left := by decide +kernel

private def box236_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram104_run0 0 0 1 3 (81688361744202) true).map Grid.toRows)
private def box236_gram104_right : Option (Grid 12) := box236_gram104_rightRows.map Grid.ofRows
private theorem box236_gram104_right_eq : splitChild? (encodedSigns sides) box236_gram104_run0 0 0 1 3 (81688361744202) true = box236_gram104_right := by decide +kernel

private def box236_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram104_left.bind (run (encodedSigns sides) 32 0x43a6819573a4a5747154a7939173708287317531643140317540731043a6819573a463a471549173a95380537082504187317531643140317540731043a6819573a463a4a5747154a7939173a95380537082504187317531643140317540731043a673a463a471548053708250418731753164314031731043a6819573a463a4715475316431731043a673a463a4643143a6a75063816431a0317590915381538053a143435150316310))).map Grid.toRows)
private def box236_gram105_run0 : Option (Grid 12) := box236_gram105_run0Rows.map Grid.ofRows
private theorem box236_gram105_run0_eq : (box236_gram104_left.bind (run (encodedSigns sides) 32 0x43a6819573a4a5747154a7939173708287317531643140317540731043a6819573a463a471549173a95380537082504187317531643140317540731043a6819573a463a4a5747154a7939173a95380537082504187317531643140317540731043a673a463a471548053708250418731753164314031731043a6819573a463a4715475316431731043a673a463a4643143a6a75063816431a0317590915381538053a143435150316310)) = box236_gram105_run0 := by decide +kernel

private def box236_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram105_run0.bind (run (encodedSigns sides) 32 0x43a6819573a4a5747154a7939173708287317531643140317540731043a6819573a463a471549173a95380537082504187317531643140317540731043a6819573a463a4a5747154a7939173a95380537082504187317531643140317540731043a673a463a471548053))).map Grid.toRows)
private def box236_gram105_run32 : Option (Grid 12) := box236_gram105_run32Rows.map Grid.ofRows
private theorem box236_gram105_run32_eq : (box236_gram105_run0.bind (run (encodedSigns sides) 32 0x43a6819573a4a5747154a7939173708287317531643140317540731043a6819573a463a471549173a95380537082504187317531643140317540731043a6819573a463a4a5747154a7939173a95380537082504187317531643140317540731043a673a463a471548053)) = box236_gram105_run32 := by decide +kernel

private def box236_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram105_run32.bind (run (encodedSigns sides) 21 0x43a6819573a4a5747154a7939173708287317531643140317540731043a6819573a463a471549173a953))).map Grid.toRows)
private def box236_gram105_run64 : Option (Grid 12) := box236_gram105_run64Rows.map Grid.ofRows
private theorem box236_gram105_run64_eq : (box236_gram105_run32.bind (run (encodedSigns sides) 21 0x43a6819573a4a5747154a7939173708287317531643140317540731043a6819573a463a471549173a953)) = box236_gram105_run64 := by decide +kernel

private theorem box236_gram105_run : box236_gram104_left.bind (run (encodedSigns sides) 85 0x43a6819573a4a5747154a7939173708287317531643140317540731043a6819573a463a471549173a95380537082504187317531643140317540731043a6819573a463a4a5747154a7939173a95380537082504187317531643140317540731043a673a463a471548053708250418731753164314031731043a6819573a463a4715475316431731043a673a463a4643143a6a75063816431a0317590915381538053a143435150316310) = box236_gram105_run64 :=
  run_from_eq (encodedSigns sides) 32 53 0x43a6819573a4a5747154a7939173708287317531643140317540731043a6819573a463a471549173a95380537082504187317531643140317540731043a6819573a463a4a5747154a7939173a95380537082504187317531643140317540731043a673a463a471548053708250418731753164314031731043a6819573a463a4715475316431731043a673a463a4643143a6a75063816431a0317590915381538053a143435150316310 box236_gram105_run0_eq (run_from_eq (encodedSigns sides) 32 21 0x43a6819573a4a5747154a7939173708287317531643140317540731043a6819573a463a471549173a95380537082504187317531643140317540731043a6819573a463a4a5747154a7939173a95380537082504187317531643140317540731043a673a463a471548053 box236_gram105_run32_eq (box236_gram105_run64_eq))

private def box236_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram105_run64 0 0 3 5 (-87199435185871) false).map Grid.toRows)
private def box236_gram105_left : Option (Grid 12) := box236_gram105_leftRows.map Grid.ofRows
private theorem box236_gram105_left_eq : splitChild? (encodedSigns sides) box236_gram105_run64 0 0 3 5 (-87199435185871) false = box236_gram105_left := by decide +kernel

private def box236_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram105_run64 0 0 3 5 (-87199435185871) true).map Grid.toRows)
private def box236_gram105_right : Option (Grid 12) := box236_gram105_rightRows.map Grid.ofRows
private theorem box236_gram105_right_eq : splitChild? (encodedSigns sides) box236_gram105_run64 0 0 3 5 (-87199435185871) true = box236_gram105_right := by decide +kernel

private def box236_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram105_left.bind (run (encodedSigns sides) 28 0xa073a043708243717341873171307310a074715470827590754097ba819573a4a79387939083a95398539153805370828731503140317310))).map Grid.toRows)
private def box236_gram106_run0 : Option (Grid 12) := box236_gram106_run0Rows.map Grid.ofRows
private theorem box236_gram106_run0_eq : (box236_gram105_left.bind (run (encodedSigns sides) 28 0xa073a043708243717341873171307310a074715470827590754097ba819573a4a79387939083a95398539153805370828731503140317310)) = box236_gram106_run0 := by decide +kernel

private theorem box236_gram106_run : box236_gram105_left.bind (run (encodedSigns sides) 28 0xa073a043708243717341873171307310a074715470827590754097ba819573a4a79387939083a95398539153805370828731503140317310) = box236_gram106_run0 :=
  box236_gram106_run0_eq

def box236_gram106 : Tree 12 := .close 28 0xa073a043708243717341873171307310a074715470827590754097ba819573a4a79387939083a95398539153805370828731503140317310
private theorem box236_gram106_checked : box236_gram106.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram105_left = true :=
  Tree.checkToFrom_close_eq box236_gram106_run (by decide +kernel)

private def box236_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram105_right.bind (run (encodedSigns sides) 20 0x74a3a793a953975343717541734131707130731073a4a5747154a793a95370824351873175317540))).map Grid.toRows)
private def box236_gram107_run0 : Option (Grid 12) := box236_gram107_run0Rows.map Grid.ofRows
private theorem box236_gram107_run0_eq : (box236_gram105_right.bind (run (encodedSigns sides) 20 0x74a3a793a953975343717541734131707130731073a4a5747154a793a95370824351873175317540)) = box236_gram107_run0 := by decide +kernel

private theorem box236_gram107_run : box236_gram105_right.bind (run (encodedSigns sides) 20 0x74a3a793a953975343717541734131707130731073a4a5747154a793a95370824351873175317540) = box236_gram107_run0 :=
  box236_gram107_run0_eq

def box236_gram107 : Tree 12 := .close 20 0x74a3a793a953975343717541734131707130731073a4a5747154a793a95370824351873175317540
private theorem box236_gram107_checked : box236_gram107.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram105_right = true :=
  Tree.checkToFrom_close_eq box236_gram107_run (by decide +kernel)

def box236_gram105 : Tree 12 := .split 85 0x43a6819573a4a5747154a7939173708287317531643140317540731043a6819573a463a471549173a95380537082504187317531643140317540731043a6819573a463a4a5747154a7939173a95380537082504187317531643140317540731043a673a463a471548053708250418731753164314031731043a6819573a463a4715475316431731043a673a463a4643143a6a75063816431a0317590915381538053a143435150316310 3 5 (-87199435185871) box236_gram106 box236_gram107
private theorem box236_gram105_checked : box236_gram105.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram104_left = true :=
  Tree.checkToFrom_split_eq box236_gram105_run box236_gram105_left_eq box236_gram105_right_eq box236_gram106_checked box236_gram107_checked

private def box236_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram104_right.bind (run (encodedSigns sides) 32 0xa5747154a793706276317590754073107154706276317590754073107154a9537062763175907540731073a4715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a6706276316431403143a673a464316031a750731043a6715463816431759090838153a05380536381435150316310))).map Grid.toRows)
private def box236_gram108_run0 : Option (Grid 12) := box236_gram108_run0Rows.map Grid.ofRows
private theorem box236_gram108_run0_eq : (box236_gram104_right.bind (run (encodedSigns sides) 32 0xa5747154a793706276317590754073107154706276317590754073107154a9537062763175907540731073a4715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a6706276316431403143a673a464316031a750731043a6715463816431759090838153a05380536381435150316310)) = box236_gram108_run0 := by decide +kernel

private def box236_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram108_run0.bind (run (encodedSigns sides) 32 0xa5747154a793706276317590754073107154706276317590754073107154a9537062763175907540731073a4715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4))).map Grid.toRows)
private def box236_gram108_run32 : Option (Grid 12) := box236_gram108_run32Rows.map Grid.ofRows
private theorem box236_gram108_run32_eq : (box236_gram108_run0.bind (run (encodedSigns sides) 32 0xa5747154a793706276317590754073107154706276317590754073107154a9537062763175907540731073a4715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4)) = box236_gram108_run32 := by decide +kernel

private def box236_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram108_run32.bind (run (encodedSigns sides) 15 0xa5747154a793706276317590754073107154706276317590754073107154))).map Grid.toRows)
private def box236_gram108_run64 : Option (Grid 12) := box236_gram108_run64Rows.map Grid.ofRows
private theorem box236_gram108_run64_eq : (box236_gram108_run32.bind (run (encodedSigns sides) 15 0xa5747154a793706276317590754073107154706276317590754073107154)) = box236_gram108_run64 := by decide +kernel

private theorem box236_gram108_run : box236_gram104_right.bind (run (encodedSigns sides) 79 0xa5747154a793706276317590754073107154706276317590754073107154a9537062763175907540731073a4715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a6706276316431403143a673a464316031a750731043a6715463816431759090838153a05380536381435150316310) = box236_gram108_run64 :=
  run_from_eq (encodedSigns sides) 32 47 0xa5747154a793706276317590754073107154706276317590754073107154a9537062763175907540731073a4715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a6706276316431403143a673a464316031a750731043a6715463816431759090838153a05380536381435150316310 box236_gram108_run0_eq (run_from_eq (encodedSigns sides) 32 15 0xa5747154a793706276317590754073107154706276317590754073107154a9537062763175907540731073a4715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a4 box236_gram108_run32_eq (box236_gram108_run64_eq))

private def box236_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram108_run64 0 0 3 5 (-87199435185871) false).map Grid.toRows)
private def box236_gram108_left : Option (Grid 12) := box236_gram108_leftRows.map Grid.ofRows
private theorem box236_gram108_left_eq : splitChild? (encodedSigns sides) box236_gram108_run64 0 0 3 5 (-87199435185871) false = box236_gram108_left := by decide +kernel

private def box236_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram108_run64 0 0 3 5 (-87199435185871) true).map Grid.toRows)
private def box236_gram108_right : Option (Grid 12) := box236_gram108_rightRows.map Grid.ofRows
private theorem box236_gram108_right_eq : splitChild? (encodedSigns sides) box236_gram108_run64 0 0 3 5 (-87199435185871) true = box236_gram108_right := by decide +kernel

private def box236_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram108_left.bind (run (encodedSigns sides) 32 0xa754a793a593a973a95375909750754073104097a5747154a793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310))).map Grid.toRows)
private def box236_gram109_run0 : Option (Grid 12) := box236_gram109_run0Rows.map Grid.ofRows
private theorem box236_gram109_run0_eq : (box236_gram108_left.bind (run (encodedSigns sides) 32 0xa754a793a593a973a95375909750754073104097a5747154a793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310)) = box236_gram109_run0 := by decide +kernel

private def box236_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram109_run0.bind (run (encodedSigns sides) 4 0xa754a793a593a973))).map Grid.toRows)
private def box236_gram109_run32 : Option (Grid 12) := box236_gram109_run32Rows.map Grid.ofRows
private theorem box236_gram109_run32_eq : (box236_gram109_run0.bind (run (encodedSigns sides) 4 0xa754a793a593a973)) = box236_gram109_run32 := by decide +kernel

private theorem box236_gram109_run : box236_gram108_left.bind (run (encodedSigns sides) 36 0xa754a793a593a973a95375909750754073104097a5747154a793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310) = box236_gram109_run32 :=
  run_from_eq (encodedSigns sides) 32 4 0xa754a793a593a973a95375909750754073104097a5747154a793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310 box236_gram109_run0_eq (box236_gram109_run32_eq)

def box236_gram109 : Tree 12 := .close 36 0xa754a793a593a973a95375909750754073104097a5747154a793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310
private theorem box236_gram109_checked : box236_gram109.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram108_left = true :=
  Tree.checkToFrom_close_eq box236_gram109_run (by decide +kernel)

private def box236_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram108_right.bind (run (encodedSigns sides) 10 0x7041713040737082873173a48153805343515031))).map Grid.toRows)
private def box236_gram110_run0 : Option (Grid 12) := box236_gram110_run0Rows.map Grid.ofRows
private theorem box236_gram110_run0_eq : (box236_gram108_right.bind (run (encodedSigns sides) 10 0x7041713040737082873173a48153805343515031)) = box236_gram110_run0 := by decide +kernel

private theorem box236_gram110_run : box236_gram108_right.bind (run (encodedSigns sides) 10 0x7041713040737082873173a48153805343515031) = box236_gram110_run0 :=
  box236_gram110_run0_eq

def box236_gram110 : Tree 12 := .close 10 0x7041713040737082873173a48153805343515031
private theorem box236_gram110_checked : box236_gram110.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram108_right = true :=
  Tree.checkToFrom_close_eq box236_gram110_run (by decide +kernel)

def box236_gram108 : Tree 12 := .split 79 0xa5747154a793706276317590754073107154706276317590754073107154a9537062763175907540731073a4715470627631403175907540731043a673a47154706276316431759075407310715470627631403175907540731043a673a47154706276316431403175907540731043a6706276316431403143a673a464316031a750731043a6715463816431759090838153a05380536381435150316310 3 5 (-87199435185871) box236_gram109 box236_gram110
private theorem box236_gram108_checked : box236_gram108.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram104_right = true :=
  Tree.checkToFrom_split_eq box236_gram108_run box236_gram108_left_eq box236_gram108_right_eq box236_gram109_checked box236_gram110_checked

def box236_gram104 : Tree 12 := .split 3 0x918398538153 1 3 (81688361744202) box236_gram105 box236_gram108
private theorem box236_gram104_checked : box236_gram104.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram103_left = true :=
  Tree.checkToFrom_split_eq box236_gram104_run box236_gram104_left_eq box236_gram104_right_eq box236_gram105_checked box236_gram108_checked

private def box236_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram103_right.bind (run (encodedSigns sides) 14 0x43a673a4643143a66381a7316431759073a4a7947394908381534351))).map Grid.toRows)
private def box236_gram111_run0 : Option (Grid 12) := box236_gram111_run0Rows.map Grid.ofRows
private theorem box236_gram111_run0_eq : (box236_gram103_right.bind (run (encodedSigns sides) 14 0x43a673a4643143a66381a7316431759073a4a7947394908381534351)) = box236_gram111_run0 := by decide +kernel

private theorem box236_gram111_run : box236_gram103_right.bind (run (encodedSigns sides) 14 0x43a673a4643143a66381a7316431759073a4a7947394908381534351) = box236_gram111_run0 :=
  box236_gram111_run0_eq

private def box236_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram111_run0 0 0 1 3 (81688361744202) false).map Grid.toRows)
private def box236_gram111_left : Option (Grid 12) := box236_gram111_leftRows.map Grid.ofRows
private theorem box236_gram111_left_eq : splitChild? (encodedSigns sides) box236_gram111_run0 0 0 1 3 (81688361744202) false = box236_gram111_left := by decide +kernel

private def box236_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram111_run0 0 0 1 3 (81688361744202) true).map Grid.toRows)
private def box236_gram111_right : Option (Grid 12) := box236_gram111_rightRows.map Grid.ofRows
private theorem box236_gram111_right_eq : splitChild? (encodedSigns sides) box236_gram111_run0 0 0 1 3 (81688361744202) true = box236_gram111_right := by decide +kernel

private def box236_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram111_left.bind (run (encodedSigns sides) 21 0xa9b69683a9539853a643a5438672534187317631643143a673a463a4739471544351a731753164316310))).map Grid.toRows)
private def box236_gram112_run0 : Option (Grid 12) := box236_gram112_run0Rows.map Grid.ofRows
private theorem box236_gram112_run0_eq : (box236_gram111_left.bind (run (encodedSigns sides) 21 0xa9b69683a9539853a643a5438672534187317631643143a673a463a4739471544351a731753164316310)) = box236_gram112_run0 := by decide +kernel

private theorem box236_gram112_run : box236_gram111_left.bind (run (encodedSigns sides) 21 0xa9b69683a9539853a643a5438672534187317631643143a673a463a4739471544351a731753164316310) = box236_gram112_run0 :=
  box236_gram112_run0_eq

def box236_gram112 : Tree 12 := .close 21 0xa9b69683a9539853a643a5438672534187317631643143a673a463a4739471544351a731753164316310
private theorem box236_gram112_checked : box236_gram112.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram111_left = true :=
  Tree.checkToFrom_close_eq box236_gram112_run (by decide +kernel)

private def box236_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram111_right.bind (run (encodedSigns sides) 26 0x704170314031713043a673a471547082873175316431759043a673a47394715490838153805363814351a7317531643150316310))).map Grid.toRows)
private def box236_gram113_run0 : Option (Grid 12) := box236_gram113_run0Rows.map Grid.ofRows
private theorem box236_gram113_run0_eq : (box236_gram111_right.bind (run (encodedSigns sides) 26 0x704170314031713043a673a471547082873175316431759043a673a47394715490838153805363814351a7317531643150316310)) = box236_gram113_run0 := by decide +kernel

private theorem box236_gram113_run : box236_gram111_right.bind (run (encodedSigns sides) 26 0x704170314031713043a673a471547082873175316431759043a673a47394715490838153805363814351a7317531643150316310) = box236_gram113_run0 :=
  box236_gram113_run0_eq

def box236_gram113 : Tree 12 := .close 26 0x704170314031713043a673a471547082873175316431759043a673a47394715490838153805363814351a7317531643150316310
private theorem box236_gram113_checked : box236_gram113.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram111_right = true :=
  Tree.checkToFrom_close_eq box236_gram113_run (by decide +kernel)

def box236_gram111 : Tree 12 := .split 14 0x43a673a4643143a66381a7316431759073a4a7947394908381534351 1 3 (81688361744202) box236_gram112 box236_gram113
private theorem box236_gram111_checked : box236_gram111.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram103_right = true :=
  Tree.checkToFrom_split_eq box236_gram111_run box236_gram111_left_eq box236_gram111_right_eq box236_gram112_checked box236_gram113_checked

def box236_gram103 : Tree 12 := .split 7 0x6310a98560838053631080955031 3 5 (-81929676957038) box236_gram104 box236_gram111
private theorem box236_gram103_checked : box236_gram103.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram102_left = true :=
  Tree.checkToFrom_split_eq box236_gram103_run box236_gram103_left_eq box236_gram103_right_eq box236_gram104_checked box236_gram111_checked

private def box236_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram102_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1638163653163108095a985602121307310))).map Grid.toRows)
private def box236_gram114_run0 : Option (Grid 12) := box236_gram114_run0Rows.map Grid.ofRows
private theorem box236_gram114_run0_eq : (box236_gram102_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1638163653163108095a985602121307310)) = box236_gram114_run0 := by decide +kernel

private theorem box236_gram114_run : box236_gram102_right.bind (run (encodedSigns sides) 12 0x43a66381a731a1638163653163108095a985602121307310) = box236_gram114_run0 :=
  box236_gram114_run0_eq

private def box236_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram114_run0 0 0 3 5 (-81929676957038) false).map Grid.toRows)
private def box236_gram114_left : Option (Grid 12) := box236_gram114_leftRows.map Grid.ofRows
private theorem box236_gram114_left_eq : splitChild? (encodedSigns sides) box236_gram114_run0 0 0 3 5 (-81929676957038) false = box236_gram114_left := by decide +kernel

private def box236_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram114_run0 0 0 3 5 (-81929676957038) true).map Grid.toRows)
private def box236_gram114_right : Option (Grid 12) := box236_gram114_rightRows.map Grid.ofRows
private theorem box236_gram114_right_eq : splitChild? (encodedSigns sides) box236_gram114_run0 0 0 3 5 (-81929676957038) true = box236_gram114_right := by decide +kernel

private def box236_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram114_left.bind (run (encodedSigns sides) 20 0x73107154759075409083805350614031759065a873a4a8936083a9539853a1538053506143516531))).map Grid.toRows)
private def box236_gram115_run0 : Option (Grid 12) := box236_gram115_run0Rows.map Grid.ofRows
private theorem box236_gram115_run0_eq : (box236_gram114_left.bind (run (encodedSigns sides) 20 0x73107154759075409083805350614031759065a873a4a8936083a9539853a1538053506143516531)) = box236_gram115_run0 := by decide +kernel

private theorem box236_gram115_run : box236_gram114_left.bind (run (encodedSigns sides) 20 0x73107154759075409083805350614031759065a873a4a8936083a9539853a1538053506143516531) = box236_gram115_run0 :=
  box236_gram115_run0_eq

private def box236_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram115_run0 0 0 1 3 (102670868574400) false).map Grid.toRows)
private def box236_gram115_left : Option (Grid 12) := box236_gram115_leftRows.map Grid.ofRows
private theorem box236_gram115_left_eq : splitChild? (encodedSigns sides) box236_gram115_run0 0 0 1 3 (102670868574400) false = box236_gram115_left := by decide +kernel

private def box236_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram115_run0 0 0 1 3 (102670868574400) true).map Grid.toRows)
private def box236_gram115_right : Option (Grid 12) := box236_gram115_rightRows.map Grid.ofRows
private theorem box236_gram115_right_eq : splitChild? (encodedSigns sides) box236_gram115_run0 0 0 1 3 (102670868574400) true = box236_gram115_right := by decide +kernel

private def box236_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram115_left.bind (run (encodedSigns sides) 32 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a7317631603140317590945075407310409773a47154658370627631759094507540731043a671547062638150617631403175907540a18673a465839083816380537643506164514351a7318631653140316310))).map Grid.toRows)
private def box236_gram116_run0 : Option (Grid 12) := box236_gram116_run0Rows.map Grid.ofRows
private theorem box236_gram116_run0_eq : (box236_gram115_left.bind (run (encodedSigns sides) 32 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a7317631603140317590945075407310409773a47154658370627631759094507540731043a671547062638150617631403175907540a18673a465839083816380537643506164514351a7318631653140316310)) = box236_gram116_run0 := by decide +kernel

private def box236_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram116_run0.bind (run (encodedSigns sides) 32 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a7317631603140317590945075407310409773a4))).map Grid.toRows)
private def box236_gram116_run32 : Option (Grid 12) := box236_gram116_run32Rows.map Grid.ofRows
private theorem box236_gram116_run32_eq : (box236_gram116_run0.bind (run (encodedSigns sides) 32 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a7317631603140317590945075407310409773a4)) = box236_gram116_run32 := by decide +kernel

private def box236_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram116_run32.bind (run (encodedSigns sides) 11 0xa154a593a973a953731073a5a5747154a793a9537062))).map Grid.toRows)
private def box236_gram116_run64 : Option (Grid 12) := box236_gram116_run64Rows.map Grid.ofRows
private theorem box236_gram116_run64_eq : (box236_gram116_run32.bind (run (encodedSigns sides) 11 0xa154a593a973a953731073a5a5747154a793a9537062)) = box236_gram116_run64 := by decide +kernel

private theorem box236_gram116_run : box236_gram115_left.bind (run (encodedSigns sides) 75 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a7317631603140317590945075407310409773a47154658370627631759094507540731043a671547062638150617631403175907540a18673a465839083816380537643506164514351a7318631653140316310) = box236_gram116_run64 :=
  run_from_eq (encodedSigns sides) 32 43 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a7317631603140317590945075407310409773a47154658370627631759094507540731043a671547062638150617631403175907540a18673a465839083816380537643506164514351a7318631653140316310 box236_gram116_run0_eq (run_from_eq (encodedSigns sides) 32 11 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a7317631603140317590945075407310409773a4 box236_gram116_run32_eq (box236_gram116_run64_eq))

def box236_gram116 : Tree 12 := .close 75 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793a95370627631759075407310409773a5a574715470625061a7317631603140317590945075407310409773a47154658370627631759094507540731043a671547062638150617631403175907540a18673a465839083816380537643506164514351a7318631653140316310
private theorem box236_gram116_checked : box236_gram116.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram115_left = true :=
  Tree.checkToFrom_close_eq box236_gram116_run (by decide +kernel)

private def box236_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram115_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box236_gram117_run0 : Option (Grid 12) := box236_gram117_run0Rows.map Grid.ofRows
private theorem box236_gram117_run0_eq : (box236_gram115_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box236_gram117_run0 := by decide +kernel

private theorem box236_gram117_run : box236_gram115_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box236_gram117_run0 :=
  box236_gram117_run0_eq

def box236_gram117 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box236_gram117_checked : box236_gram117.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram115_right = true :=
  Tree.checkToFrom_close_eq box236_gram117_run (by decide +kernel)

def box236_gram115 : Tree 12 := .split 20 0x73107154759075409083805350614031759065a873a4a8936083a9539853a1538053506143516531 1 3 (102670868574400) box236_gram116 box236_gram117
private theorem box236_gram115_checked : box236_gram115.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram114_left = true :=
  Tree.checkToFrom_split_eq box236_gram115_run box236_gram115_left_eq box236_gram115_right_eq box236_gram116_checked box236_gram117_checked

private def box236_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram114_right.bind (run (encodedSigns sides) 5 0x43a6a053645175906583))).map Grid.toRows)
private def box236_gram118_run0 : Option (Grid 12) := box236_gram118_run0Rows.map Grid.ofRows
private theorem box236_gram118_run0_eq : (box236_gram114_right.bind (run (encodedSigns sides) 5 0x43a6a053645175906583)) = box236_gram118_run0 := by decide +kernel

private theorem box236_gram118_run : box236_gram114_right.bind (run (encodedSigns sides) 5 0x43a6a053645175906583) = box236_gram118_run0 :=
  box236_gram118_run0_eq

private def box236_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram118_run0 0 0 1 3 (102670868574400) false).map Grid.toRows)
private def box236_gram118_left : Option (Grid 12) := box236_gram118_leftRows.map Grid.ofRows
private theorem box236_gram118_left_eq : splitChild? (encodedSigns sides) box236_gram118_run0 0 0 1 3 (102670868574400) false = box236_gram118_left := by decide +kernel

private def box236_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram118_run0 0 0 1 3 (102670868574400) true).map Grid.toRows)
private def box236_gram118_right : Option (Grid 12) := box236_gram118_rightRows.map Grid.ofRows
private theorem box236_gram118_right_eq : splitChild? (encodedSigns sides) box236_gram118_run0 0 0 1 3 (102670868574400) true = box236_gram118_right := by decide +kernel

private def box236_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram118_left.bind (run (encodedSigns sides) 32 0x10a3a173a073a743a14370627341763171307620731043a673a470a4a07471547643a04370627631643140317350754043a673a471a4706263817631643140317590a750754043a673a4a56465839083a16381638053a0436451435165316031503140316310))).map Grid.toRows)
private def box236_gram119_run0 : Option (Grid 12) := box236_gram119_run0Rows.map Grid.ofRows
private theorem box236_gram119_run0_eq : (box236_gram118_left.bind (run (encodedSigns sides) 32 0x10a3a173a073a743a14370627341763171307620731043a673a470a4a07471547643a04370627631643140317350754043a673a471a4706263817631643140317590a750754043a673a4a56465839083a16381638053a0436451435165316031503140316310)) = box236_gram119_run0 := by decide +kernel

private def box236_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram119_run0.bind (run (encodedSigns sides) 19 0x10a3a173a073a743a14370627341763171307620731043a673a470a4a07471547643a0437062))).map Grid.toRows)
private def box236_gram119_run32 : Option (Grid 12) := box236_gram119_run32Rows.map Grid.ofRows
private theorem box236_gram119_run32_eq : (box236_gram119_run0.bind (run (encodedSigns sides) 19 0x10a3a173a073a743a14370627341763171307620731043a673a470a4a07471547643a0437062)) = box236_gram119_run32 := by decide +kernel

private theorem box236_gram119_run : box236_gram118_left.bind (run (encodedSigns sides) 51 0x10a3a173a073a743a14370627341763171307620731043a673a470a4a07471547643a04370627631643140317350754043a673a471a4706263817631643140317590a750754043a673a4a56465839083a16381638053a0436451435165316031503140316310) = box236_gram119_run32 :=
  run_from_eq (encodedSigns sides) 32 19 0x10a3a173a073a743a14370627341763171307620731043a673a470a4a07471547643a04370627631643140317350754043a673a471a4706263817631643140317590a750754043a673a4a56465839083a16381638053a0436451435165316031503140316310 box236_gram119_run0_eq (box236_gram119_run32_eq)

def box236_gram119 : Tree 12 := .close 51 0x10a3a173a073a743a14370627341763171307620731043a673a470a4a07471547643a04370627631643140317350754043a673a471a4706263817631643140317590a750754043a673a4a56465839083a16381638053a0436451435165316031503140316310
private theorem box236_gram119_checked : box236_gram119.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram118_left = true :=
  Tree.checkToFrom_close_eq box236_gram119_run (by decide +kernel)

private def box236_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram118_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box236_gram120_run0 : Option (Grid 12) := box236_gram120_run0Rows.map Grid.ofRows
private theorem box236_gram120_run0_eq : (box236_gram118_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box236_gram120_run0 := by decide +kernel

private theorem box236_gram120_run : box236_gram118_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box236_gram120_run0 :=
  box236_gram120_run0_eq

def box236_gram120 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box236_gram120_checked : box236_gram120.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram118_right = true :=
  Tree.checkToFrom_close_eq box236_gram120_run (by decide +kernel)

def box236_gram118 : Tree 12 := .split 5 0x43a6a053645175906583 1 3 (102670868574400) box236_gram119 box236_gram120
private theorem box236_gram118_checked : box236_gram118.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram114_right = true :=
  Tree.checkToFrom_split_eq box236_gram118_run box236_gram118_left_eq box236_gram118_right_eq box236_gram119_checked box236_gram120_checked

def box236_gram114 : Tree 12 := .split 12 0x43a66381a731a1638163653163108095a985602121307310 3 5 (-81929676957038) box236_gram115 box236_gram118
private theorem box236_gram114_checked : box236_gram114.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram102_right = true :=
  Tree.checkToFrom_split_eq box236_gram114_run box236_gram114_left_eq box236_gram114_right_eq box236_gram115_checked box236_gram118_checked

def box236_gram102 : Tree 12 := .split 1 0x9853 1 3 (92179615159301) box236_gram103 box236_gram114
theorem box236_gram102_checked : box236_gram102.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram88_right = true :=
  Tree.checkToFrom_split_eq box236_gram102_run box236_gram102_left_eq box236_gram102_right_eq box236_gram103_checked box236_gram114_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
