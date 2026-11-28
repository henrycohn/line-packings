module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box223.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box223.Bounds

/-! # Motion replay on coherence interval 223
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box223_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram72_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box223_gram82_run0 : Option (Grid 12) := box223_gram82_run0Rows.map Grid.ofRows
private theorem box223_gram82_run0_eq : (box223_gram72_right.bind (run (encodedSigns sides) 1 0x9853)) = box223_gram82_run0 := by decide +kernel

private theorem box223_gram82_run : box223_gram72_right.bind (run (encodedSigns sides) 1 0x9853) = box223_gram82_run0 :=
  box223_gram82_run0_eq

private def box223_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram82_run0 0 0 1 3 (91915824836395) false).map Grid.toRows)
private def box223_gram82_left : Option (Grid 12) := box223_gram82_leftRows.map Grid.ofRows
private theorem box223_gram82_left_eq : splitChild? (encodedSigns sides) box223_gram82_run0 0 0 1 3 (91915824836395) false = box223_gram82_left := by decide +kernel

private def box223_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram82_run0 0 0 1 3 (91915824836395) true).map Grid.toRows)
private def box223_gram82_right : Option (Grid 12) := box223_gram82_rightRows.map Grid.ofRows
private theorem box223_gram82_right_eq : splitChild? (encodedSigns sides) box223_gram82_run0 0 0 1 3 (91915824836395) true = box223_gram82_right := by decide +kernel

private def box223_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram82_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box223_gram83_run0 : Option (Grid 12) := box223_gram83_run0Rows.map Grid.ofRows
private theorem box223_gram83_run0_eq : (box223_gram82_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box223_gram83_run0 := by decide +kernel

private theorem box223_gram83_run : box223_gram82_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box223_gram83_run0 :=
  box223_gram83_run0_eq

private def box223_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram83_run0 0 0 3 5 (-81810067690395) false).map Grid.toRows)
private def box223_gram83_left : Option (Grid 12) := box223_gram83_leftRows.map Grid.ofRows
private theorem box223_gram83_left_eq : splitChild? (encodedSigns sides) box223_gram83_run0 0 0 3 5 (-81810067690395) false = box223_gram83_left := by decide +kernel

private def box223_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram83_run0 0 0 3 5 (-81810067690395) true).map Grid.toRows)
private def box223_gram83_right : Option (Grid 12) := box223_gram83_rightRows.map Grid.ofRows
private theorem box223_gram83_right_eq : splitChild? (encodedSigns sides) box223_gram83_run0 0 0 3 5 (-81810067690395) true = box223_gram83_right := by decide +kernel

private def box223_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram83_left.bind (run (encodedSigns sides) 8 0x43a66431a7508195915363817590918398538153a053))).map Grid.toRows)
private def box223_gram84_run0 : Option (Grid 12) := box223_gram84_run0Rows.map Grid.ofRows
private theorem box223_gram84_run0_eq : (box223_gram83_left.bind (run (encodedSigns sides) 8 0x43a66431a7508195915363817590918398538153a053)) = box223_gram84_run0 := by decide +kernel

private def box223_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram84_run0.bind (run (encodedSigns sides) 3 0x43a66431a750))).map Grid.toRows)
private def box223_gram84_run8 : Option (Grid 12) := box223_gram84_run8Rows.map Grid.ofRows
private theorem box223_gram84_run8_eq : (box223_gram84_run0.bind (run (encodedSigns sides) 3 0x43a66431a750)) = box223_gram84_run8 := by decide +kernel

private theorem box223_gram84_run : box223_gram83_left.bind (run (encodedSigns sides) 11 0x43a66431a7508195915363817590918398538153a053) = box223_gram84_run8 :=
  run_from_eq (encodedSigns sides) 8 3 0x43a66431a7508195915363817590918398538153a053 box223_gram84_run0_eq (box223_gram84_run8_eq)

private def box223_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram84_run8 0 0 1 3 (81323364429460) false).map Grid.toRows)
private def box223_gram84_left : Option (Grid 12) := box223_gram84_leftRows.map Grid.ofRows
private theorem box223_gram84_left_eq : splitChild? (encodedSigns sides) box223_gram84_run8 0 0 1 3 (81323364429460) false = box223_gram84_left := by decide +kernel

private def box223_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram84_run8 0 0 1 3 (81323364429460) true).map Grid.toRows)
private def box223_gram84_right : Option (Grid 12) := box223_gram84_rightRows.map Grid.ofRows
private theorem box223_gram84_right_eq : splitChild? (encodedSigns sides) box223_gram84_run8 0 0 1 3 (81323364429460) true = box223_gram84_right := by decide +kernel

private def box223_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram84_left.bind (run (encodedSigns sides) 8 0x7041403143703170713073a47154407370828731753140317540731043a6819573a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310))).map Grid.toRows)
private def box223_gram85_run0 : Option (Grid 12) := box223_gram85_run0Rows.map Grid.ofRows
private theorem box223_gram85_run0_eq : (box223_gram84_left.bind (run (encodedSigns sides) 8 0x7041403143703170713073a47154407370828731753140317540731043a6819573a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310)) = box223_gram85_run0 := by decide +kernel

private def box223_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram85_run0.bind (run (encodedSigns sides) 8 0x7041403143703170713073a47154407370828731753140317540731043a6819573a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a4))).map Grid.toRows)
private def box223_gram85_run8 : Option (Grid 12) := box223_gram85_run8Rows.map Grid.ofRows
private theorem box223_gram85_run8_eq : (box223_gram85_run0.bind (run (encodedSigns sides) 8 0x7041403143703170713073a47154407370828731753140317540731043a6819573a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a4)) = box223_gram85_run8 := by decide +kernel

private def box223_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram85_run8.bind (run (encodedSigns sides) 8 0x7041403143703170713073a47154407370828731753140317540731043a6819573a4715491738053708250418731753164314031731043a673a463a471547082))).map Grid.toRows)
private def box223_gram85_run16 : Option (Grid 12) := box223_gram85_run16Rows.map Grid.ofRows
private theorem box223_gram85_run16_eq : (box223_gram85_run8.bind (run (encodedSigns sides) 8 0x7041403143703170713073a47154407370828731753140317540731043a6819573a4715491738053708250418731753164314031731043a673a463a471547082)) = box223_gram85_run16 := by decide +kernel

private def box223_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram85_run16.bind (run (encodedSigns sides) 8 0x7041403143703170713073a47154407370828731753140317540731043a6819573a47154917380537082504187317531))).map Grid.toRows)
private def box223_gram85_run24 : Option (Grid 12) := box223_gram85_run24Rows.map Grid.ofRows
private theorem box223_gram85_run24_eq : (box223_gram85_run16.bind (run (encodedSigns sides) 8 0x7041403143703170713073a47154407370828731753140317540731043a6819573a47154917380537082504187317531)) = box223_gram85_run24 := by decide +kernel

private def box223_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram85_run24.bind (run (encodedSigns sides) 8 0x7041403143703170713073a47154407370828731753140317540731043a68195))).map Grid.toRows)
private def box223_gram85_run32 : Option (Grid 12) := box223_gram85_run32Rows.map Grid.ofRows
private theorem box223_gram85_run32_eq : (box223_gram85_run24.bind (run (encodedSigns sides) 8 0x7041403143703170713073a47154407370828731753140317540731043a68195)) = box223_gram85_run32 := by decide +kernel

private def box223_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram85_run32.bind (run (encodedSigns sides) 8 0x7041403143703170713073a471544073))).map Grid.toRows)
private def box223_gram85_run40 : Option (Grid 12) := box223_gram85_run40Rows.map Grid.ofRows
private theorem box223_gram85_run40_eq : (box223_gram85_run32.bind (run (encodedSigns sides) 8 0x7041403143703170713073a471544073)) = box223_gram85_run40 := by decide +kernel

private theorem box223_gram85_run : box223_gram84_left.bind (run (encodedSigns sides) 48 0x7041403143703170713073a47154407370828731753140317540731043a6819573a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310) = box223_gram85_run40 :=
  run_from_eq (encodedSigns sides) 8 40 0x7041403143703170713073a47154407370828731753140317540731043a6819573a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310 box223_gram85_run0_eq (run_from_eq (encodedSigns sides) 8 32 0x7041403143703170713073a47154407370828731753140317540731043a6819573a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a4 box223_gram85_run8_eq (run_from_eq (encodedSigns sides) 8 24 0x7041403143703170713073a47154407370828731753140317540731043a6819573a4715491738053708250418731753164314031731043a673a463a471547082 box223_gram85_run16_eq (run_from_eq (encodedSigns sides) 8 16 0x7041403143703170713073a47154407370828731753140317540731043a6819573a47154917380537082504187317531 box223_gram85_run24_eq (run_from_eq (encodedSigns sides) 8 8 0x7041403143703170713073a47154407370828731753140317540731043a68195 box223_gram85_run32_eq (box223_gram85_run40_eq)))))

def box223_gram85 : Tree 12 := .close 48 0x7041403143703170713073a47154407370828731753140317540731043a6819573a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310
private theorem box223_gram85_checked : box223_gram85.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram84_left = true :=
  Tree.checkToFrom_close_eq box223_gram85_run (by decide +kernel)

private def box223_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram84_right.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a47154708287316431603140317590754043a673a4715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310))).map Grid.toRows)
private def box223_gram86_run0 : Option (Grid 12) := box223_gram86_run0Rows.map Grid.ofRows
private theorem box223_gram86_run0_eq : (box223_gram84_right.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a47154708287316431603140317590754043a673a4715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310)) = box223_gram86_run0 := by decide +kernel

private def box223_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram86_run0.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a47154708287316431603140317590754043a673a4715470826381873164314031759043a673a4908381538053))).map Grid.toRows)
private def box223_gram86_run8 : Option (Grid 12) := box223_gram86_run8Rows.map Grid.ofRows
private theorem box223_gram86_run8_eq : (box223_gram86_run0.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a47154708287316431603140317590754043a673a4715470826381873164314031759043a673a4908381538053)) = box223_gram86_run8 := by decide +kernel

private def box223_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram86_run8.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a47154708287316431603140317590754043a673a47154708263818731))).map Grid.toRows)
private def box223_gram86_run16 : Option (Grid 12) := box223_gram86_run16Rows.map Grid.ofRows
private theorem box223_gram86_run16_eq : (box223_gram86_run8.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a47154708287316431603140317590754043a673a47154708263818731)) = box223_gram86_run16 := by decide +kernel

private def box223_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram86_run16.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a4715470828731643160314031))).map Grid.toRows)
private def box223_gram86_run24 : Option (Grid 12) := box223_gram86_run24Rows.map Grid.ofRows
private theorem box223_gram86_run24_eq : (box223_gram86_run16.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a4715470828731643160314031)) = box223_gram86_run24 := by decide +kernel

private def box223_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram86_run24.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a471547082873164314031759075407310))).map Grid.toRows)
private def box223_gram86_run32 : Option (Grid 12) := box223_gram86_run32Rows.map Grid.ofRows
private theorem box223_gram86_run32_eq : (box223_gram86_run24.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a471547082873164314031759075407310)) = box223_gram86_run32 := by decide +kernel

private def box223_gram86_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram86_run32.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a4))).map Grid.toRows)
private def box223_gram86_run40 : Option (Grid 12) := box223_gram86_run40Rows.map Grid.ofRows
private theorem box223_gram86_run40_eq : (box223_gram86_run32.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a4)) = box223_gram86_run40 := by decide +kernel

private def box223_gram86_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram86_run40.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a731))).map Grid.toRows)
private def box223_gram86_run48 : Option (Grid 12) := box223_gram86_run48Rows.map Grid.ofRows
private theorem box223_gram86_run48_eq : (box223_gram86_run40.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a731)) = box223_gram86_run48 := by decide +kernel

private def box223_gram86_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram86_run48.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a953))).map Grid.toRows)
private def box223_gram86_run56 : Option (Grid 12) := box223_gram86_run56Rows.map Grid.ofRows
private theorem box223_gram86_run56_eq : (box223_gram86_run48.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a953)) = box223_gram86_run56 := by decide +kernel

private def box223_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram86_run56.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097))).map Grid.toRows)
private def box223_gram86_run64 : Option (Grid 12) := box223_gram86_run64Rows.map Grid.ofRows
private theorem box223_gram86_run64_eq : (box223_gram86_run56.bind (run (encodedSigns sides) 8 0xa754a793a593a973a95375909750754073104097)) = box223_gram86_run64 := by decide +kernel

private def box223_gram86_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram86_run64.bind (run (encodedSigns sides) 2 0xa754a793))).map Grid.toRows)
private def box223_gram86_run72 : Option (Grid 12) := box223_gram86_run72Rows.map Grid.ofRows
private theorem box223_gram86_run72_eq : (box223_gram86_run64.bind (run (encodedSigns sides) 2 0xa754a793)) = box223_gram86_run72 := by decide +kernel

private theorem box223_gram86_run : box223_gram84_right.bind (run (encodedSigns sides) 74 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a47154708287316431603140317590754043a673a4715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310) = box223_gram86_run72 :=
  run_from_eq (encodedSigns sides) 8 66 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a47154708287316431603140317590754043a673a4715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310 box223_gram86_run0_eq (run_from_eq (encodedSigns sides) 8 58 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a47154708287316431603140317590754043a673a4715470826381873164314031759043a673a4908381538053 box223_gram86_run8_eq (run_from_eq (encodedSigns sides) 8 50 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a47154708287316431603140317590754043a673a47154708263818731 box223_gram86_run16_eq (run_from_eq (encodedSigns sides) 8 42 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a4715470828731643160314031 box223_gram86_run24_eq (run_from_eq (encodedSigns sides) 8 34 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a471547082873164314031759075407310 box223_gram86_run32_eq (run_from_eq (encodedSigns sides) 8 26 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a4 box223_gram86_run40_eq (run_from_eq (encodedSigns sides) 8 18 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a731 box223_gram86_run48_eq (run_from_eq (encodedSigns sides) 8 10 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a953 box223_gram86_run56_eq (run_from_eq (encodedSigns sides) 8 2 0xa754a793a593a973a95375909750754073104097 box223_gram86_run64_eq (box223_gram86_run72_eq)))))))))

def box223_gram86 : Tree 12 := .close 74 0xa754a793a593a973a95375909750754073104097a5747154708275907540a7938793a9537082731073a4a574715487937062a73176314031759094507540731043a673a47154708287316431403175907540731043a673a47154708287316431603140317590754043a673a4715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310
private theorem box223_gram86_checked : box223_gram86.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram84_right = true :=
  Tree.checkToFrom_close_eq box223_gram86_run (by decide +kernel)

def box223_gram84 : Tree 12 := .split 11 0x43a66431a7508195915363817590918398538153a053 1 3 (81323364429460) box223_gram85 box223_gram86
private theorem box223_gram84_checked : box223_gram84.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram83_left = true :=
  Tree.checkToFrom_split_eq box223_gram84_run box223_gram84_left_eq box223_gram84_right_eq box223_gram85_checked box223_gram86_checked

private def box223_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram83_right.bind (run (encodedSigns sides) 8 0x43a6819573a471549173638175316431731043a6819573a471549173708287317531643143a673a4643143a66381a731643143a6819573a49153638164317590a75073949183908398538153a053805343515031))).map Grid.toRows)
private def box223_gram87_run0 : Option (Grid 12) := box223_gram87_run0Rows.map Grid.ofRows
private theorem box223_gram87_run0_eq : (box223_gram83_right.bind (run (encodedSigns sides) 8 0x43a6819573a471549173638175316431731043a6819573a471549173708287317531643143a673a4643143a66381a731643143a6819573a49153638164317590a75073949183908398538153a053805343515031)) = box223_gram87_run0 := by decide +kernel

private def box223_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram87_run0.bind (run (encodedSigns sides) 8 0x43a6819573a471549173638175316431731043a6819573a471549173708287317531643143a673a4643143a66381a731643143a6819573a49153638164317590a7507394))).map Grid.toRows)
private def box223_gram87_run8 : Option (Grid 12) := box223_gram87_run8Rows.map Grid.ofRows
private theorem box223_gram87_run8_eq : (box223_gram87_run0.bind (run (encodedSigns sides) 8 0x43a6819573a471549173638175316431731043a6819573a471549173708287317531643143a673a4643143a66381a731643143a6819573a49153638164317590a7507394)) = box223_gram87_run8 := by decide +kernel

private def box223_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram87_run8.bind (run (encodedSigns sides) 8 0x43a6819573a471549173638175316431731043a6819573a471549173708287317531643143a673a4643143a66381a731643143a6))).map Grid.toRows)
private def box223_gram87_run16 : Option (Grid 12) := box223_gram87_run16Rows.map Grid.ofRows
private theorem box223_gram87_run16_eq : (box223_gram87_run8.bind (run (encodedSigns sides) 8 0x43a6819573a471549173638175316431731043a6819573a471549173708287317531643143a673a4643143a66381a731643143a6)) = box223_gram87_run16 := by decide +kernel

private def box223_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram87_run16.bind (run (encodedSigns sides) 8 0x43a6819573a471549173638175316431731043a6819573a4715491737082873175316431))).map Grid.toRows)
private def box223_gram87_run24 : Option (Grid 12) := box223_gram87_run24Rows.map Grid.ofRows
private theorem box223_gram87_run24_eq : (box223_gram87_run16.bind (run (encodedSigns sides) 8 0x43a6819573a471549173638175316431731043a6819573a4715491737082873175316431)) = box223_gram87_run24 := by decide +kernel

private def box223_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram87_run24.bind (run (encodedSigns sides) 8 0x43a6819573a471549173638175316431731043a6))).map Grid.toRows)
private def box223_gram87_run32 : Option (Grid 12) := box223_gram87_run32Rows.map Grid.ofRows
private theorem box223_gram87_run32_eq : (box223_gram87_run24.bind (run (encodedSigns sides) 8 0x43a6819573a471549173638175316431731043a6)) = box223_gram87_run32 := by decide +kernel

private def box223_gram87_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram87_run32.bind (run (encodedSigns sides) 2 0x43a68195))).map Grid.toRows)
private def box223_gram87_run40 : Option (Grid 12) := box223_gram87_run40Rows.map Grid.ofRows
private theorem box223_gram87_run40_eq : (box223_gram87_run32.bind (run (encodedSigns sides) 2 0x43a68195)) = box223_gram87_run40 := by decide +kernel

private theorem box223_gram87_run : box223_gram83_right.bind (run (encodedSigns sides) 42 0x43a6819573a471549173638175316431731043a6819573a471549173708287317531643143a673a4643143a66381a731643143a6819573a49153638164317590a75073949183908398538153a053805343515031) = box223_gram87_run40 :=
  run_from_eq (encodedSigns sides) 8 34 0x43a6819573a471549173638175316431731043a6819573a471549173708287317531643143a673a4643143a66381a731643143a6819573a49153638164317590a75073949183908398538153a053805343515031 box223_gram87_run0_eq (run_from_eq (encodedSigns sides) 8 26 0x43a6819573a471549173638175316431731043a6819573a471549173708287317531643143a673a4643143a66381a731643143a6819573a49153638164317590a7507394 box223_gram87_run8_eq (run_from_eq (encodedSigns sides) 8 18 0x43a6819573a471549173638175316431731043a6819573a471549173708287317531643143a673a4643143a66381a731643143a6 box223_gram87_run16_eq (run_from_eq (encodedSigns sides) 8 10 0x43a6819573a471549173638175316431731043a6819573a4715491737082873175316431 box223_gram87_run24_eq (run_from_eq (encodedSigns sides) 8 2 0x43a6819573a471549173638175316431731043a6 box223_gram87_run32_eq (box223_gram87_run40_eq)))))

private def box223_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram87_run40 0 0 1 3 (81323364429460) false).map Grid.toRows)
private def box223_gram87_left : Option (Grid 12) := box223_gram87_leftRows.map Grid.ofRows
private theorem box223_gram87_left_eq : splitChild? (encodedSigns sides) box223_gram87_run40 0 0 1 3 (81323364429460) false = box223_gram87_left := by decide +kernel

private def box223_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram87_run40 0 0 1 3 (81323364429460) true).map Grid.toRows)
private def box223_gram87_right : Option (Grid 12) := box223_gram87_rightRows.map Grid.ofRows
private theorem box223_gram87_right_eq : splitChild? (encodedSigns sides) box223_gram87_run40 0 0 1 3 (81323364429460) true = box223_gram87_right := by decide +kernel

private def box223_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram87_left.bind (run (encodedSigns sides) 8 0x10545073407340537543708253415041873140317130731043a6819573a4715491a3a163a95391538053a543a14370824351873175316431803150316310))).map Grid.toRows)
private def box223_gram88_run0 : Option (Grid 12) := box223_gram88_run0Rows.map Grid.ofRows
private theorem box223_gram88_run0_eq : (box223_gram87_left.bind (run (encodedSigns sides) 8 0x10545073407340537543708253415041873140317130731043a6819573a4715491a3a163a95391538053a543a14370824351873175316431803150316310)) = box223_gram88_run0 := by decide +kernel

private def box223_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram88_run0.bind (run (encodedSigns sides) 8 0x10545073407340537543708253415041873140317130731043a6819573a4715491a3a163a95391538053a543a143))).map Grid.toRows)
private def box223_gram88_run8 : Option (Grid 12) := box223_gram88_run8Rows.map Grid.ofRows
private theorem box223_gram88_run8_eq : (box223_gram88_run0.bind (run (encodedSigns sides) 8 0x10545073407340537543708253415041873140317130731043a6819573a4715491a3a163a95391538053a543a143)) = box223_gram88_run8 := by decide +kernel

private def box223_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram88_run8.bind (run (encodedSigns sides) 8 0x10545073407340537543708253415041873140317130731043a6819573a4))).map Grid.toRows)
private def box223_gram88_run16 : Option (Grid 12) := box223_gram88_run16Rows.map Grid.ofRows
private theorem box223_gram88_run16_eq : (box223_gram88_run8.bind (run (encodedSigns sides) 8 0x10545073407340537543708253415041873140317130731043a6819573a4)) = box223_gram88_run16 := by decide +kernel

private def box223_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram88_run16.bind (run (encodedSigns sides) 7 0x1054507340734053754370825341))).map Grid.toRows)
private def box223_gram88_run24 : Option (Grid 12) := box223_gram88_run24Rows.map Grid.ofRows
private theorem box223_gram88_run24_eq : (box223_gram88_run16.bind (run (encodedSigns sides) 7 0x1054507340734053754370825341)) = box223_gram88_run24 := by decide +kernel

private theorem box223_gram88_run : box223_gram87_left.bind (run (encodedSigns sides) 31 0x10545073407340537543708253415041873140317130731043a6819573a4715491a3a163a95391538053a543a14370824351873175316431803150316310) = box223_gram88_run24 :=
  run_from_eq (encodedSigns sides) 8 23 0x10545073407340537543708253415041873140317130731043a6819573a4715491a3a163a95391538053a543a14370824351873175316431803150316310 box223_gram88_run0_eq (run_from_eq (encodedSigns sides) 8 15 0x10545073407340537543708253415041873140317130731043a6819573a4715491a3a163a95391538053a543a143 box223_gram88_run8_eq (run_from_eq (encodedSigns sides) 8 7 0x10545073407340537543708253415041873140317130731043a6819573a4 box223_gram88_run16_eq (box223_gram88_run24_eq)))

def box223_gram88 : Tree 12 := .close 31 0x10545073407340537543708253415041873140317130731043a6819573a4715491a3a163a95391538053a543a14370824351873175316431803150316310
private theorem box223_gram88_checked : box223_gram88.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram87_left = true :=
  Tree.checkToFrom_close_eq box223_gram88_run (by decide +kernel)

private def box223_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram87_right.bind (run (encodedSigns sides) 8 0x70a4a0744073a043708287314031731043a6819573a4917380537082435187316431503173106310))).map Grid.toRows)
private def box223_gram89_run0 : Option (Grid 12) := box223_gram89_run0Rows.map Grid.ofRows
private theorem box223_gram89_run0_eq : (box223_gram87_right.bind (run (encodedSigns sides) 8 0x70a4a0744073a043708287314031731043a6819573a4917380537082435187316431503173106310)) = box223_gram89_run0 := by decide +kernel

private def box223_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram89_run0.bind (run (encodedSigns sides) 8 0x70a4a0744073a043708287314031731043a6819573a49173))).map Grid.toRows)
private def box223_gram89_run8 : Option (Grid 12) := box223_gram89_run8Rows.map Grid.ofRows
private theorem box223_gram89_run8_eq : (box223_gram89_run0.bind (run (encodedSigns sides) 8 0x70a4a0744073a043708287314031731043a6819573a49173)) = box223_gram89_run8 := by decide +kernel

private def box223_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram89_run8.bind (run (encodedSigns sides) 4 0x70a4a0744073a043))).map Grid.toRows)
private def box223_gram89_run16 : Option (Grid 12) := box223_gram89_run16Rows.map Grid.ofRows
private theorem box223_gram89_run16_eq : (box223_gram89_run8.bind (run (encodedSigns sides) 4 0x70a4a0744073a043)) = box223_gram89_run16 := by decide +kernel

private theorem box223_gram89_run : box223_gram87_right.bind (run (encodedSigns sides) 20 0x70a4a0744073a043708287314031731043a6819573a4917380537082435187316431503173106310) = box223_gram89_run16 :=
  run_from_eq (encodedSigns sides) 8 12 0x70a4a0744073a043708287314031731043a6819573a4917380537082435187316431503173106310 box223_gram89_run0_eq (run_from_eq (encodedSigns sides) 8 4 0x70a4a0744073a043708287314031731043a6819573a49173 box223_gram89_run8_eq (box223_gram89_run16_eq))

def box223_gram89 : Tree 12 := .close 20 0x70a4a0744073a043708287314031731043a6819573a4917380537082435187316431503173106310
private theorem box223_gram89_checked : box223_gram89.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram87_right = true :=
  Tree.checkToFrom_close_eq box223_gram89_run (by decide +kernel)

def box223_gram87 : Tree 12 := .split 42 0x43a6819573a471549173638175316431731043a6819573a471549173708287317531643143a673a4643143a66381a731643143a6819573a49153638164317590a75073949183908398538153a053805343515031 1 3 (81323364429460) box223_gram88 box223_gram89
private theorem box223_gram87_checked : box223_gram87.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram83_right = true :=
  Tree.checkToFrom_split_eq box223_gram87_run box223_gram87_left_eq box223_gram87_right_eq box223_gram88_checked box223_gram89_checked

def box223_gram83 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81810067690395) box223_gram84 box223_gram87
private theorem box223_gram83_checked : box223_gram83.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram82_left = true :=
  Tree.checkToFrom_split_eq box223_gram83_run box223_gram83_left_eq box223_gram83_right_eq box223_gram84_checked box223_gram87_checked

private def box223_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram82_right.bind (run (encodedSigns sides) 8 0x6381a985658381636381653160316310809560212130))).map Grid.toRows)
private def box223_gram90_run0 : Option (Grid 12) := box223_gram90_run0Rows.map Grid.ofRows
private theorem box223_gram90_run0_eq : (box223_gram82_right.bind (run (encodedSigns sides) 8 0x6381a985658381636381653160316310809560212130)) = box223_gram90_run0 := by decide +kernel

private def box223_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram90_run0.bind (run (encodedSigns sides) 3 0x6381a9856583))).map Grid.toRows)
private def box223_gram90_run8 : Option (Grid 12) := box223_gram90_run8Rows.map Grid.ofRows
private theorem box223_gram90_run8_eq : (box223_gram90_run0.bind (run (encodedSigns sides) 3 0x6381a9856583)) = box223_gram90_run8 := by decide +kernel

private theorem box223_gram90_run : box223_gram82_right.bind (run (encodedSigns sides) 11 0x6381a985658381636381653160316310809560212130) = box223_gram90_run8 :=
  run_from_eq (encodedSigns sides) 8 3 0x6381a985658381636381653160316310809560212130 box223_gram90_run0_eq (box223_gram90_run8_eq)

private def box223_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram90_run8 0 0 3 5 (-81810067690395) false).map Grid.toRows)
private def box223_gram90_left : Option (Grid 12) := box223_gram90_leftRows.map Grid.ofRows
private theorem box223_gram90_left_eq : splitChild? (encodedSigns sides) box223_gram90_run8 0 0 3 5 (-81810067690395) false = box223_gram90_left := by decide +kernel

private def box223_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram90_run8 0 0 3 5 (-81810067690395) true).map Grid.toRows)
private def box223_gram90_right : Option (Grid 12) := box223_gram90_rightRows.map Grid.ofRows
private theorem box223_gram90_right_eq : splitChild? (encodedSigns sides) box223_gram90_run8 0 0 3 5 (-81810067690395) true = box223_gram90_right := by decide +kernel

private def box223_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram90_left.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531))).map Grid.toRows)
private def box223_gram91_run0 : Option (Grid 12) := box223_gram91_run0Rows.map Grid.ofRows
private theorem box223_gram91_run0_eq : (box223_gram90_left.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531)) = box223_gram91_run0 := by decide +kernel

private def box223_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram91_run0.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a893))).map Grid.toRows)
private def box223_gram91_run8 : Option (Grid 12) := box223_gram91_run8Rows.map Grid.ofRows
private theorem box223_gram91_run8_eq : (box223_gram91_run0.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a893)) = box223_gram91_run8 := by decide +kernel

private def box223_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram91_run8.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a7509450))).map Grid.toRows)
private def box223_gram91_run16 : Option (Grid 12) := box223_gram91_run16Rows.map Grid.ofRows
private theorem box223_gram91_run16_eq : (box223_gram91_run8.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a7509450)) = box223_gram91_run16 := by decide +kernel

private def box223_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram91_run16.bind (run (encodedSigns sides) 1 0x7310))).map Grid.toRows)
private def box223_gram91_run24 : Option (Grid 12) := box223_gram91_run24Rows.map Grid.ofRows
private theorem box223_gram91_run24_eq : (box223_gram91_run16.bind (run (encodedSigns sides) 1 0x7310)) = box223_gram91_run24 := by decide +kernel

private theorem box223_gram91_run : box223_gram90_left.bind (run (encodedSigns sides) 25 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531) = box223_gram91_run24 :=
  run_from_eq (encodedSigns sides) 8 17 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531 box223_gram91_run0_eq (run_from_eq (encodedSigns sides) 8 9 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a893 box223_gram91_run8_eq (run_from_eq (encodedSigns sides) 8 1 0x731071547540409773a440317590a7509450 box223_gram91_run16_eq (box223_gram91_run24_eq)))

private def box223_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram91_run24 0 0 1 3 (102508285243330) false).map Grid.toRows)
private def box223_gram91_left : Option (Grid 12) := box223_gram91_leftRows.map Grid.ofRows
private theorem box223_gram91_left_eq : splitChild? (encodedSigns sides) box223_gram91_run24 0 0 1 3 (102508285243330) false = box223_gram91_left := by decide +kernel

private def box223_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram91_run24 0 0 1 3 (102508285243330) true).map Grid.toRows)
private def box223_gram91_right : Option (Grid 12) := box223_gram91_rightRows.map Grid.ofRows
private theorem box223_gram91_right_eq : splitChild? (encodedSigns sides) box223_gram91_run24 0 0 1 3 (102508285243330) true = box223_gram91_right := by decide +kernel

private def box223_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram91_left.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b1967154915370626381506176314031759094507540a18673a4968365839183816376437062506164514351863176316531603140316310))).map Grid.toRows)
private def box223_gram92_run0 : Option (Grid 12) := box223_gram92_run0Rows.map Grid.ofRows
private theorem box223_gram92_run0_eq : (box223_gram91_left.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b1967154915370626381506176314031759094507540a18673a4968365839183816376437062506164514351863176316531603140316310)) = box223_gram92_run0 := by decide +kernel

private def box223_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram92_run0.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b1967154915370626381506176314031759094507540a18673a49683658391838163764370625061))).map Grid.toRows)
private def box223_gram92_run8 : Option (Grid 12) := box223_gram92_run8Rows.map Grid.ofRows
private theorem box223_gram92_run8_eq : (box223_gram92_run0.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b1967154915370626381506176314031759094507540a18673a49683658391838163764370625061)) = box223_gram92_run8 := by decide +kernel

private def box223_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram92_run8.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b1967154915370626381506176314031759094507540a186))).map Grid.toRows)
private def box223_gram92_run16 : Option (Grid 12) := box223_gram92_run16Rows.map Grid.ofRows
private theorem box223_gram92_run16_eq : (box223_gram92_run8.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b1967154915370626381506176314031759094507540a186)) = box223_gram92_run16 := by decide +kernel

private def box223_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram92_run16.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b196715491537062))).map Grid.toRows)
private def box223_gram92_run24 : Option (Grid 12) := box223_gram92_run24Rows.map Grid.ofRows
private theorem box223_gram92_run24_eq : (box223_gram92_run16.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b196715491537062)) = box223_gram92_run24 := by decide +kernel

private def box223_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram92_run24.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a73176317590))).map Grid.toRows)
private def box223_gram92_run32 : Option (Grid 12) := box223_gram92_run32Rows.map Grid.ofRows
private theorem box223_gram92_run32_eq : (box223_gram92_run24.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a73176317590)) = box223_gram92_run32 := by decide +kernel

private def box223_gram92_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram92_run32.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5))).map Grid.toRows)
private def box223_gram92_run40 : Option (Grid 12) := box223_gram92_run40Rows.map Grid.ofRows
private theorem box223_gram92_run40_eq : (box223_gram92_run32.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5)) = box223_gram92_run40 := by decide +kernel

private def box223_gram92_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram92_run40.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891))).map Grid.toRows)
private def box223_gram92_run48 : Option (Grid 12) := box223_gram92_run48Rows.map Grid.ofRows
private theorem box223_gram92_run48_eq : (box223_gram92_run40.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891)) = box223_gram92_run48 := by decide +kernel

private def box223_gram92_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram92_run48.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097))).map Grid.toRows)
private def box223_gram92_run56 : Option (Grid 12) := box223_gram92_run56Rows.map Grid.ofRows
private theorem box223_gram92_run56_eq : (box223_gram92_run48.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097)) = box223_gram92_run56 := by decide +kernel

private def box223_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram92_run56.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062))).map Grid.toRows)
private def box223_gram92_run64 : Option (Grid 12) := box223_gram92_run64Rows.map Grid.ofRows
private theorem box223_gram92_run64_eq : (box223_gram92_run56.bind (run (encodedSigns sides) 8 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062)) = box223_gram92_run64 := by decide +kernel

private def box223_gram92_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram92_run64.bind (run (encodedSigns sides) 6 0x7041703131707130731073ba))).map Grid.toRows)
private def box223_gram92_run72 : Option (Grid 12) := box223_gram92_run72Rows.map Grid.ofRows
private theorem box223_gram92_run72_eq : (box223_gram92_run64.bind (run (encodedSigns sides) 6 0x7041703131707130731073ba)) = box223_gram92_run72 := by decide +kernel

private theorem box223_gram92_run : box223_gram91_left.bind (run (encodedSigns sides) 78 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b1967154915370626381506176314031759094507540a18673a4968365839183816376437062506164514351863176316531603140316310) = box223_gram92_run72 :=
  run_from_eq (encodedSigns sides) 8 70 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b1967154915370626381506176314031759094507540a18673a4968365839183816376437062506164514351863176316531603140316310 box223_gram92_run0_eq (run_from_eq (encodedSigns sides) 8 62 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b1967154915370626381506176314031759094507540a18673a49683658391838163764370625061 box223_gram92_run8_eq (run_from_eq (encodedSigns sides) 8 54 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b1967154915370626381506176314031759094507540a186 box223_gram92_run16_eq (run_from_eq (encodedSigns sides) 8 46 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b196715491537062 box223_gram92_run24_eq (run_from_eq (encodedSigns sides) 8 38 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a73176317590 box223_gram92_run32_eq (run_from_eq (encodedSigns sides) 8 30 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5 box223_gram92_run40_eq (run_from_eq (encodedSigns sides) 8 22 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891 box223_gram92_run48_eq (run_from_eq (encodedSigns sides) 8 14 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097 box223_gram92_run56_eq (run_from_eq (encodedSigns sides) 8 6 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062 box223_gram92_run64_eq (box223_gram92_run72_eq)))))))))

def box223_gram92 : Tree 12 := .close 78 0x7041703131707130731073bab3a9a9b74097715497a3a793a9537062b3717631759097509450754073104097b18673a5a5747154a793a9537062b891763175909450754073104097b18673a5a57471547062b891b871a731763175909450754073104097b1967154915370626381506176314031759094507540a18673a4968365839183816376437062506164514351863176316531603140316310
private theorem box223_gram92_checked : box223_gram92.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram91_left = true :=
  Tree.checkToFrom_close_eq box223_gram92_run (by decide +kernel)

private def box223_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram91_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box223_gram93_run0 : Option (Grid 12) := box223_gram93_run0Rows.map Grid.ofRows
private theorem box223_gram93_run0_eq : (box223_gram91_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box223_gram93_run0 := by decide +kernel

private theorem box223_gram93_run : box223_gram91_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box223_gram93_run0 :=
  box223_gram93_run0_eq

def box223_gram93 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box223_gram93_checked : box223_gram93.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram91_right = true :=
  Tree.checkToFrom_close_eq box223_gram93_run (by decide +kernel)

def box223_gram91 : Tree 12 := .split 25 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531 1 3 (102508285243330) box223_gram92 box223_gram93
private theorem box223_gram91_checked : box223_gram91.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram90_left = true :=
  Tree.checkToFrom_split_eq box223_gram91_run box223_gram91_left_eq box223_gram91_right_eq box223_gram92_checked box223_gram93_checked

private def box223_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram90_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583))).map Grid.toRows)
private def box223_gram94_run0 : Option (Grid 12) := box223_gram94_run0Rows.map Grid.ofRows
private theorem box223_gram94_run0_eq : (box223_gram90_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583)) = box223_gram94_run0 := by decide +kernel

private theorem box223_gram94_run : box223_gram90_right.bind (run (encodedSigns sides) 7 0xa75043a6a0535061645175906583) = box223_gram94_run0 :=
  box223_gram94_run0_eq

private def box223_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram94_run0 0 0 1 3 (102508285243330) false).map Grid.toRows)
private def box223_gram94_left : Option (Grid 12) := box223_gram94_leftRows.map Grid.ofRows
private theorem box223_gram94_left_eq : splitChild? (encodedSigns sides) box223_gram94_run0 0 0 1 3 (102508285243330) false = box223_gram94_left := by decide +kernel

private def box223_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram94_run0 0 0 1 3 (102508285243330) true).map Grid.toRows)
private def box223_gram94_right : Option (Grid 12) := box223_gram94_rightRows.map Grid.ofRows
private theorem box223_gram94_right_eq : splitChild? (encodedSigns sides) box223_gram94_run0 0 0 1 3 (102508285243330) true = box223_gram94_right := by decide +kernel

private def box223_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram94_left.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143706263813281763164314031a7507350754043a673a4a56465839083a16381538053a043645143516531503140316310))).map Grid.toRows)
private def box223_gram95_run0 : Option (Grid 12) := box223_gram95_run0Rows.map Grid.ofRows
private theorem box223_gram95_run0_eq : (box223_gram94_left.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143706263813281763164314031a7507350754043a673a4a56465839083a16381538053a043645143516531503140316310)) = box223_gram95_run0 := by decide +kernel

private def box223_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram95_run0.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143706263813281763164314031a7507350754043a673a4a56465839083a1638153))).map Grid.toRows)
private def box223_gram95_run8 : Option (Grid 12) := box223_gram95_run8Rows.map Grid.ofRows
private theorem box223_gram95_run8_eq : (box223_gram95_run0.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143706263813281763164314031a7507350754043a673a4a56465839083a1638153)) = box223_gram95_run8 := by decide +kernel

private def box223_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram95_run8.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143706263813281763164314031a7507350))).map Grid.toRows)
private def box223_gram95_run16 : Option (Grid 12) := box223_gram95_run16Rows.map Grid.ofRows
private theorem box223_gram95_run16_eq : (box223_gram95_run8.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143706263813281763164314031a7507350)) = box223_gram95_run16 := by decide +kernel

private def box223_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram95_run16.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143))).map Grid.toRows)
private def box223_gram95_run24 : Option (Grid 12) := box223_gram95_run24Rows.map Grid.ofRows
private theorem box223_gram95_run24_eq : (box223_gram95_run16.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143)) = box223_gram95_run24 := by decide +kernel

private def box223_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram95_run24.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a074715440732163a043706232817631403175907540))).map Grid.toRows)
private def box223_gram95_run32 : Option (Grid 12) := box223_gram95_run32Rows.map Grid.ofRows
private theorem box223_gram95_run32_eq : (box223_gram95_run24.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a074715440732163a043706232817631403175907540)) = box223_gram95_run32 := by decide +kernel

private def box223_gram95_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram95_run32.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a07471544073))).map Grid.toRows)
private def box223_gram95_run40 : Option (Grid 12) := box223_gram95_run40Rows.map Grid.ofRows
private theorem box223_gram95_run40_eq : (box223_gram95_run32.bind (run (encodedSigns sides) 8 0x60212170713073a470a4a07471544073)) = box223_gram95_run40 := by decide +kernel

private theorem box223_gram95_run : box223_gram94_left.bind (run (encodedSigns sides) 48 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143706263813281763164314031a7507350754043a673a4a56465839083a16381538053a043645143516531503140316310) = box223_gram95_run40 :=
  run_from_eq (encodedSigns sides) 8 40 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143706263813281763164314031a7507350754043a673a4a56465839083a16381538053a043645143516531503140316310 box223_gram95_run0_eq (run_from_eq (encodedSigns sides) 8 32 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143706263813281763164314031a7507350754043a673a4a56465839083a1638153 box223_gram95_run8_eq (run_from_eq (encodedSigns sides) 8 24 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143706263813281763164314031a7507350 box223_gram95_run16_eq (run_from_eq (encodedSigns sides) 8 16 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143 box223_gram95_run24_eq (run_from_eq (encodedSigns sides) 8 8 0x60212170713073a470a4a074715440732163a043706232817631403175907540 box223_gram95_run32_eq (box223_gram95_run40_eq)))))

def box223_gram95 : Tree 12 := .close 48 0x60212170713073a470a4a074715440732163a04370623281763140317590754071307310321043a673a471a42163a143706263813281763164314031a7507350754043a673a4a56465839083a16381538053a043645143516531503140316310
private theorem box223_gram95_checked : box223_gram95.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram94_left = true :=
  Tree.checkToFrom_close_eq box223_gram95_run (by decide +kernel)

private def box223_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram94_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box223_gram96_run0 : Option (Grid 12) := box223_gram96_run0Rows.map Grid.ofRows
private theorem box223_gram96_run0_eq : (box223_gram94_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box223_gram96_run0 := by decide +kernel

private theorem box223_gram96_run : box223_gram94_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box223_gram96_run0 :=
  box223_gram96_run0_eq

def box223_gram96 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box223_gram96_checked : box223_gram96.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram94_right = true :=
  Tree.checkToFrom_close_eq box223_gram96_run (by decide +kernel)

def box223_gram94 : Tree 12 := .split 7 0xa75043a6a0535061645175906583 1 3 (102508285243330) box223_gram95 box223_gram96
private theorem box223_gram94_checked : box223_gram94.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram90_right = true :=
  Tree.checkToFrom_split_eq box223_gram94_run box223_gram94_left_eq box223_gram94_right_eq box223_gram95_checked box223_gram96_checked

def box223_gram90 : Tree 12 := .split 11 0x6381a985658381636381653160316310809560212130 3 5 (-81810067690395) box223_gram91 box223_gram94
private theorem box223_gram90_checked : box223_gram90.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram82_right = true :=
  Tree.checkToFrom_split_eq box223_gram90_run box223_gram90_left_eq box223_gram90_right_eq box223_gram91_checked box223_gram94_checked

def box223_gram82 : Tree 12 := .split 1 0x9853 1 3 (91915824836395) box223_gram83 box223_gram90
theorem box223_gram82_checked : box223_gram82.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram72_right = true :=
  Tree.checkToFrom_split_eq box223_gram82_run box223_gram82_left_eq box223_gram82_right_eq box223_gram83_checked box223_gram90_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
