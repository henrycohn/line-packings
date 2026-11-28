module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.Bounds

/-! # Motion replay on coherence interval 207
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box207_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram60_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box207_gram68_run0 : Option (Grid 12) := box207_gram68_run0Rows.map Grid.ofRows
private theorem box207_gram68_run0_eq : (box207_gram60_right.bind (run (encodedSigns sides) 1 0x9853)) = box207_gram68_run0 := by decide +kernel

private theorem box207_gram68_run : box207_gram60_right.bind (run (encodedSigns sides) 1 0x9853) = box207_gram68_run0 :=
  box207_gram68_run0_eq

private def box207_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram68_run0 0 0 1 3 (91587628330663) false).map Grid.toRows)
private def box207_gram68_left : Option (Grid 12) := box207_gram68_leftRows.map Grid.ofRows
private theorem box207_gram68_left_eq : splitChild? (encodedSigns sides) box207_gram68_run0 0 0 1 3 (91587628330663) false = box207_gram68_left := by decide +kernel

private def box207_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram68_run0 0 0 1 3 (91587628330663) true).map Grid.toRows)
private def box207_gram68_right : Option (Grid 12) := box207_gram68_rightRows.map Grid.ofRows
private theorem box207_gram68_right_eq : splitChild? (encodedSigns sides) box207_gram68_run0 0 0 1 3 (91587628330663) true = box207_gram68_right := by decide +kernel

private def box207_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram68_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a664316310a985608380536310809543515031))).map Grid.toRows)
private def box207_gram69_run0 : Option (Grid 12) := box207_gram69_run0Rows.map Grid.ofRows
private theorem box207_gram69_run0_eq : (box207_gram68_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a664316310a985608380536310809543515031)) = box207_gram69_run0 := by decide +kernel

private def box207_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram69_run0.bind (run (encodedSigns sides) 6 0x43a6643143a6643143a66431))).map Grid.toRows)
private def box207_gram69_run8 : Option (Grid 12) := box207_gram69_run8Rows.map Grid.ofRows
private theorem box207_gram69_run8_eq : (box207_gram69_run0.bind (run (encodedSigns sides) 6 0x43a6643143a6643143a66431)) = box207_gram69_run8 := by decide +kernel

private theorem box207_gram69_run : box207_gram68_left.bind (run (encodedSigns sides) 14 0x43a6643143a6643143a664316310a985608380536310809543515031) = box207_gram69_run8 :=
  run_from_eq (encodedSigns sides) 8 6 0x43a6643143a6643143a664316310a985608380536310809543515031 box207_gram69_run0_eq (box207_gram69_run8_eq)

private def box207_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram69_run8 0 0 3 5 (-81659749351555) false).map Grid.toRows)
private def box207_gram69_left : Option (Grid 12) := box207_gram69_leftRows.map Grid.ofRows
private theorem box207_gram69_left_eq : splitChild? (encodedSigns sides) box207_gram69_run8 0 0 3 5 (-81659749351555) false = box207_gram69_left := by decide +kernel

private def box207_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram69_run8 0 0 3 5 (-81659749351555) true).map Grid.toRows)
private def box207_gram69_right : Option (Grid 12) := box207_gram69_rightRows.map Grid.ofRows
private theorem box207_gram69_right_eq : splitChild? (encodedSigns sides) box207_gram69_run8 0 0 3 5 (-81659749351555) true = box207_gram69_right := by decide +kernel

private def box207_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram69_left.bind (run (encodedSigns sides) 6 0xa750918398538153a0535031))).map Grid.toRows)
private def box207_gram70_run0 : Option (Grid 12) := box207_gram70_run0Rows.map Grid.ofRows
private theorem box207_gram70_run0_eq : (box207_gram69_left.bind (run (encodedSigns sides) 6 0xa750918398538153a0535031)) = box207_gram70_run0 := by decide +kernel

private theorem box207_gram70_run : box207_gram69_left.bind (run (encodedSigns sides) 6 0xa750918398538153a0535031) = box207_gram70_run0 :=
  box207_gram70_run0_eq

private def box207_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram70_run0 0 0 1 3 (80871473789372) false).map Grid.toRows)
private def box207_gram70_left : Option (Grid 12) := box207_gram70_leftRows.map Grid.ofRows
private theorem box207_gram70_left_eq : splitChild? (encodedSigns sides) box207_gram70_run0 0 0 1 3 (80871473789372) false = box207_gram70_left := by decide +kernel

private def box207_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram70_run0 0 0 1 3 (80871473789372) true).map Grid.toRows)
private def box207_gram70_right : Option (Grid 12) := box207_gram70_rightRows.map Grid.ofRows
private theorem box207_gram70_right_eq : splitChild? (encodedSigns sides) box207_gram70_run0 0 0 1 3 (80871473789372) true = box207_gram70_right := by decide +kernel

private def box207_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram70_left.bind (run (encodedSigns sides) 8 0x54314370317073a47154a79370828731753140317540731043a673a4715470828731753164314031759043a6819573a463a473949083915380534351643150316310))).map Grid.toRows)
private def box207_gram71_run0 : Option (Grid 12) := box207_gram71_run0Rows.map Grid.ofRows
private theorem box207_gram71_run0_eq : (box207_gram70_left.bind (run (encodedSigns sides) 8 0x54314370317073a47154a79370828731753140317540731043a673a4715470828731753164314031759043a6819573a463a473949083915380534351643150316310)) = box207_gram71_run0 := by decide +kernel

private def box207_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram71_run0.bind (run (encodedSigns sides) 8 0x54314370317073a47154a79370828731753140317540731043a673a4715470828731753164314031759043a6819573a463a4))).map Grid.toRows)
private def box207_gram71_run8 : Option (Grid 12) := box207_gram71_run8Rows.map Grid.ofRows
private theorem box207_gram71_run8_eq : (box207_gram71_run0.bind (run (encodedSigns sides) 8 0x54314370317073a47154a79370828731753140317540731043a673a4715470828731753164314031759043a6819573a463a4)) = box207_gram71_run8 := by decide +kernel

private def box207_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram71_run8.bind (run (encodedSigns sides) 8 0x54314370317073a47154a79370828731753140317540731043a673a4715470828731))).map Grid.toRows)
private def box207_gram71_run16 : Option (Grid 12) := box207_gram71_run16Rows.map Grid.ofRows
private theorem box207_gram71_run16_eq : (box207_gram71_run8.bind (run (encodedSigns sides) 8 0x54314370317073a47154a79370828731753140317540731043a673a4715470828731)) = box207_gram71_run16 := by decide +kernel

private def box207_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram71_run16.bind (run (encodedSigns sides) 8 0x54314370317073a47154a793708287317531))).map Grid.toRows)
private def box207_gram71_run24 : Option (Grid 12) := box207_gram71_run24Rows.map Grid.ofRows
private theorem box207_gram71_run24_eq : (box207_gram71_run16.bind (run (encodedSigns sides) 8 0x54314370317073a47154a793708287317531)) = box207_gram71_run24 := by decide +kernel

private def box207_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram71_run24.bind (run (encodedSigns sides) 1 0x5431))).map Grid.toRows)
private def box207_gram71_run32 : Option (Grid 12) := box207_gram71_run32Rows.map Grid.ofRows
private theorem box207_gram71_run32_eq : (box207_gram71_run24.bind (run (encodedSigns sides) 1 0x5431)) = box207_gram71_run32 := by decide +kernel

private theorem box207_gram71_run : box207_gram70_left.bind (run (encodedSigns sides) 33 0x54314370317073a47154a79370828731753140317540731043a673a4715470828731753164314031759043a6819573a463a473949083915380534351643150316310) = box207_gram71_run32 :=
  run_from_eq (encodedSigns sides) 8 25 0x54314370317073a47154a79370828731753140317540731043a673a4715470828731753164314031759043a6819573a463a473949083915380534351643150316310 box207_gram71_run0_eq (run_from_eq (encodedSigns sides) 8 17 0x54314370317073a47154a79370828731753140317540731043a673a4715470828731753164314031759043a6819573a463a4 box207_gram71_run8_eq (run_from_eq (encodedSigns sides) 8 9 0x54314370317073a47154a79370828731753140317540731043a673a4715470828731 box207_gram71_run16_eq (run_from_eq (encodedSigns sides) 8 1 0x54314370317073a47154a793708287317531 box207_gram71_run24_eq (box207_gram71_run32_eq))))

def box207_gram71 : Tree 12 := .close 33 0x54314370317073a47154a79370828731753140317540731043a673a4715470828731753164314031759043a6819573a463a473949083915380534351643150316310
private theorem box207_gram71_checked : box207_gram71.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram70_left = true :=
  Tree.checkToFrom_close_eq box207_gram71_run (by decide +kernel)

private def box207_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram70_right.bind (run (encodedSigns sides) 8 0x75417590713073a471547082873175907540731043a673a47154708287316431403175907540731043a673a4715470826381a731873164314031759043a673a4908381538053638143516431503173106310))).map Grid.toRows)
private def box207_gram72_run0 : Option (Grid 12) := box207_gram72_run0Rows.map Grid.ofRows
private theorem box207_gram72_run0_eq : (box207_gram70_right.bind (run (encodedSigns sides) 8 0x75417590713073a471547082873175907540731043a673a47154708287316431403175907540731043a673a4715470826381a731873164314031759043a673a4908381538053638143516431503173106310)) = box207_gram72_run0 := by decide +kernel

private def box207_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram72_run0.bind (run (encodedSigns sides) 8 0x75417590713073a471547082873175907540731043a673a47154708287316431403175907540731043a673a4715470826381a731873164314031759043a673a49083))).map Grid.toRows)
private def box207_gram72_run8 : Option (Grid 12) := box207_gram72_run8Rows.map Grid.ofRows
private theorem box207_gram72_run8_eq : (box207_gram72_run0.bind (run (encodedSigns sides) 8 0x75417590713073a471547082873175907540731043a673a47154708287316431403175907540731043a673a4715470826381a731873164314031759043a673a49083)) = box207_gram72_run8 := by decide +kernel

private def box207_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram72_run8.bind (run (encodedSigns sides) 8 0x75417590713073a471547082873175907540731043a673a47154708287316431403175907540731043a673a4715470826381))).map Grid.toRows)
private def box207_gram72_run16 : Option (Grid 12) := box207_gram72_run16Rows.map Grid.ofRows
private theorem box207_gram72_run16_eq : (box207_gram72_run8.bind (run (encodedSigns sides) 8 0x75417590713073a471547082873175907540731043a673a47154708287316431403175907540731043a673a4715470826381)) = box207_gram72_run16 := by decide +kernel

private def box207_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram72_run16.bind (run (encodedSigns sides) 8 0x75417590713073a471547082873175907540731043a673a471547082873164314031))).map Grid.toRows)
private def box207_gram72_run24 : Option (Grid 12) := box207_gram72_run24Rows.map Grid.ofRows
private theorem box207_gram72_run24_eq : (box207_gram72_run16.bind (run (encodedSigns sides) 8 0x75417590713073a471547082873175907540731043a673a471547082873164314031)) = box207_gram72_run24 := by decide +kernel

private def box207_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram72_run24.bind (run (encodedSigns sides) 8 0x75417590713073a471547082873175907540))).map Grid.toRows)
private def box207_gram72_run32 : Option (Grid 12) := box207_gram72_run32Rows.map Grid.ofRows
private theorem box207_gram72_run32_eq : (box207_gram72_run24.bind (run (encodedSigns sides) 8 0x75417590713073a471547082873175907540)) = box207_gram72_run32 := by decide +kernel

private def box207_gram72_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram72_run32.bind (run (encodedSigns sides) 1 0x7541))).map Grid.toRows)
private def box207_gram72_run40 : Option (Grid 12) := box207_gram72_run40Rows.map Grid.ofRows
private theorem box207_gram72_run40_eq : (box207_gram72_run32.bind (run (encodedSigns sides) 1 0x7541)) = box207_gram72_run40 := by decide +kernel

private theorem box207_gram72_run : box207_gram70_right.bind (run (encodedSigns sides) 41 0x75417590713073a471547082873175907540731043a673a47154708287316431403175907540731043a673a4715470826381a731873164314031759043a673a4908381538053638143516431503173106310) = box207_gram72_run40 :=
  run_from_eq (encodedSigns sides) 8 33 0x75417590713073a471547082873175907540731043a673a47154708287316431403175907540731043a673a4715470826381a731873164314031759043a673a4908381538053638143516431503173106310 box207_gram72_run0_eq (run_from_eq (encodedSigns sides) 8 25 0x75417590713073a471547082873175907540731043a673a47154708287316431403175907540731043a673a4715470826381a731873164314031759043a673a49083 box207_gram72_run8_eq (run_from_eq (encodedSigns sides) 8 17 0x75417590713073a471547082873175907540731043a673a47154708287316431403175907540731043a673a4715470826381 box207_gram72_run16_eq (run_from_eq (encodedSigns sides) 8 9 0x75417590713073a471547082873175907540731043a673a471547082873164314031 box207_gram72_run24_eq (run_from_eq (encodedSigns sides) 8 1 0x75417590713073a471547082873175907540 box207_gram72_run32_eq (box207_gram72_run40_eq)))))

def box207_gram72 : Tree 12 := .close 41 0x75417590713073a471547082873175907540731043a673a47154708287316431403175907540731043a673a4715470826381a731873164314031759043a673a4908381538053638143516431503173106310
private theorem box207_gram72_checked : box207_gram72.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram70_right = true :=
  Tree.checkToFrom_close_eq box207_gram72_run (by decide +kernel)

def box207_gram70 : Tree 12 := .split 6 0xa750918398538153a0535031 1 3 (80871473789372) box207_gram71 box207_gram72
private theorem box207_gram70_checked : box207_gram70.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram69_left = true :=
  Tree.checkToFrom_split_eq box207_gram70_run box207_gram70_left_eq box207_gram70_right_eq box207_gram71_checked box207_gram72_checked

private def box207_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram69_right.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153753164317590a75073a463a4a794739491839083a9539853a053805343515031))).map Grid.toRows)
private def box207_gram73_run0 : Option (Grid 12) := box207_gram73_run0Rows.map Grid.ofRows
private theorem box207_gram73_run0_eq : (box207_gram69_right.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153753164317590a75073a463a4a794739491839083a9539853a053805343515031)) = box207_gram73_run0 := by decide +kernel

private def box207_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram73_run0.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153753164317590a75073a463a4a7947394))).map Grid.toRows)
private def box207_gram73_run8 : Option (Grid 12) := box207_gram73_run8Rows.map Grid.ofRows
private theorem box207_gram73_run8_eq : (box207_gram73_run0.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153753164317590a75073a463a4a7947394)) = box207_gram73_run8 := by decide +kernel

private def box207_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram73_run8.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153))).map Grid.toRows)
private def box207_gram73_run16 : Option (Grid 12) := box207_gram73_run16Rows.map Grid.ofRows
private theorem box207_gram73_run16_eq : (box207_gram73_run8.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153)) = box207_gram73_run16 := by decide +kernel

private def box207_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram73_run16.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431))).map Grid.toRows)
private def box207_gram73_run24 : Option (Grid 12) := box207_gram73_run24Rows.map Grid.ofRows
private theorem box207_gram73_run24_eq : (box207_gram73_run16.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431)) = box207_gram73_run24 := by decide +kernel

private def box207_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram73_run24.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4))).map Grid.toRows)
private def box207_gram73_run32 : Option (Grid 12) := box207_gram73_run32Rows.map Grid.ofRows
private theorem box207_gram73_run32_eq : (box207_gram73_run24.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4)) = box207_gram73_run32 := by decide +kernel

private def box207_gram73_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram73_run32.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731))).map Grid.toRows)
private def box207_gram73_run40 : Option (Grid 12) := box207_gram73_run40Rows.map Grid.ofRows
private theorem box207_gram73_run40_eq : (box207_gram73_run32.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731)) = box207_gram73_run40 := by decide +kernel

private def box207_gram73_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram73_run40.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a4))).map Grid.toRows)
private def box207_gram73_run48 : Option (Grid 12) := box207_gram73_run48Rows.map Grid.ofRows
private theorem box207_gram73_run48_eq : (box207_gram73_run40.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a4)) = box207_gram73_run48 := by decide +kernel

private def box207_gram73_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram73_run48.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731))).map Grid.toRows)
private def box207_gram73_run56 : Option (Grid 12) := box207_gram73_run56Rows.map Grid.ofRows
private theorem box207_gram73_run56_eq : (box207_gram73_run48.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731)) = box207_gram73_run56 := by decide +kernel

private def box207_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram73_run56.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154))).map Grid.toRows)
private def box207_gram73_run64 : Option (Grid 12) := box207_gram73_run64Rows.map Grid.ofRows
private theorem box207_gram73_run64_eq : (box207_gram73_run56.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154)) = box207_gram73_run64 := by decide +kernel

private def box207_gram73_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram73_run64.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a05375437082435150418731753164314031))).map Grid.toRows)
private def box207_gram73_run72 : Option (Grid 12) := box207_gram73_run72Rows.map Grid.ofRows
private theorem box207_gram73_run72_eq : (box207_gram73_run64.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a05375437082435150418731753164314031)) = box207_gram73_run72 := by decide +kernel

private def box207_gram73_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram73_run72.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053))).map Grid.toRows)
private def box207_gram73_run80 : Option (Grid 12) := box207_gram73_run80Rows.map Grid.ofRows
private theorem box207_gram73_run80_eq : (box207_gram73_run72.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053)) = box207_gram73_run80 := by decide +kernel

private theorem box207_gram73_run : box207_gram69_right.bind (run (encodedSigns sides) 88 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153753164317590a75073a463a4a794739491839083a9539853a053805343515031) = box207_gram73_run80 :=
  run_from_eq (encodedSigns sides) 8 80 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153753164317590a75073a463a4a794739491839083a9539853a053805343515031 box207_gram73_run0_eq (run_from_eq (encodedSigns sides) 8 72 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153753164317590a75073a463a4a7947394 box207_gram73_run8_eq (run_from_eq (encodedSigns sides) 8 64 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153 box207_gram73_run16_eq (run_from_eq (encodedSigns sides) 8 56 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431 box207_gram73_run24_eq (run_from_eq (encodedSigns sides) 8 48 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a4 box207_gram73_run32_eq (run_from_eq (encodedSigns sides) 8 40 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731 box207_gram73_run40_eq (run_from_eq (encodedSigns sides) 8 32 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a4 box207_gram73_run48_eq (run_from_eq (encodedSigns sides) 8 24 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731 box207_gram73_run56_eq (run_from_eq (encodedSigns sides) 8 16 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154 box207_gram73_run64_eq (run_from_eq (encodedSigns sides) 8 8 0x5431317043a673a470a471544073a05375437082435150418731753164314031 box207_gram73_run72_eq (box207_gram73_run80_eq))))))))))

def box207_gram73 : Tree 12 := .close 88 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a7939173407380537543708250418731753164314031731043a6819573a463a471549173407380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153753164317590a75073a463a4a794739491839083a9539853a053805343515031
private theorem box207_gram73_checked : box207_gram73.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram69_right = true :=
  Tree.checkToFrom_close_eq box207_gram73_run (by decide +kernel)

def box207_gram69 : Tree 12 := .split 14 0x43a6643143a6643143a664316310a985608380536310809543515031 3 5 (-81659749351555) box207_gram70 box207_gram73
private theorem box207_gram69_checked : box207_gram69.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram68_left = true :=
  Tree.checkToFrom_split_eq box207_gram69_run box207_gram69_left_eq box207_gram69_right_eq box207_gram70_checked box207_gram73_checked

private def box207_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram68_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130))).map Grid.toRows)
private def box207_gram74_run0 : Option (Grid 12) := box207_gram74_run0Rows.map Grid.ofRows
private theorem box207_gram74_run0_eq : (box207_gram68_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130)) = box207_gram74_run0 := by decide +kernel

private def box207_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram74_run0.bind (run (encodedSigns sides) 1 0x6381))).map Grid.toRows)
private def box207_gram74_run8 : Option (Grid 12) := box207_gram74_run8Rows.map Grid.ofRows
private theorem box207_gram74_run8_eq : (box207_gram74_run0.bind (run (encodedSigns sides) 1 0x6381)) = box207_gram74_run8 := by decide +kernel

private theorem box207_gram74_run : box207_gram68_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130) = box207_gram74_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x638181636531603163108095a98560212130 box207_gram74_run0_eq (box207_gram74_run8_eq)

private def box207_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram74_run8 0 0 3 5 (-81659749351555) false).map Grid.toRows)
private def box207_gram74_left : Option (Grid 12) := box207_gram74_leftRows.map Grid.ofRows
private theorem box207_gram74_left_eq : splitChild? (encodedSigns sides) box207_gram74_run8 0 0 3 5 (-81659749351555) false = box207_gram74_left := by decide +kernel

private def box207_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram74_run8 0 0 3 5 (-81659749351555) true).map Grid.toRows)
private def box207_gram74_right : Option (Grid 12) := box207_gram74_rightRows.map Grid.ofRows
private theorem box207_gram74_right_eq : splitChild? (encodedSigns sides) box207_gram74_run8 0 0 3 5 (-81659749351555) true = box207_gram74_right := by decide +kernel

private def box207_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram74_left.bind (run (encodedSigns sides) 8 0x7154a7933281216332819450754073103210409771542163328194507350754032104097216332814031759094503210409743a621633281506164514031321065a843a6a89390832163a953985380533281506164516531))).map Grid.toRows)
private def box207_gram75_run0 : Option (Grid 12) := box207_gram75_run0Rows.map Grid.ofRows
private theorem box207_gram75_run0_eq : (box207_gram74_left.bind (run (encodedSigns sides) 8 0x7154a7933281216332819450754073103210409771542163328194507350754032104097216332814031759094503210409743a621633281506164514031321065a843a6a89390832163a953985380533281506164516531)) = box207_gram75_run0 := by decide +kernel

private def box207_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram75_run0.bind (run (encodedSigns sides) 8 0x7154a7933281216332819450754073103210409771542163328194507350754032104097216332814031759094503210409743a621633281506164514031321065a843a6a8939083))).map Grid.toRows)
private def box207_gram75_run8 : Option (Grid 12) := box207_gram75_run8Rows.map Grid.ofRows
private theorem box207_gram75_run8_eq : (box207_gram75_run0.bind (run (encodedSigns sides) 8 0x7154a7933281216332819450754073103210409771542163328194507350754032104097216332814031759094503210409743a621633281506164514031321065a843a6a8939083)) = box207_gram75_run8 := by decide +kernel

private def box207_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram75_run8.bind (run (encodedSigns sides) 8 0x7154a7933281216332819450754073103210409771542163328194507350754032104097216332814031759094503210409743a621633281))).map Grid.toRows)
private def box207_gram75_run16 : Option (Grid 12) := box207_gram75_run16Rows.map Grid.ofRows
private theorem box207_gram75_run16_eq : (box207_gram75_run8.bind (run (encodedSigns sides) 8 0x7154a7933281216332819450754073103210409771542163328194507350754032104097216332814031759094503210409743a621633281)) = box207_gram75_run16 := by decide +kernel

private def box207_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram75_run16.bind (run (encodedSigns sides) 8 0x7154a793328121633281945075407310321040977154216332819450735075403210409721633281))).map Grid.toRows)
private def box207_gram75_run24 : Option (Grid 12) := box207_gram75_run24Rows.map Grid.ofRows
private theorem box207_gram75_run24_eq : (box207_gram75_run16.bind (run (encodedSigns sides) 8 0x7154a793328121633281945075407310321040977154216332819450735075403210409721633281)) = box207_gram75_run24 := by decide +kernel

private def box207_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram75_run24.bind (run (encodedSigns sides) 8 0x7154a7933281216332819450754073103210409771542163))).map Grid.toRows)
private def box207_gram75_run32 : Option (Grid 12) := box207_gram75_run32Rows.map Grid.ofRows
private theorem box207_gram75_run32_eq : (box207_gram75_run24.bind (run (encodedSigns sides) 8 0x7154a7933281216332819450754073103210409771542163)) = box207_gram75_run32 := by decide +kernel

private def box207_gram75_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram75_run32.bind (run (encodedSigns sides) 4 0x7154a79332812163))).map Grid.toRows)
private def box207_gram75_run40 : Option (Grid 12) := box207_gram75_run40Rows.map Grid.ofRows
private theorem box207_gram75_run40_eq : (box207_gram75_run32.bind (run (encodedSigns sides) 4 0x7154a79332812163)) = box207_gram75_run40 := by decide +kernel

private theorem box207_gram75_run : box207_gram74_left.bind (run (encodedSigns sides) 44 0x7154a7933281216332819450754073103210409771542163328194507350754032104097216332814031759094503210409743a621633281506164514031321065a843a6a89390832163a953985380533281506164516531) = box207_gram75_run40 :=
  run_from_eq (encodedSigns sides) 8 36 0x7154a7933281216332819450754073103210409771542163328194507350754032104097216332814031759094503210409743a621633281506164514031321065a843a6a89390832163a953985380533281506164516531 box207_gram75_run0_eq (run_from_eq (encodedSigns sides) 8 28 0x7154a7933281216332819450754073103210409771542163328194507350754032104097216332814031759094503210409743a621633281506164514031321065a843a6a8939083 box207_gram75_run8_eq (run_from_eq (encodedSigns sides) 8 20 0x7154a7933281216332819450754073103210409771542163328194507350754032104097216332814031759094503210409743a621633281 box207_gram75_run16_eq (run_from_eq (encodedSigns sides) 8 12 0x7154a793328121633281945075407310321040977154216332819450735075403210409721633281 box207_gram75_run24_eq (run_from_eq (encodedSigns sides) 8 4 0x7154a7933281216332819450754073103210409771542163 box207_gram75_run32_eq (box207_gram75_run40_eq)))))

private def box207_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram75_run40 0 0 1 3 (102303782871953) false).map Grid.toRows)
private def box207_gram75_left : Option (Grid 12) := box207_gram75_leftRows.map Grid.ofRows
private theorem box207_gram75_left_eq : splitChild? (encodedSigns sides) box207_gram75_run40 0 0 1 3 (102303782871953) false = box207_gram75_left := by decide +kernel

private def box207_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram75_run40 0 0 1 3 (102303782871953) true).map Grid.toRows)
private def box207_gram75_right : Option (Grid 12) := box207_gram75_rightRows.map Grid.ofRows
private theorem box207_gram75_right_eq : splitChild? (encodedSigns sides) box207_gram75_run40 0 0 1 3 (102303782871953) true = box207_gram75_right := by decide +kernel

private def box207_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram75_left.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a7937062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310))).map Grid.toRows)
private def box207_gram76_run0 : Option (Grid 12) := box207_gram76_run0Rows.map Grid.ofRows
private theorem box207_gram76_run0_eq : (box207_gram75_left.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a7937062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310)) = box207_gram76_run0 := by decide +kernel

private def box207_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram76_run0.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a7937062638150616451763140317590945075407310409743a673a4658381637062))).map Grid.toRows)
private def box207_gram76_run8 : Option (Grid 12) := box207_gram76_run8Rows.map Grid.ofRows
private theorem box207_gram76_run8_eq : (box207_gram76_run0.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a7937062638150616451763140317590945075407310409743a673a4658381637062)) = box207_gram76_run8 := by decide +kernel

private def box207_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram76_run8.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a79370626381506164517631403175909450))).map Grid.toRows)
private def box207_gram76_run16 : Option (Grid 12) := box207_gram76_run16Rows.map Grid.ofRows
private theorem box207_gram76_run16_eq : (box207_gram76_run8.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a79370626381506164517631403175909450)) = box207_gram76_run16 := by decide +kernel

private def box207_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram76_run16.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a793))).map Grid.toRows)
private def box207_gram76_run24 : Option (Grid 12) := box207_gram76_run24Rows.map Grid.ofRows
private theorem box207_gram76_run24_eq : (box207_gram76_run16.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a793)) = box207_gram76_run24 := by decide +kernel

private def box207_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram76_run24.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793a9537062763140317590975094507540))).map Grid.toRows)
private def box207_gram76_run32 : Option (Grid 12) := box207_gram76_run32Rows.map Grid.ofRows
private theorem box207_gram76_run32_eq : (box207_gram76_run24.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793a9537062763140317590975094507540)) = box207_gram76_run32 := by decide +kernel

private def box207_gram76_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram76_run32.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793))).map Grid.toRows)
private def box207_gram76_run40 : Option (Grid 12) := box207_gram76_run40Rows.map Grid.ofRows
private theorem box207_gram76_run40_eq : (box207_gram76_run32.bind (run (encodedSigns sides) 8 0xa793a973975375407310a9b7409773a57094a5747154a793)) = box207_gram76_run40 := by decide +kernel

private def box207_gram76_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram76_run40.bind (run (encodedSigns sides) 4 0xa793a97397537540))).map Grid.toRows)
private def box207_gram76_run48 : Option (Grid 12) := box207_gram76_run48Rows.map Grid.ofRows
private theorem box207_gram76_run48_eq : (box207_gram76_run40.bind (run (encodedSigns sides) 4 0xa793a97397537540)) = box207_gram76_run48 := by decide +kernel

private theorem box207_gram76_run : box207_gram75_left.bind (run (encodedSigns sides) 52 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a7937062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310) = box207_gram76_run48 :=
  run_from_eq (encodedSigns sides) 8 44 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a7937062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310 box207_gram76_run0_eq (run_from_eq (encodedSigns sides) 8 36 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a7937062638150616451763140317590945075407310409743a673a4658381637062 box207_gram76_run8_eq (run_from_eq (encodedSigns sides) 8 28 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a79370626381506164517631403175909450 box207_gram76_run16_eq (run_from_eq (encodedSigns sides) 8 20 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a793 box207_gram76_run24_eq (run_from_eq (encodedSigns sides) 8 12 0xa793a973975375407310a9b7409773a57094a5747154a793a9537062763140317590975094507540 box207_gram76_run32_eq (run_from_eq (encodedSigns sides) 8 4 0xa793a973975375407310a9b7409773a57094a5747154a793 box207_gram76_run40_eq (box207_gram76_run48_eq))))))

def box207_gram76 : Tree 12 := .close 52 0xa793a973975375407310a9b7409773a57094a5747154a793a95370627631403175909750945075407310409743a673a57094a5747154a7937062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310
private theorem box207_gram76_checked : box207_gram76.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram75_left = true :=
  Tree.checkToFrom_close_eq box207_gram76_run (by decide +kernel)

private def box207_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram75_right.bind (run (encodedSigns sides) 8 0x4321213032104297328621869485928384638163638132813261645143518631653121306310))).map Grid.toRows)
private def box207_gram77_run0 : Option (Grid 12) := box207_gram77_run0Rows.map Grid.ofRows
private theorem box207_gram77_run0_eq : (box207_gram75_right.bind (run (encodedSigns sides) 8 0x4321213032104297328621869485928384638163638132813261645143518631653121306310)) = box207_gram77_run0 := by decide +kernel

private def box207_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram77_run0.bind (run (encodedSigns sides) 8 0x43212130321042973286218694859283846381636381))).map Grid.toRows)
private def box207_gram77_run8 : Option (Grid 12) := box207_gram77_run8Rows.map Grid.ofRows
private theorem box207_gram77_run8_eq : (box207_gram77_run0.bind (run (encodedSigns sides) 8 0x43212130321042973286218694859283846381636381)) = box207_gram77_run8 := by decide +kernel

private def box207_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram77_run8.bind (run (encodedSigns sides) 3 0x432121303210))).map Grid.toRows)
private def box207_gram77_run16 : Option (Grid 12) := box207_gram77_run16Rows.map Grid.ofRows
private theorem box207_gram77_run16_eq : (box207_gram77_run8.bind (run (encodedSigns sides) 3 0x432121303210)) = box207_gram77_run16 := by decide +kernel

private theorem box207_gram77_run : box207_gram75_right.bind (run (encodedSigns sides) 19 0x4321213032104297328621869485928384638163638132813261645143518631653121306310) = box207_gram77_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x4321213032104297328621869485928384638163638132813261645143518631653121306310 box207_gram77_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x43212130321042973286218694859283846381636381 box207_gram77_run8_eq (box207_gram77_run16_eq))

def box207_gram77 : Tree 12 := .close 19 0x4321213032104297328621869485928384638163638132813261645143518631653121306310
private theorem box207_gram77_checked : box207_gram77.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram75_right = true :=
  Tree.checkToFrom_close_eq box207_gram77_run (by decide +kernel)

def box207_gram75 : Tree 12 := .split 44 0x7154a7933281216332819450754073103210409771542163328194507350754032104097216332814031759094503210409743a621633281506164514031321065a843a6a89390832163a953985380533281506164516531 1 3 (102303782871953) box207_gram76 box207_gram77
private theorem box207_gram75_checked : box207_gram75.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram74_left = true :=
  Tree.checkToFrom_split_eq box207_gram75_run box207_gram75_left_eq box207_gram75_right_eq box207_gram76_checked box207_gram77_checked

private def box207_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram74_right.bind (run (encodedSigns sides) 8 0xa793731073a443a66451a7506583a953a0534351))).map Grid.toRows)
private def box207_gram78_run0 : Option (Grid 12) := box207_gram78_run0Rows.map Grid.ofRows
private theorem box207_gram78_run0_eq : (box207_gram74_right.bind (run (encodedSigns sides) 8 0xa793731073a443a66451a7506583a953a0534351)) = box207_gram78_run0 := by decide +kernel

private def box207_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram78_run0.bind (run (encodedSigns sides) 2 0xa7937310))).map Grid.toRows)
private def box207_gram78_run8 : Option (Grid 12) := box207_gram78_run8Rows.map Grid.ofRows
private theorem box207_gram78_run8_eq : (box207_gram78_run0.bind (run (encodedSigns sides) 2 0xa7937310)) = box207_gram78_run8 := by decide +kernel

private theorem box207_gram78_run : box207_gram74_right.bind (run (encodedSigns sides) 10 0xa793731073a443a66451a7506583a953a0534351) = box207_gram78_run8 :=
  run_from_eq (encodedSigns sides) 8 2 0xa793731073a443a66451a7506583a953a0534351 box207_gram78_run0_eq (box207_gram78_run8_eq)

private def box207_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram78_run8 0 0 1 3 (102303782871953) false).map Grid.toRows)
private def box207_gram78_left : Option (Grid 12) := box207_gram78_leftRows.map Grid.ofRows
private theorem box207_gram78_left_eq : splitChild? (encodedSigns sides) box207_gram78_run8 0 0 1 3 (102303782871953) false = box207_gram78_left := by decide +kernel

private def box207_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram78_run8 0 0 1 3 (102303782871953) true).map Grid.toRows)
private def box207_gram78_right : Option (Grid 12) := box207_gram78_rightRows.map Grid.ofRows
private theorem box207_gram78_right_eq : splitChild? (encodedSigns sides) box207_gram78_run8 0 0 1 3 (102303782871953) true = box207_gram78_right := by decide +kernel

private def box207_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram78_left.bind (run (encodedSigns sides) 8 0xa470a730731070a4a074a043708287314031731043a673a471a4a1638153805364514351653150316310))).map Grid.toRows)
private def box207_gram79_run0 : Option (Grid 12) := box207_gram79_run0Rows.map Grid.ofRows
private theorem box207_gram79_run0_eq : (box207_gram78_left.bind (run (encodedSigns sides) 8 0xa470a730731070a4a074a043708287314031731043a673a471a4a1638153805364514351653150316310)) = box207_gram79_run0 := by decide +kernel

private def box207_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram79_run0.bind (run (encodedSigns sides) 8 0xa470a730731070a4a074a043708287314031731043a673a471a4))).map Grid.toRows)
private def box207_gram79_run8 : Option (Grid 12) := box207_gram79_run8Rows.map Grid.ofRows
private theorem box207_gram79_run8_eq : (box207_gram79_run0.bind (run (encodedSigns sides) 8 0xa470a730731070a4a074a043708287314031731043a673a471a4)) = box207_gram79_run8 := by decide +kernel

private def box207_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram79_run8.bind (run (encodedSigns sides) 5 0xa470a730731070a4a074))).map Grid.toRows)
private def box207_gram79_run16 : Option (Grid 12) := box207_gram79_run16Rows.map Grid.ofRows
private theorem box207_gram79_run16_eq : (box207_gram79_run8.bind (run (encodedSigns sides) 5 0xa470a730731070a4a074)) = box207_gram79_run16 := by decide +kernel

private theorem box207_gram79_run : box207_gram78_left.bind (run (encodedSigns sides) 21 0xa470a730731070a4a074a043708287314031731043a673a471a4a1638153805364514351653150316310) = box207_gram79_run16 :=
  run_from_eq (encodedSigns sides) 8 13 0xa470a730731070a4a074a043708287314031731043a673a471a4a1638153805364514351653150316310 box207_gram79_run0_eq (run_from_eq (encodedSigns sides) 8 5 0xa470a730731070a4a074a043708287314031731043a673a471a4 box207_gram79_run8_eq (box207_gram79_run16_eq))

def box207_gram79 : Tree 12 := .close 21 0xa470a730731070a4a074a043708287314031731043a673a471a4a1638153805364514351653150316310
private theorem box207_gram79_checked : box207_gram79.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram78_left = true :=
  Tree.checkToFrom_close_eq box207_gram79_run (by decide +kernel)

private def box207_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram78_right.bind (run (encodedSigns sides) 8 0x806280323281326160212130328621868163638186316310))).map Grid.toRows)
private def box207_gram80_run0 : Option (Grid 12) := box207_gram80_run0Rows.map Grid.ofRows
private theorem box207_gram80_run0_eq : (box207_gram78_right.bind (run (encodedSigns sides) 8 0x806280323281326160212130328621868163638186316310)) = box207_gram80_run0 := by decide +kernel

private def box207_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram80_run0.bind (run (encodedSigns sides) 4 0x8062803232813261))).map Grid.toRows)
private def box207_gram80_run8 : Option (Grid 12) := box207_gram80_run8Rows.map Grid.ofRows
private theorem box207_gram80_run8_eq : (box207_gram80_run0.bind (run (encodedSigns sides) 4 0x8062803232813261)) = box207_gram80_run8 := by decide +kernel

private theorem box207_gram80_run : box207_gram78_right.bind (run (encodedSigns sides) 12 0x806280323281326160212130328621868163638186316310) = box207_gram80_run8 :=
  run_from_eq (encodedSigns sides) 8 4 0x806280323281326160212130328621868163638186316310 box207_gram80_run0_eq (box207_gram80_run8_eq)

def box207_gram80 : Tree 12 := .close 12 0x806280323281326160212130328621868163638186316310
private theorem box207_gram80_checked : box207_gram80.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram78_right = true :=
  Tree.checkToFrom_close_eq box207_gram80_run (by decide +kernel)

def box207_gram78 : Tree 12 := .split 10 0xa793731073a443a66451a7506583a953a0534351 1 3 (102303782871953) box207_gram79 box207_gram80
private theorem box207_gram78_checked : box207_gram78.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram74_right = true :=
  Tree.checkToFrom_split_eq box207_gram78_run box207_gram78_left_eq box207_gram78_right_eq box207_gram79_checked box207_gram80_checked

def box207_gram74 : Tree 12 := .split 9 0x638181636531603163108095a98560212130 3 5 (-81659749351555) box207_gram75 box207_gram78
private theorem box207_gram74_checked : box207_gram74.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram68_right = true :=
  Tree.checkToFrom_split_eq box207_gram74_run box207_gram74_left_eq box207_gram74_right_eq box207_gram75_checked box207_gram78_checked

def box207_gram68 : Tree 12 := .split 1 0x9853 1 3 (91587628330663) box207_gram69 box207_gram74
theorem box207_gram68_checked : box207_gram68.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram60_right = true :=
  Tree.checkToFrom_split_eq box207_gram68_run box207_gram68_left_eq box207_gram68_right_eq box207_gram69_checked box207_gram74_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
