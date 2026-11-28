module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.Bounds

/-! # Motion replay on coherence interval 209
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box209_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram64_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box209_gram72_run0 : Option (Grid 12) := box209_gram72_run0Rows.map Grid.ofRows
private theorem box209_gram72_run0_eq : (box209_gram64_right.bind (run (encodedSigns sides) 1 0x9853)) = box209_gram72_run0 := by decide +kernel

private theorem box209_gram72_run : box209_gram64_right.bind (run (encodedSigns sides) 1 0x9853) = box209_gram72_run0 :=
  box209_gram72_run0_eq

private def box209_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram72_run0 0 0 1 3 (91628862579621) false).map Grid.toRows)
private def box209_gram72_left : Option (Grid 12) := box209_gram72_leftRows.map Grid.ofRows
private theorem box209_gram72_left_eq : splitChild? (encodedSigns sides) box209_gram72_run0 0 0 1 3 (91628862579621) false = box209_gram72_left := by decide +kernel

private def box209_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram72_run0 0 0 1 3 (91628862579621) true).map Grid.toRows)
private def box209_gram72_right : Option (Grid 12) := box209_gram72_rightRows.map Grid.ofRows
private theorem box209_gram72_right_eq : splitChild? (encodedSigns sides) box209_gram72_run0 0 0 1 3 (91628862579621) true = box209_gram72_right := by decide +kernel

private def box209_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram72_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a664316310a985608380536310809543515031))).map Grid.toRows)
private def box209_gram73_run0 : Option (Grid 12) := box209_gram73_run0Rows.map Grid.ofRows
private theorem box209_gram73_run0_eq : (box209_gram72_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a664316310a985608380536310809543515031)) = box209_gram73_run0 := by decide +kernel

private def box209_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram73_run0.bind (run (encodedSigns sides) 6 0x43a6643143a6643143a66431))).map Grid.toRows)
private def box209_gram73_run8 : Option (Grid 12) := box209_gram73_run8Rows.map Grid.ofRows
private theorem box209_gram73_run8_eq : (box209_gram73_run0.bind (run (encodedSigns sides) 6 0x43a6643143a6643143a66431)) = box209_gram73_run8 := by decide +kernel

private theorem box209_gram73_run : box209_gram72_left.bind (run (encodedSigns sides) 14 0x43a6643143a6643143a664316310a985608380536310809543515031) = box209_gram73_run8 :=
  run_from_eq (encodedSigns sides) 8 6 0x43a6643143a6643143a664316310a985608380536310809543515031 box209_gram73_run0_eq (box209_gram73_run8_eq)

private def box209_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram73_run8 0 0 3 5 (-81678725266661) false).map Grid.toRows)
private def box209_gram73_left : Option (Grid 12) := box209_gram73_leftRows.map Grid.ofRows
private theorem box209_gram73_left_eq : splitChild? (encodedSigns sides) box209_gram73_run8 0 0 3 5 (-81678725266661) false = box209_gram73_left := by decide +kernel

private def box209_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram73_run8 0 0 3 5 (-81678725266661) true).map Grid.toRows)
private def box209_gram73_right : Option (Grid 12) := box209_gram73_rightRows.map Grid.ofRows
private theorem box209_gram73_right_eq : splitChild? (encodedSigns sides) box209_gram73_run8 0 0 3 5 (-81678725266661) true = box209_gram73_right := by decide +kernel

private def box209_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram73_left.bind (run (encodedSigns sides) 8 0x43a66431a750638175909183908398538153a0535031))).map Grid.toRows)
private def box209_gram74_run0 : Option (Grid 12) := box209_gram74_run0Rows.map Grid.ofRows
private theorem box209_gram74_run0_eq : (box209_gram73_left.bind (run (encodedSigns sides) 8 0x43a66431a750638175909183908398538153a0535031)) = box209_gram74_run0 := by decide +kernel

private def box209_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram74_run0.bind (run (encodedSigns sides) 3 0x43a66431a750))).map Grid.toRows)
private def box209_gram74_run8 : Option (Grid 12) := box209_gram74_run8Rows.map Grid.ofRows
private theorem box209_gram74_run8_eq : (box209_gram74_run0.bind (run (encodedSigns sides) 3 0x43a66431a750)) = box209_gram74_run8 := by decide +kernel

private theorem box209_gram74_run : box209_gram73_left.bind (run (encodedSigns sides) 11 0x43a66431a750638175909183908398538153a0535031) = box209_gram74_run8 :=
  run_from_eq (encodedSigns sides) 8 3 0x43a66431a750638175909183908398538153a0535031 box209_gram74_run0_eq (box209_gram74_run8_eq)

private def box209_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram74_run8 0 0 1 3 (80928117976942) false).map Grid.toRows)
private def box209_gram74_left : Option (Grid 12) := box209_gram74_leftRows.map Grid.ofRows
private theorem box209_gram74_left_eq : splitChild? (encodedSigns sides) box209_gram74_run8 0 0 1 3 (80928117976942) false = box209_gram74_left := by decide +kernel

private def box209_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram74_run8 0 0 1 3 (80928117976942) true).map Grid.toRows)
private def box209_gram74_right : Option (Grid 12) := box209_gram74_rightRows.map Grid.ofRows
private theorem box209_gram74_right_eq : splitChild? (encodedSigns sides) box209_gram74_run8 0 0 1 3 (80928117976942) true = box209_gram74_right := by decide +kernel

private def box209_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram74_left.bind (run (encodedSigns sides) 8 0x54314370317073a470a4a07471544073a04370828731753140317540731043a6819573a4715470828731753164314031759043a673a463a4739490839153815380534351643150316310))).map Grid.toRows)
private def box209_gram75_run0 : Option (Grid 12) := box209_gram75_run0Rows.map Grid.ofRows
private theorem box209_gram75_run0_eq : (box209_gram74_left.bind (run (encodedSigns sides) 8 0x54314370317073a470a4a07471544073a04370828731753140317540731043a6819573a4715470828731753164314031759043a673a463a4739490839153815380534351643150316310)) = box209_gram75_run0 := by decide +kernel

private def box209_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram75_run0.bind (run (encodedSigns sides) 8 0x54314370317073a470a4a07471544073a04370828731753140317540731043a6819573a4715470828731753164314031759043a673a463a47394))).map Grid.toRows)
private def box209_gram75_run8 : Option (Grid 12) := box209_gram75_run8Rows.map Grid.ofRows
private theorem box209_gram75_run8_eq : (box209_gram75_run0.bind (run (encodedSigns sides) 8 0x54314370317073a470a4a07471544073a04370828731753140317540731043a6819573a4715470828731753164314031759043a673a463a47394)) = box209_gram75_run8 := by decide +kernel

private def box209_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram75_run8.bind (run (encodedSigns sides) 8 0x54314370317073a470a4a07471544073a04370828731753140317540731043a6819573a4715470828731))).map Grid.toRows)
private def box209_gram75_run16 : Option (Grid 12) := box209_gram75_run16Rows.map Grid.ofRows
private theorem box209_gram75_run16_eq : (box209_gram75_run8.bind (run (encodedSigns sides) 8 0x54314370317073a470a4a07471544073a04370828731753140317540731043a6819573a4715470828731)) = box209_gram75_run16 := by decide +kernel

private def box209_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram75_run16.bind (run (encodedSigns sides) 8 0x54314370317073a470a4a07471544073a0437082873175314031))).map Grid.toRows)
private def box209_gram75_run24 : Option (Grid 12) := box209_gram75_run24Rows.map Grid.ofRows
private theorem box209_gram75_run24_eq : (box209_gram75_run16.bind (run (encodedSigns sides) 8 0x54314370317073a470a4a07471544073a0437082873175314031)) = box209_gram75_run24 := by decide +kernel

private def box209_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram75_run24.bind (run (encodedSigns sides) 5 0x54314370317073a470a4))).map Grid.toRows)
private def box209_gram75_run32 : Option (Grid 12) := box209_gram75_run32Rows.map Grid.ofRows
private theorem box209_gram75_run32_eq : (box209_gram75_run24.bind (run (encodedSigns sides) 5 0x54314370317073a470a4)) = box209_gram75_run32 := by decide +kernel

private theorem box209_gram75_run : box209_gram74_left.bind (run (encodedSigns sides) 37 0x54314370317073a470a4a07471544073a04370828731753140317540731043a6819573a4715470828731753164314031759043a673a463a4739490839153815380534351643150316310) = box209_gram75_run32 :=
  run_from_eq (encodedSigns sides) 8 29 0x54314370317073a470a4a07471544073a04370828731753140317540731043a6819573a4715470828731753164314031759043a673a463a4739490839153815380534351643150316310 box209_gram75_run0_eq (run_from_eq (encodedSigns sides) 8 21 0x54314370317073a470a4a07471544073a04370828731753140317540731043a6819573a4715470828731753164314031759043a673a463a47394 box209_gram75_run8_eq (run_from_eq (encodedSigns sides) 8 13 0x54314370317073a470a4a07471544073a04370828731753140317540731043a6819573a4715470828731 box209_gram75_run16_eq (run_from_eq (encodedSigns sides) 8 5 0x54314370317073a470a4a07471544073a0437082873175314031 box209_gram75_run24_eq (box209_gram75_run32_eq))))

def box209_gram75 : Tree 12 := .close 37 0x54314370317073a470a4a07471544073a04370828731753140317540731043a6819573a4715470828731753164314031759043a673a463a4739490839153815380534351643150316310
private theorem box209_gram75_checked : box209_gram75.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram74_left = true :=
  Tree.checkToFrom_close_eq box209_gram75_run (by decide +kernel)

private def box209_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram74_right.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a5747154708287317590a750754073a4715487937082873140317540731043a673a47154a0437082873164314031759043a673a490838153805363814351503173106310))).map Grid.toRows)
private def box209_gram76_run0 : Option (Grid 12) := box209_gram76_run0Rows.map Grid.ofRows
private theorem box209_gram76_run0_eq : (box209_gram74_right.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a5747154708287317590a750754073a4715487937082873140317540731043a673a47154a0437082873164314031759043a673a490838153805363814351503173106310)) = box209_gram76_run0 := by decide +kernel

private def box209_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram76_run0.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a5747154708287317590a750754073a4715487937082873140317540731043a673a47154a0437082873164314031759043a673a4))).map Grid.toRows)
private def box209_gram76_run8 : Option (Grid 12) := box209_gram76_run8Rows.map Grid.ofRows
private theorem box209_gram76_run8_eq : (box209_gram76_run0.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a5747154708287317590a750754073a4715487937082873140317540731043a673a47154a0437082873164314031759043a673a4)) = box209_gram76_run8 := by decide +kernel

private def box209_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram76_run8.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a5747154708287317590a750754073a4715487937082873140317540731043a673a47154))).map Grid.toRows)
private def box209_gram76_run16 : Option (Grid 12) := box209_gram76_run16Rows.map Grid.ofRows
private theorem box209_gram76_run16_eq : (box209_gram76_run8.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a5747154708287317590a750754073a4715487937082873140317540731043a673a47154)) = box209_gram76_run16 := by decide +kernel

private def box209_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram76_run16.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a5747154708287317590a750754073a471548793))).map Grid.toRows)
private def box209_gram76_run24 : Option (Grid 12) := box209_gram76_run24Rows.map Grid.ofRows
private theorem box209_gram76_run24_eq : (box209_gram76_run16.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a5747154708287317590a750754073a471548793)) = box209_gram76_run24 := by decide +kernel

private def box209_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram76_run24.bind (run (encodedSigns sides) 6 0x74a3a793a9537310a5747154))).map Grid.toRows)
private def box209_gram76_run32 : Option (Grid 12) := box209_gram76_run32Rows.map Grid.ofRows
private theorem box209_gram76_run32_eq : (box209_gram76_run24.bind (run (encodedSigns sides) 6 0x74a3a793a9537310a5747154)) = box209_gram76_run32 := by decide +kernel

private theorem box209_gram76_run : box209_gram74_right.bind (run (encodedSigns sides) 38 0x74a3a793a9537310a5747154708287317590a750754073a4715487937082873140317540731043a673a47154a0437082873164314031759043a673a490838153805363814351503173106310) = box209_gram76_run32 :=
  run_from_eq (encodedSigns sides) 8 30 0x74a3a793a9537310a5747154708287317590a750754073a4715487937082873140317540731043a673a47154a0437082873164314031759043a673a490838153805363814351503173106310 box209_gram76_run0_eq (run_from_eq (encodedSigns sides) 8 22 0x74a3a793a9537310a5747154708287317590a750754073a4715487937082873140317540731043a673a47154a0437082873164314031759043a673a4 box209_gram76_run8_eq (run_from_eq (encodedSigns sides) 8 14 0x74a3a793a9537310a5747154708287317590a750754073a4715487937082873140317540731043a673a47154 box209_gram76_run16_eq (run_from_eq (encodedSigns sides) 8 6 0x74a3a793a9537310a5747154708287317590a750754073a471548793 box209_gram76_run24_eq (box209_gram76_run32_eq))))

def box209_gram76 : Tree 12 := .close 38 0x74a3a793a9537310a5747154708287317590a750754073a4715487937082873140317540731043a673a47154a0437082873164314031759043a673a490838153805363814351503173106310
private theorem box209_gram76_checked : box209_gram76.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram74_right = true :=
  Tree.checkToFrom_close_eq box209_gram76_run (by decide +kernel)

def box209_gram74 : Tree 12 := .split 11 0x43a66431a750638175909183908398538153a0535031 1 3 (80928117976942) box209_gram75 box209_gram76
private theorem box209_gram74_checked : box209_gram74.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram73_left = true :=
  Tree.checkToFrom_split_eq box209_gram74_run box209_gram74_left_eq box209_gram74_right_eq box209_gram75_checked box209_gram76_checked

private def box209_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram73_right.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6819573a463a4715491737531643143a673a463a47394915364317590a75063a49183908398538153a053805343515031))).map Grid.toRows)
private def box209_gram77_run0 : Option (Grid 12) := box209_gram77_run0Rows.map Grid.ofRows
private theorem box209_gram77_run0_eq : (box209_gram73_right.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6819573a463a4715491737531643143a673a463a47394915364317590a75063a49183908398538153a053805343515031)) = box209_gram77_run0 := by decide +kernel

private def box209_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram77_run0.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6819573a463a4715491737531643143a673a463a47394915364317590a75063a4))).map Grid.toRows)
private def box209_gram77_run8 : Option (Grid 12) := box209_gram77_run8Rows.map Grid.ofRows
private theorem box209_gram77_run8_eq : (box209_gram77_run0.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6819573a463a4715491737531643143a673a463a47394915364317590a75063a4)) = box209_gram77_run8 := by decide +kernel

private def box209_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram77_run8.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6819573a463a4715491737531643143a6))).map Grid.toRows)
private def box209_gram77_run16 : Option (Grid 12) := box209_gram77_run16Rows.map Grid.ofRows
private theorem box209_gram77_run16_eq : (box209_gram77_run8.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6819573a463a4715491737531643143a6)) = box209_gram77_run16 := by decide +kernel

private def box209_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram77_run16.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6))).map Grid.toRows)
private def box209_gram77_run24 : Option (Grid 12) := box209_gram77_run24Rows.map Grid.ofRows
private theorem box209_gram77_run24_eq : (box209_gram77_run16.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6)) = box209_gram77_run24 := by decide +kernel

private def box209_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram77_run24.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163))).map Grid.toRows)
private def box209_gram77_run32 : Option (Grid 12) := box209_gram77_run32Rows.map Grid.ofRows
private theorem box209_gram77_run32_eq : (box209_gram77_run24.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163)) = box209_gram77_run32 := by decide +kernel

private def box209_gram77_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram77_run32.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031))).map Grid.toRows)
private def box209_gram77_run40 : Option (Grid 12) := box209_gram77_run40Rows.map Grid.ofRows
private theorem box209_gram77_run40_eq : (box209_gram77_run32.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031)) = box209_gram77_run40 := by decide +kernel

private def box209_gram77_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram77_run40.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053))).map Grid.toRows)
private def box209_gram77_run48 : Option (Grid 12) := box209_gram77_run48Rows.map Grid.ofRows
private theorem box209_gram77_run48_eq : (box209_gram77_run40.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053)) = box209_gram77_run48 := by decide +kernel

private def box209_gram77_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram77_run48.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6))).map Grid.toRows)
private def box209_gram77_run56 : Option (Grid 12) := box209_gram77_run56Rows.map Grid.ofRows
private theorem box209_gram77_run56_eq : (box209_gram77_run48.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6)) = box209_gram77_run56 := by decide +kernel

private def box209_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram77_run56.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543))).map Grid.toRows)
private def box209_gram77_run64 : Option (Grid 12) := box209_gram77_run64Rows.map Grid.ofRows
private theorem box209_gram77_run64_eq : (box209_gram77_run56.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543)) = box209_gram77_run64 := by decide +kernel

private def box209_gram77_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram77_run64.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4))).map Grid.toRows)
private def box209_gram77_run72 : Option (Grid 12) := box209_gram77_run72Rows.map Grid.ofRows
private theorem box209_gram77_run72_eq : (box209_gram77_run64.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4)) = box209_gram77_run72 := by decide +kernel

private def box209_gram77_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram77_run72.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531))).map Grid.toRows)
private def box209_gram77_run80 : Option (Grid 12) := box209_gram77_run80Rows.map Grid.ofRows
private theorem box209_gram77_run80_eq : (box209_gram77_run72.bind (run (encodedSigns sides) 8 0x5431317043a673a470a471544073a053754370824351504187317531)) = box209_gram77_run80 := by decide +kernel

private def box209_gram77_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram77_run80.bind (run (encodedSigns sides) 6 0x5431317043a673a470a47154))).map Grid.toRows)
private def box209_gram77_run88 : Option (Grid 12) := box209_gram77_run88Rows.map Grid.ofRows
private theorem box209_gram77_run88_eq : (box209_gram77_run80.bind (run (encodedSigns sides) 6 0x5431317043a673a470a47154)) = box209_gram77_run88 := by decide +kernel

private theorem box209_gram77_run : box209_gram73_right.bind (run (encodedSigns sides) 94 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6819573a463a4715491737531643143a673a463a47394915364317590a75063a49183908398538153a053805343515031) = box209_gram77_run88 :=
  run_from_eq (encodedSigns sides) 8 86 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6819573a463a4715491737531643143a673a463a47394915364317590a75063a49183908398538153a053805343515031 box209_gram77_run0_eq (run_from_eq (encodedSigns sides) 8 78 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6819573a463a4715491737531643143a673a463a47394915364317590a75063a4 box209_gram77_run8_eq (run_from_eq (encodedSigns sides) 8 70 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6819573a463a4715491737531643143a6 box209_gram77_run16_eq (run_from_eq (encodedSigns sides) 8 62 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6 box209_gram77_run24_eq (run_from_eq (encodedSigns sides) 8 54 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163 box209_gram77_run32_eq (run_from_eq (encodedSigns sides) 8 46 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031 box209_gram77_run40_eq (run_from_eq (encodedSigns sides) 8 38 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053 box209_gram77_run48_eq (run_from_eq (encodedSigns sides) 8 30 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6 box209_gram77_run56_eq (run_from_eq (encodedSigns sides) 8 22 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543 box209_gram77_run64_eq (run_from_eq (encodedSigns sides) 8 14 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4 box209_gram77_run72_eq (run_from_eq (encodedSigns sides) 8 6 0x5431317043a673a470a471544073a053754370824351504187317531 box209_gram77_run80_eq (box209_gram77_run88_eq)))))))))))

def box209_gram77 : Tree 12 := .close 94 0x5431317043a673a470a471544073a053754370824351504187317531643140313170731043a6819573a463a4a5747154a79391734073a95380537543708250418731753164314031731043a6819573a463a4a5747154917340738053754370825041a7318731753164314031731043a6819573a463a471549173a163805370825041873175316431403143a6819573a463a4715491737531643143a673a463a47394915364317590a75063a49183908398538153a053805343515031
private theorem box209_gram77_checked : box209_gram77.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram73_right = true :=
  Tree.checkToFrom_close_eq box209_gram77_run (by decide +kernel)

def box209_gram73 : Tree 12 := .split 14 0x43a6643143a6643143a664316310a985608380536310809543515031 3 5 (-81678725266661) box209_gram74 box209_gram77
private theorem box209_gram73_checked : box209_gram73.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram72_left = true :=
  Tree.checkToFrom_split_eq box209_gram73_run box209_gram73_left_eq box209_gram73_right_eq box209_gram74_checked box209_gram77_checked

private def box209_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram72_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a9856381602121307310))).map Grid.toRows)
private def box209_gram78_run0 : Option (Grid 12) := box209_gram78_run0Rows.map Grid.ofRows
private theorem box209_gram78_run0_eq : (box209_gram72_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a9856381602121307310)) = box209_gram78_run0 := by decide +kernel

private def box209_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram78_run0.bind (run (encodedSigns sides) 3 0x638181636531))).map Grid.toRows)
private def box209_gram78_run8 : Option (Grid 12) := box209_gram78_run8Rows.map Grid.ofRows
private theorem box209_gram78_run8_eq : (box209_gram78_run0.bind (run (encodedSigns sides) 3 0x638181636531)) = box209_gram78_run8 := by decide +kernel

private theorem box209_gram78_run : box209_gram72_right.bind (run (encodedSigns sides) 11 0x638181636531603163108095a9856381602121307310) = box209_gram78_run8 :=
  run_from_eq (encodedSigns sides) 8 3 0x638181636531603163108095a9856381602121307310 box209_gram78_run0_eq (box209_gram78_run8_eq)

private def box209_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram78_run8 0 0 3 5 (-81678725266661) false).map Grid.toRows)
private def box209_gram78_left : Option (Grid 12) := box209_gram78_leftRows.map Grid.ofRows
private theorem box209_gram78_left_eq : splitChild? (encodedSigns sides) box209_gram78_run8 0 0 3 5 (-81678725266661) false = box209_gram78_left := by decide +kernel

private def box209_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram78_run8 0 0 3 5 (-81678725266661) true).map Grid.toRows)
private def box209_gram78_right : Option (Grid 12) := box209_gram78_rightRows.map Grid.ofRows
private theorem box209_gram78_right_eq : splitChild? (encodedSigns sides) box209_gram78_run8 0 0 3 5 (-81678725266661) true = box209_gram78_right := by decide +kernel

private def box209_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram78_left.bind (run (encodedSigns sides) 8 0x2163328173107154a79321637540321073a421633281a73140317590321043a62163328150616451321065a8a89390832163a95398538053328150616531))).map Grid.toRows)
private def box209_gram79_run0 : Option (Grid 12) := box209_gram79_run0Rows.map Grid.ofRows
private theorem box209_gram79_run0_eq : (box209_gram78_left.bind (run (encodedSigns sides) 8 0x2163328173107154a79321637540321073a421633281a73140317590321043a62163328150616451321065a8a89390832163a95398538053328150616531)) = box209_gram79_run0 := by decide +kernel

private def box209_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram79_run0.bind (run (encodedSigns sides) 8 0x2163328173107154a79321637540321073a421633281a73140317590321043a62163328150616451321065a8a893))).map Grid.toRows)
private def box209_gram79_run8 : Option (Grid 12) := box209_gram79_run8Rows.map Grid.ofRows
private theorem box209_gram79_run8_eq : (box209_gram79_run0.bind (run (encodedSigns sides) 8 0x2163328173107154a79321637540321073a421633281a73140317590321043a62163328150616451321065a8a893)) = box209_gram79_run8 := by decide +kernel

private def box209_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram79_run8.bind (run (encodedSigns sides) 8 0x2163328173107154a79321637540321073a421633281a731403175903210))).map Grid.toRows)
private def box209_gram79_run16 : Option (Grid 12) := box209_gram79_run16Rows.map Grid.ofRows
private theorem box209_gram79_run16_eq : (box209_gram79_run8.bind (run (encodedSigns sides) 8 0x2163328173107154a79321637540321073a421633281a731403175903210)) = box209_gram79_run16 := by decide +kernel

private def box209_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram79_run16.bind (run (encodedSigns sides) 7 0x2163328173107154a79321637540))).map Grid.toRows)
private def box209_gram79_run24 : Option (Grid 12) := box209_gram79_run24Rows.map Grid.ofRows
private theorem box209_gram79_run24_eq : (box209_gram79_run16.bind (run (encodedSigns sides) 7 0x2163328173107154a79321637540)) = box209_gram79_run24 := by decide +kernel

private theorem box209_gram79_run : box209_gram78_left.bind (run (encodedSigns sides) 31 0x2163328173107154a79321637540321073a421633281a73140317590321043a62163328150616451321065a8a89390832163a95398538053328150616531) = box209_gram79_run24 :=
  run_from_eq (encodedSigns sides) 8 23 0x2163328173107154a79321637540321073a421633281a73140317590321043a62163328150616451321065a8a89390832163a95398538053328150616531 box209_gram79_run0_eq (run_from_eq (encodedSigns sides) 8 15 0x2163328173107154a79321637540321073a421633281a73140317590321043a62163328150616451321065a8a893 box209_gram79_run8_eq (run_from_eq (encodedSigns sides) 8 7 0x2163328173107154a79321637540321073a421633281a731403175903210 box209_gram79_run16_eq (box209_gram79_run24_eq)))

private def box209_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram79_run24 0 0 1 3 (102329607182300) false).map Grid.toRows)
private def box209_gram79_left : Option (Grid 12) := box209_gram79_leftRows.map Grid.ofRows
private theorem box209_gram79_left_eq : splitChild? (encodedSigns sides) box209_gram79_run24 0 0 1 3 (102329607182300) false = box209_gram79_left := by decide +kernel

private def box209_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram79_run24 0 0 1 3 (102329607182300) true).map Grid.toRows)
private def box209_gram79_right : Option (Grid 12) := box209_gram79_rightRows.map Grid.ofRows
private theorem box209_gram79_right_eq : splitChild? (encodedSigns sides) box209_gram79_run24 0 0 1 3 (102329607182300) true = box209_gram79_right := by decide +kernel

private def box209_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram79_left.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4a5747154a7937062638176314031759094507540731043a6a18673a48163706250616451435186317631653140316310))).map Grid.toRows)
private def box209_gram80_run0 : Option (Grid 12) := box209_gram80_run0Rows.map Grid.ofRows
private theorem box209_gram80_run0_eq : (box209_gram79_left.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4a5747154a7937062638176314031759094507540731043a6a18673a48163706250616451435186317631653140316310)) = box209_gram80_run0 := by decide +kernel

private def box209_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram80_run0.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4a5747154a7937062638176314031759094507540731043a6a18673a481637062))).map Grid.toRows)
private def box209_gram80_run8 : Option (Grid 12) := box209_gram80_run8Rows.map Grid.ofRows
private theorem box209_gram80_run8_eq : (box209_gram80_run0.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4a5747154a7937062638176314031759094507540731043a6a18673a481637062)) = box209_gram80_run8 := by decide +kernel

private def box209_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram80_run8.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4a5747154a79370626381763140317590))).map Grid.toRows)
private def box209_gram80_run16 : Option (Grid 12) := box209_gram80_run16Rows.map Grid.ofRows
private theorem box209_gram80_run16_eq : (box209_gram80_run8.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4a5747154a79370626381763140317590)) = box209_gram80_run16 := by decide +kernel

private def box209_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram80_run16.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4))).map Grid.toRows)
private def box209_gram80_run24 : Option (Grid 12) := box209_gram80_run24Rows.map Grid.ofRows
private theorem box209_gram80_run24_eq : (box209_gram80_run16.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4)) = box209_gram80_run24 := by decide +kernel

private def box209_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram80_run24.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793))).map Grid.toRows)
private def box209_gram80_run32 : Option (Grid 12) := box209_gram80_run32Rows.map Grid.ofRows
private theorem box209_gram80_run32_eq : (box209_gram80_run24.bind (run (encodedSigns sides) 8 0xa154a593a973a95397537540731073a5a5747154a793)) = box209_gram80_run32 := by decide +kernel

private def box209_gram80_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram80_run32.bind (run (encodedSigns sides) 3 0xa154a593a973))).map Grid.toRows)
private def box209_gram80_run40 : Option (Grid 12) := box209_gram80_run40Rows.map Grid.ofRows
private theorem box209_gram80_run40_eq : (box209_gram80_run32.bind (run (encodedSigns sides) 3 0xa154a593a973)) = box209_gram80_run40 := by decide +kernel

private theorem box209_gram80_run : box209_gram79_left.bind (run (encodedSigns sides) 43 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4a5747154a7937062638176314031759094507540731043a6a18673a48163706250616451435186317631653140316310) = box209_gram80_run40 :=
  run_from_eq (encodedSigns sides) 8 35 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4a5747154a7937062638176314031759094507540731043a6a18673a48163706250616451435186317631653140316310 box209_gram80_run0_eq (run_from_eq (encodedSigns sides) 8 27 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4a5747154a7937062638176314031759094507540731043a6a18673a481637062 box209_gram80_run8_eq (run_from_eq (encodedSigns sides) 8 19 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4a5747154a79370626381763140317590 box209_gram80_run16_eq (run_from_eq (encodedSigns sides) 8 11 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4 box209_gram80_run24_eq (run_from_eq (encodedSigns sides) 8 3 0xa154a593a973a95397537540731073a5a5747154a793 box209_gram80_run32_eq (box209_gram80_run40_eq)))))

def box209_gram80 : Tree 12 := .close 43 0xa154a593a973a95397537540731073a5a5747154a793a95370627631759075407310409773a4a5747154a7937062638176314031759094507540731043a6a18673a48163706250616451435186317631653140316310
private theorem box209_gram80_checked : box209_gram80.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram79_left = true :=
  Tree.checkToFrom_close_eq box209_gram80_run (by decide +kernel)

private def box209_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram79_right.bind (run (encodedSigns sides) 8 0x4321213032104297328621869485928384638163638132813261645143518631653121306310))).map Grid.toRows)
private def box209_gram81_run0 : Option (Grid 12) := box209_gram81_run0Rows.map Grid.ofRows
private theorem box209_gram81_run0_eq : (box209_gram79_right.bind (run (encodedSigns sides) 8 0x4321213032104297328621869485928384638163638132813261645143518631653121306310)) = box209_gram81_run0 := by decide +kernel

private def box209_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram81_run0.bind (run (encodedSigns sides) 8 0x43212130321042973286218694859283846381636381))).map Grid.toRows)
private def box209_gram81_run8 : Option (Grid 12) := box209_gram81_run8Rows.map Grid.ofRows
private theorem box209_gram81_run8_eq : (box209_gram81_run0.bind (run (encodedSigns sides) 8 0x43212130321042973286218694859283846381636381)) = box209_gram81_run8 := by decide +kernel

private def box209_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram81_run8.bind (run (encodedSigns sides) 3 0x432121303210))).map Grid.toRows)
private def box209_gram81_run16 : Option (Grid 12) := box209_gram81_run16Rows.map Grid.ofRows
private theorem box209_gram81_run16_eq : (box209_gram81_run8.bind (run (encodedSigns sides) 3 0x432121303210)) = box209_gram81_run16 := by decide +kernel

private theorem box209_gram81_run : box209_gram79_right.bind (run (encodedSigns sides) 19 0x4321213032104297328621869485928384638163638132813261645143518631653121306310) = box209_gram81_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x4321213032104297328621869485928384638163638132813261645143518631653121306310 box209_gram81_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x43212130321042973286218694859283846381636381 box209_gram81_run8_eq (box209_gram81_run16_eq))

def box209_gram81 : Tree 12 := .close 19 0x4321213032104297328621869485928384638163638132813261645143518631653121306310
private theorem box209_gram81_checked : box209_gram81.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram79_right = true :=
  Tree.checkToFrom_close_eq box209_gram81_run (by decide +kernel)

def box209_gram79 : Tree 12 := .split 31 0x2163328173107154a79321637540321073a421633281a73140317590321043a62163328150616451321065a8a89390832163a95398538053328150616531 1 3 (102329607182300) box209_gram80 box209_gram81
private theorem box209_gram79_checked : box209_gram79.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram78_left = true :=
  Tree.checkToFrom_split_eq box209_gram79_run box209_gram79_left_eq box209_gram79_right_eq box209_gram80_checked box209_gram81_checked

private def box209_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram78_right.bind (run (encodedSigns sides) 8 0xa79373107154754073a432814031759043a6a79390838053506164516583a9534351))).map Grid.toRows)
private def box209_gram82_run0 : Option (Grid 12) := box209_gram82_run0Rows.map Grid.ofRows
private theorem box209_gram82_run0_eq : (box209_gram78_right.bind (run (encodedSigns sides) 8 0xa79373107154754073a432814031759043a6a79390838053506164516583a9534351)) = box209_gram82_run0 := by decide +kernel

private def box209_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram82_run0.bind (run (encodedSigns sides) 8 0xa79373107154754073a432814031759043a6))).map Grid.toRows)
private def box209_gram82_run8 : Option (Grid 12) := box209_gram82_run8Rows.map Grid.ofRows
private theorem box209_gram82_run8_eq : (box209_gram82_run0.bind (run (encodedSigns sides) 8 0xa79373107154754073a432814031759043a6)) = box209_gram82_run8 := by decide +kernel

private def box209_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram82_run8.bind (run (encodedSigns sides) 1 0xa793))).map Grid.toRows)
private def box209_gram82_run16 : Option (Grid 12) := box209_gram82_run16Rows.map Grid.ofRows
private theorem box209_gram82_run16_eq : (box209_gram82_run8.bind (run (encodedSigns sides) 1 0xa793)) = box209_gram82_run16 := by decide +kernel

private theorem box209_gram82_run : box209_gram78_right.bind (run (encodedSigns sides) 17 0xa79373107154754073a432814031759043a6a79390838053506164516583a9534351) = box209_gram82_run16 :=
  run_from_eq (encodedSigns sides) 8 9 0xa79373107154754073a432814031759043a6a79390838053506164516583a9534351 box209_gram82_run0_eq (run_from_eq (encodedSigns sides) 8 1 0xa79373107154754073a432814031759043a6 box209_gram82_run8_eq (box209_gram82_run16_eq))

private def box209_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram82_run16 0 0 1 3 (102329607182300) false).map Grid.toRows)
private def box209_gram82_left : Option (Grid 12) := box209_gram82_leftRows.map Grid.ofRows
private theorem box209_gram82_left_eq : splitChild? (encodedSigns sides) box209_gram82_run16 0 0 1 3 (102329607182300) false = box209_gram82_left := by decide +kernel

private def box209_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram82_run16 0 0 1 3 (102329607182300) true).map Grid.toRows)
private def box209_gram82_right : Option (Grid 12) := box209_gram82_rightRows.map Grid.ofRows
private theorem box209_gram82_right_eq : splitChild? (encodedSigns sides) box209_gram82_run16 0 0 1 3 (102329607182300) true = box209_gram82_right := by decide +kernel

private def box209_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram82_left.bind (run (encodedSigns sides) 8 0x60212170713073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a043706232616451435176316531503140316310))).map Grid.toRows)
private def box209_gram83_run0 : Option (Grid 12) := box209_gram83_run0Rows.map Grid.ofRows
private theorem box209_gram83_run0_eq : (box209_gram82_left.bind (run (encodedSigns sides) 8 0x60212170713073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a043706232616451435176316531503140316310)) = box209_gram83_run0 := by decide +kernel

private def box209_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram83_run0.bind (run (encodedSigns sides) 8 0x60212170713073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a0437062))).map Grid.toRows)
private def box209_gram83_run8 : Option (Grid 12) := box209_gram83_run8Rows.map Grid.ofRows
private theorem box209_gram83_run8_eq : (box209_gram83_run0.bind (run (encodedSigns sides) 8 0x60212170713073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a0437062)) = box209_gram83_run8 := by decide +kernel

private def box209_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram83_run8.bind (run (encodedSigns sides) 8 0x60212170713073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a6))).map Grid.toRows)
private def box209_gram83_run16 : Option (Grid 12) := box209_gram83_run16Rows.map Grid.ofRows
private theorem box209_gram83_run16_eq : (box209_gram83_run8.bind (run (encodedSigns sides) 8 0x60212170713073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a6)) = box209_gram83_run16 := by decide +kernel

private def box209_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram83_run16.bind (run (encodedSigns sides) 8 0x60212170713073a471a470a4a07440732163a143a0437082))).map Grid.toRows)
private def box209_gram83_run24 : Option (Grid 12) := box209_gram83_run24Rows.map Grid.ofRows
private theorem box209_gram83_run24_eq : (box209_gram83_run16.bind (run (encodedSigns sides) 8 0x60212170713073a471a470a4a07440732163a143a0437082)) = box209_gram83_run24 := by decide +kernel

private def box209_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram83_run24.bind (run (encodedSigns sides) 4 0x60212170713073a4))).map Grid.toRows)
private def box209_gram83_run32 : Option (Grid 12) := box209_gram83_run32Rows.map Grid.ofRows
private theorem box209_gram83_run32_eq : (box209_gram83_run24.bind (run (encodedSigns sides) 4 0x60212170713073a4)) = box209_gram83_run32 := by decide +kernel

private theorem box209_gram83_run : box209_gram82_left.bind (run (encodedSigns sides) 36 0x60212170713073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a043706232616451435176316531503140316310) = box209_gram83_run32 :=
  run_from_eq (encodedSigns sides) 8 28 0x60212170713073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a043706232616451435176316531503140316310 box209_gram83_run0_eq (run_from_eq (encodedSigns sides) 8 20 0x60212170713073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a0437062 box209_gram83_run8_eq (run_from_eq (encodedSigns sides) 8 12 0x60212170713073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a6 box209_gram83_run16_eq (run_from_eq (encodedSigns sides) 8 4 0x60212170713073a471a470a4a07440732163a143a0437082 box209_gram83_run24_eq (box209_gram83_run32_eq))))

def box209_gram83 : Tree 12 := .close 36 0x60212170713073a471a470a4a07440732163a143a0437082328187314031a75075407310321043a673a471a4a163216381538053a043706232616451435176316531503140316310
private theorem box209_gram83_checked : box209_gram83.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram82_left = true :=
  Tree.checkToFrom_close_eq box209_gram83_run (by decide +kernel)

private def box209_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram82_right.bind (run (encodedSigns sides) 8 0x3281326121303120328621868163638186316310))).map Grid.toRows)
private def box209_gram84_run0 : Option (Grid 12) := box209_gram84_run0Rows.map Grid.ofRows
private theorem box209_gram84_run0_eq : (box209_gram82_right.bind (run (encodedSigns sides) 8 0x3281326121303120328621868163638186316310)) = box209_gram84_run0 := by decide +kernel

private def box209_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram84_run0.bind (run (encodedSigns sides) 2 0x32813261))).map Grid.toRows)
private def box209_gram84_run8 : Option (Grid 12) := box209_gram84_run8Rows.map Grid.ofRows
private theorem box209_gram84_run8_eq : (box209_gram84_run0.bind (run (encodedSigns sides) 2 0x32813261)) = box209_gram84_run8 := by decide +kernel

private theorem box209_gram84_run : box209_gram82_right.bind (run (encodedSigns sides) 10 0x3281326121303120328621868163638186316310) = box209_gram84_run8 :=
  run_from_eq (encodedSigns sides) 8 2 0x3281326121303120328621868163638186316310 box209_gram84_run0_eq (box209_gram84_run8_eq)

def box209_gram84 : Tree 12 := .close 10 0x3281326121303120328621868163638186316310
private theorem box209_gram84_checked : box209_gram84.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram82_right = true :=
  Tree.checkToFrom_close_eq box209_gram84_run (by decide +kernel)

def box209_gram82 : Tree 12 := .split 17 0xa79373107154754073a432814031759043a6a79390838053506164516583a9534351 1 3 (102329607182300) box209_gram83 box209_gram84
private theorem box209_gram82_checked : box209_gram82.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram78_right = true :=
  Tree.checkToFrom_split_eq box209_gram82_run box209_gram82_left_eq box209_gram82_right_eq box209_gram83_checked box209_gram84_checked

def box209_gram78 : Tree 12 := .split 11 0x638181636531603163108095a9856381602121307310 3 5 (-81678725266661) box209_gram79 box209_gram82
private theorem box209_gram78_checked : box209_gram78.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram72_right = true :=
  Tree.checkToFrom_split_eq box209_gram78_run box209_gram78_left_eq box209_gram78_right_eq box209_gram79_checked box209_gram82_checked

def box209_gram72 : Tree 12 := .split 1 0x9853 1 3 (91628862579621) box209_gram73 box209_gram78
theorem box209_gram72_checked : box209_gram72.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram64_right = true :=
  Tree.checkToFrom_split_eq box209_gram72_run box209_gram72_left_eq box209_gram72_right_eq box209_gram73_checked box209_gram78_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
