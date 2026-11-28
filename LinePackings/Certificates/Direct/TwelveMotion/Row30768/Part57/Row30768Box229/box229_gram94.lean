module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box229.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box229.Bounds

/-! # Motion replay on coherence interval 229
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box229_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram82_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box229_gram94_run0 : Option (Grid 12) := box229_gram94_run0Rows.map Grid.ofRows
private theorem box229_gram94_run0_eq : (box229_gram82_right.bind (run (encodedSigns sides) 1 0x9853)) = box229_gram94_run0 := by decide +kernel

private theorem box229_gram94_run : box229_gram82_right.bind (run (encodedSigns sides) 1 0x9853) = box229_gram94_run0 :=
  box229_gram94_run0_eq

private def box229_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram94_run0 0 0 1 3 (92037898117320) false).map Grid.toRows)
private def box229_gram94_left : Option (Grid 12) := box229_gram94_leftRows.map Grid.ofRows
private theorem box229_gram94_left_eq : splitChild? (encodedSigns sides) box229_gram94_run0 0 0 1 3 (92037898117320) false = box229_gram94_left := by decide +kernel

private def box229_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram94_run0 0 0 1 3 (92037898117320) true).map Grid.toRows)
private def box229_gram94_right : Option (Grid 12) := box229_gram94_rightRows.map Grid.ofRows
private theorem box229_gram94_right_eq : splitChild? (encodedSigns sides) box229_gram94_run0 0 0 1 3 (92037898117320) true = box229_gram94_right := by decide +kernel

private def box229_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310))).map Grid.toRows)
private def box229_gram95_run0 : Option (Grid 12) := box229_gram95_run0Rows.map Grid.ofRows
private theorem box229_gram95_run0_eq : (box229_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310)) = box229_gram95_run0 := by decide +kernel

private theorem box229_gram95_run : box229_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310) = box229_gram95_run0 :=
  box229_gram95_run0_eq

private def box229_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram95_run0 0 0 3 5 (-81865554885515) false).map Grid.toRows)
private def box229_gram95_left : Option (Grid 12) := box229_gram95_leftRows.map Grid.ofRows
private theorem box229_gram95_left_eq : splitChild? (encodedSigns sides) box229_gram95_run0 0 0 3 5 (-81865554885515) false = box229_gram95_left := by decide +kernel

private def box229_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram95_run0 0 0 3 5 (-81865554885515) true).map Grid.toRows)
private def box229_gram95_right : Option (Grid 12) := box229_gram95_rightRows.map Grid.ofRows
private theorem box229_gram95_right_eq : splitChild? (encodedSigns sides) box229_gram95_run0 0 0 3 5 (-81865554885515) true = box229_gram95_right := by decide +kernel

private def box229_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram95_left.bind (run (encodedSigns sides) 19 0x43a6643143a6643143a6643143a66381a7508195915375909183908398538153a05380535031))).map Grid.toRows)
private def box229_gram96_run0 : Option (Grid 12) := box229_gram96_run0Rows.map Grid.ofRows
private theorem box229_gram96_run0_eq : (box229_gram95_left.bind (run (encodedSigns sides) 19 0x43a6643143a6643143a6643143a66381a7508195915375909183908398538153a05380535031)) = box229_gram96_run0 := by decide +kernel

private theorem box229_gram96_run : box229_gram95_left.bind (run (encodedSigns sides) 19 0x43a6643143a6643143a6643143a66381a7508195915375909183908398538153a05380535031) = box229_gram96_run0 :=
  box229_gram96_run0_eq

private def box229_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram96_run0 0 0 1 3 (81492069325334) false).map Grid.toRows)
private def box229_gram96_left : Option (Grid 12) := box229_gram96_leftRows.map Grid.ofRows
private theorem box229_gram96_left_eq : splitChild? (encodedSigns sides) box229_gram96_run0 0 0 1 3 (81492069325334) false = box229_gram96_left := by decide +kernel

private def box229_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram96_run0 0 0 1 3 (81492069325334) true).map Grid.toRows)
private def box229_gram96_right : Option (Grid 12) := box229_gram96_rightRows.map Grid.ofRows
private theorem box229_gram96_right_eq : splitChild? (encodedSigns sides) box229_gram96_run0 0 0 1 3 (81492069325334) true = box229_gram96_right := by decide +kernel

private def box229_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram96_left.bind (run (encodedSigns sides) 32 0xa073a743a0437082437173418731403131707130731043a6819573a4a074715491734073708287317531643175407130731043a6819573a463a471549173805371437082504187317531643140317540731043a6819573a463a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310))).map Grid.toRows)
private def box229_gram97_run0 : Option (Grid 12) := box229_gram97_run0Rows.map Grid.ofRows
private theorem box229_gram97_run0_eq : (box229_gram96_left.bind (run (encodedSigns sides) 32 0xa073a743a0437082437173418731403131707130731043a6819573a4a074715491734073708287317531643175407130731043a6819573a463a471549173805371437082504187317531643140317540731043a6819573a463a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310)) = box229_gram97_run0 := by decide +kernel

private def box229_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram97_run0.bind (run (encodedSigns sides) 32 0xa073a743a0437082437173418731403131707130731043a6819573a4a074715491734073708287317531643175407130731043a6819573a463a471549173805371437082504187317531643140317540731043a6819573a4))).map Grid.toRows)
private def box229_gram97_run32 : Option (Grid 12) := box229_gram97_run32Rows.map Grid.ofRows
private theorem box229_gram97_run32_eq : (box229_gram97_run0.bind (run (encodedSigns sides) 32 0xa073a743a0437082437173418731403131707130731043a6819573a4a074715491734073708287317531643175407130731043a6819573a463a471549173805371437082504187317531643140317540731043a6819573a4)) = box229_gram97_run32 := by decide +kernel

private def box229_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram97_run32.bind (run (encodedSigns sides) 12 0xa073a743a0437082437173418731403131707130731043a6))).map Grid.toRows)
private def box229_gram97_run64 : Option (Grid 12) := box229_gram97_run64Rows.map Grid.ofRows
private theorem box229_gram97_run64_eq : (box229_gram97_run32.bind (run (encodedSigns sides) 12 0xa073a743a0437082437173418731403131707130731043a6)) = box229_gram97_run64 := by decide +kernel

private theorem box229_gram97_run : box229_gram96_left.bind (run (encodedSigns sides) 76 0xa073a743a0437082437173418731403131707130731043a6819573a4a074715491734073708287317531643175407130731043a6819573a463a471549173805371437082504187317531643140317540731043a6819573a463a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310) = box229_gram97_run64 :=
  run_from_eq (encodedSigns sides) 32 44 0xa073a743a0437082437173418731403131707130731043a6819573a4a074715491734073708287317531643175407130731043a6819573a463a471549173805371437082504187317531643140317540731043a6819573a463a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310 box229_gram97_run0_eq (run_from_eq (encodedSigns sides) 32 12 0xa073a743a0437082437173418731403131707130731043a6819573a4a074715491734073708287317531643175407130731043a6819573a463a471549173805371437082504187317531643140317540731043a6819573a4 box229_gram97_run32_eq (box229_gram97_run64_eq))

def box229_gram97 : Tree 12 := .close 76 0xa073a743a0437082437173418731403131707130731043a6819573a4a074715491734073708287317531643175407130731043a6819573a463a471549173805371437082504187317531643140317540731043a6819573a463a4715491738053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310
private theorem box229_gram97_checked : box229_gram97.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram96_left = true :=
  Tree.checkToFrom_close_eq box229_gram97_run (by decide +kernel)

private def box229_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram96_right.bind (run (encodedSigns sides) 32 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759094507540731073a4a5747154a7938793708275907540731071548793a95370824031759075407310a5747154a7938793a953708275907540731043a673a4a574715487937062a73176316431403175907540731043a673a47154a143706276316431403175907540731043a673a4715470828731643140317590754043a673a47154706276316431603140317590a750731043a671547082638187316431759073a490838153805363814351a7315031a13073106310))).map Grid.toRows)
private def box229_gram98_run0 : Option (Grid 12) := box229_gram98_run0Rows.map Grid.ofRows
private theorem box229_gram98_run0_eq : (box229_gram96_right.bind (run (encodedSigns sides) 32 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759094507540731073a4a5747154a7938793708275907540731071548793a95370824031759075407310a5747154a7938793a953708275907540731043a673a4a574715487937062a73176316431403175907540731043a673a47154a143706276316431403175907540731043a673a4715470828731643140317590754043a673a47154706276316431603140317590a750731043a671547082638187316431759073a490838153805363814351a7315031a13073106310)) = box229_gram98_run0 := by decide +kernel

private def box229_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram98_run0.bind (run (encodedSigns sides) 32 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759094507540731073a4a5747154a7938793708275907540731071548793a95370824031759075407310a5747154a7938793a953708275907540731043a673a4a574715487937062a73176316431403175907540731043a673a47154a143706276316431403175907540731043a673a47154708287316431))).map Grid.toRows)
private def box229_gram98_run32 : Option (Grid 12) := box229_gram98_run32Rows.map Grid.ofRows
private theorem box229_gram98_run32_eq : (box229_gram98_run0.bind (run (encodedSigns sides) 32 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759094507540731073a4a5747154a7938793708275907540731071548793a95370824031759075407310a5747154a7938793a953708275907540731043a673a4a574715487937062a73176316431403175907540731043a673a47154a143706276316431403175907540731043a673a47154708287316431)) = box229_gram98_run32 := by decide +kernel

private def box229_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram98_run32.bind (run (encodedSigns sides) 32 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759094507540731073a4a5747154a7938793708275907540731071548793a95370824031759075407310a5747154a7938793a95370827590))).map Grid.toRows)
private def box229_gram98_run64 : Option (Grid 12) := box229_gram98_run64Rows.map Grid.ofRows
private theorem box229_gram98_run64_eq : (box229_gram98_run32.bind (run (encodedSigns sides) 32 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759094507540731073a4a5747154a7938793708275907540731071548793a95370824031759075407310a5747154a7938793a95370827590)) = box229_gram98_run64 := by decide +kernel

private def box229_gram98_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram98_run64.bind (run (encodedSigns sides) 24 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154))).map Grid.toRows)
private def box229_gram98_run96 : Option (Grid 12) := box229_gram98_run96Rows.map Grid.ofRows
private theorem box229_gram98_run96_eq : (box229_gram98_run64.bind (run (encodedSigns sides) 24 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154)) = box229_gram98_run96 := by decide +kernel

private theorem box229_gram98_run : box229_gram96_right.bind (run (encodedSigns sides) 120 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759094507540731073a4a5747154a7938793708275907540731071548793a95370824031759075407310a5747154a7938793a953708275907540731043a673a4a574715487937062a73176316431403175907540731043a673a47154a143706276316431403175907540731043a673a4715470828731643140317590754043a673a47154706276316431603140317590a750731043a671547082638187316431759073a490838153805363814351a7315031a13073106310) = box229_gram98_run96 :=
  run_from_eq (encodedSigns sides) 32 88 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759094507540731073a4a5747154a7938793708275907540731071548793a95370824031759075407310a5747154a7938793a953708275907540731043a673a4a574715487937062a73176316431403175907540731043a673a47154a143706276316431403175907540731043a673a4715470828731643140317590754043a673a47154706276316431603140317590a750731043a671547082638187316431759073a490838153805363814351a7315031a13073106310 box229_gram98_run0_eq (run_from_eq (encodedSigns sides) 32 56 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759094507540731073a4a5747154a7938793708275907540731071548793a95370824031759075407310a5747154a7938793a953708275907540731043a673a4a574715487937062a73176316431403175907540731043a673a47154a143706276316431403175907540731043a673a47154708287316431 box229_gram98_run32_eq (run_from_eq (encodedSigns sides) 32 24 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759094507540731073a4a5747154a7938793708275907540731071548793a95370824031759075407310a5747154a7938793a95370827590 box229_gram98_run64_eq (box229_gram98_run96_eq)))

private def box229_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram98_run96 0 0 3 5 (-87175817837526) false).map Grid.toRows)
private def box229_gram98_left : Option (Grid 12) := box229_gram98_leftRows.map Grid.ofRows
private theorem box229_gram98_left_eq : splitChild? (encodedSigns sides) box229_gram98_run96 0 0 3 5 (-87175817837526) false = box229_gram98_left := by decide +kernel

private def box229_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram98_run96 0 0 3 5 (-87175817837526) true).map Grid.toRows)
private def box229_gram98_right : Option (Grid 12) := box229_gram98_rightRows.map Grid.ofRows
private theorem box229_gram98_right_eq : splitChild? (encodedSigns sides) box229_gram98_run96 0 0 3 5 (-87175817837526) true = box229_gram98_right := by decide +kernel

private def box229_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram98_left.bind (run (encodedSigns sides) 12 0x63b9b3a9a9b796b796b497a39683a9539853867276317310))).map Grid.toRows)
private def box229_gram99_run0 : Option (Grid 12) := box229_gram99_run0Rows.map Grid.ofRows
private theorem box229_gram99_run0_eq : (box229_gram98_left.bind (run (encodedSigns sides) 12 0x63b9b3a9a9b796b796b497a39683a9539853867276317310)) = box229_gram99_run0 := by decide +kernel

private theorem box229_gram99_run : box229_gram98_left.bind (run (encodedSigns sides) 12 0x63b9b3a9a9b796b796b497a39683a9539853867276317310) = box229_gram99_run0 :=
  box229_gram99_run0_eq

def box229_gram99 : Tree 12 := .close 12 0x63b9b3a9a9b796b796b497a39683a9539853867276317310
private theorem box229_gram99_checked : box229_gram99.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram98_left = true :=
  Tree.checkToFrom_close_eq box229_gram99_run (by decide +kernel)

private def box229_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram98_right.bind (run (encodedSigns sides) 6 0x40a9a9b797a3a793a9537310))).map Grid.toRows)
private def box229_gram100_run0 : Option (Grid 12) := box229_gram100_run0Rows.map Grid.ofRows
private theorem box229_gram100_run0_eq : (box229_gram98_right.bind (run (encodedSigns sides) 6 0x40a9a9b797a3a793a9537310)) = box229_gram100_run0 := by decide +kernel

private theorem box229_gram100_run : box229_gram98_right.bind (run (encodedSigns sides) 6 0x40a9a9b797a3a793a9537310) = box229_gram100_run0 :=
  box229_gram100_run0_eq

def box229_gram100 : Tree 12 := .close 6 0x40a9a9b797a3a793a9537310
private theorem box229_gram100_checked : box229_gram100.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram98_right = true :=
  Tree.checkToFrom_close_eq box229_gram100_run (by decide +kernel)

def box229_gram98 : Tree 12 := .split 120 0x73bab3a9b4a7a574b3647154a793a9537082759075407310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759094507540731073a4a5747154a7938793708275907540731071548793a95370824031759075407310a5747154a7938793a953708275907540731043a673a4a574715487937062a73176316431403175907540731043a673a47154a143706276316431403175907540731043a673a4715470828731643140317590754043a673a47154706276316431603140317590a750731043a671547082638187316431759073a490838153805363814351a7315031a13073106310 3 5 (-87175817837526) box229_gram99 box229_gram100
private theorem box229_gram98_checked : box229_gram98.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram96_right = true :=
  Tree.checkToFrom_split_eq box229_gram98_run box229_gram98_left_eq box229_gram98_right_eq box229_gram99_checked box229_gram100_checked

def box229_gram96 : Tree 12 := .split 19 0x43a6643143a6643143a6643143a66381a7508195915375909183908398538153a05380535031 1 3 (81492069325334) box229_gram97 box229_gram98
private theorem box229_gram96_checked : box229_gram96.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram95_left = true :=
  Tree.checkToFrom_split_eq box229_gram96_run box229_gram96_left_eq box229_gram96_right_eq box229_gram97_checked box229_gram98_checked

private def box229_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram95_right.bind (run (encodedSigns sides) 32 0x43a6819573a47154917363817531643143a6819573a47394715491737531643143a673a4715463819451a731643143a67531643143a6819573a4643143a691536381a7316431759073a4a79473949183908398538153805343515031))).map Grid.toRows)
private def box229_gram101_run0 : Option (Grid 12) := box229_gram101_run0Rows.map Grid.ofRows
private theorem box229_gram101_run0_eq : (box229_gram95_right.bind (run (encodedSigns sides) 32 0x43a6819573a47154917363817531643143a6819573a47394715491737531643143a673a4715463819451a731643143a67531643143a6819573a4643143a691536381a7316431759073a4a79473949183908398538153805343515031)) = box229_gram101_run0 := by decide +kernel

private def box229_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram101_run0.bind (run (encodedSigns sides) 14 0x43a6819573a47154917363817531643143a6819573a4739471549173))).map Grid.toRows)
private def box229_gram101_run32 : Option (Grid 12) := box229_gram101_run32Rows.map Grid.ofRows
private theorem box229_gram101_run32_eq : (box229_gram101_run0.bind (run (encodedSigns sides) 14 0x43a6819573a47154917363817531643143a6819573a4739471549173)) = box229_gram101_run32 := by decide +kernel

private theorem box229_gram101_run : box229_gram95_right.bind (run (encodedSigns sides) 46 0x43a6819573a47154917363817531643143a6819573a47394715491737531643143a673a4715463819451a731643143a67531643143a6819573a4643143a691536381a7316431759073a4a79473949183908398538153805343515031) = box229_gram101_run32 :=
  run_from_eq (encodedSigns sides) 32 14 0x43a6819573a47154917363817531643143a6819573a47394715491737531643143a673a4715463819451a731643143a67531643143a6819573a4643143a691536381a7316431759073a4a79473949183908398538153805343515031 box229_gram101_run0_eq (box229_gram101_run32_eq)

private def box229_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram101_run32 0 0 1 3 (81492069325334) false).map Grid.toRows)
private def box229_gram101_left : Option (Grid 12) := box229_gram101_leftRows.map Grid.ofRows
private theorem box229_gram101_left_eq : splitChild? (encodedSigns sides) box229_gram101_run32 0 0 1 3 (81492069325334) false = box229_gram101_left := by decide +kernel

private def box229_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram101_run32 0 0 1 3 (81492069325334) true).map Grid.toRows)
private def box229_gram101_right : Option (Grid 12) := box229_gram101_rightRows.map Grid.ofRows
private theorem box229_gram101_right_eq : splitChild? (encodedSigns sides) box229_gram101_run32 0 0 1 3 (81492069325334) true = box229_gram101_right := by decide +kernel

private def box229_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram101_left.bind (run (encodedSigns sides) 29 0xa0744073a053a54370825341504187314031731043a6819573a4715491a3a163a95391538053a543a14370824351873175316431803150316310))).map Grid.toRows)
private def box229_gram102_run0 : Option (Grid 12) := box229_gram102_run0Rows.map Grid.ofRows
private theorem box229_gram102_run0_eq : (box229_gram101_left.bind (run (encodedSigns sides) 29 0xa0744073a053a54370825341504187314031731043a6819573a4715491a3a163a95391538053a543a14370824351873175316431803150316310)) = box229_gram102_run0 := by decide +kernel

private theorem box229_gram102_run : box229_gram101_left.bind (run (encodedSigns sides) 29 0xa0744073a053a54370825341504187314031731043a6819573a4715491a3a163a95391538053a543a14370824351873175316431803150316310) = box229_gram102_run0 :=
  box229_gram102_run0_eq

def box229_gram102 : Tree 12 := .close 29 0xa0744073a053a54370825341504187314031731043a6819573a4715491a3a163a95391538053a543a14370824351873175316431803150316310
private theorem box229_gram102_checked : box229_gram102.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram101_left = true :=
  Tree.checkToFrom_close_eq box229_gram102_run (by decide +kernel)

private def box229_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram101_right.bind (run (encodedSigns sides) 20 0xa470a7307310a074a043708287314031731043a673a4815380537062435176316431603150316310))).map Grid.toRows)
private def box229_gram103_run0 : Option (Grid 12) := box229_gram103_run0Rows.map Grid.ofRows
private theorem box229_gram103_run0_eq : (box229_gram101_right.bind (run (encodedSigns sides) 20 0xa470a7307310a074a043708287314031731043a673a4815380537062435176316431603150316310)) = box229_gram103_run0 := by decide +kernel

private theorem box229_gram103_run : box229_gram101_right.bind (run (encodedSigns sides) 20 0xa470a7307310a074a043708287314031731043a673a4815380537062435176316431603150316310) = box229_gram103_run0 :=
  box229_gram103_run0_eq

def box229_gram103 : Tree 12 := .close 20 0xa470a7307310a074a043708287314031731043a673a4815380537062435176316431603150316310
private theorem box229_gram103_checked : box229_gram103.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram101_right = true :=
  Tree.checkToFrom_close_eq box229_gram103_run (by decide +kernel)

def box229_gram101 : Tree 12 := .split 46 0x43a6819573a47154917363817531643143a6819573a47394715491737531643143a673a4715463819451a731643143a67531643143a6819573a4643143a691536381a7316431759073a4a79473949183908398538153805343515031 1 3 (81492069325334) box229_gram102 box229_gram103
private theorem box229_gram101_checked : box229_gram101.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram95_right = true :=
  Tree.checkToFrom_split_eq box229_gram101_run box229_gram101_left_eq box229_gram101_right_eq box229_gram102_checked box229_gram103_checked

def box229_gram95 : Tree 12 := .split 8 0x6310a985608380538095435150316310 3 5 (-81865554885515) box229_gram96 box229_gram101
private theorem box229_gram95_checked : box229_gram95.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram94_left = true :=
  Tree.checkToFrom_split_eq box229_gram95_run box229_gram95_left_eq box229_gram95_right_eq box229_gram96_checked box229_gram101_checked

private def box229_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram94_right.bind (run (encodedSigns sides) 11 0x638165a88163a863603163108095a985602121307310))).map Grid.toRows)
private def box229_gram104_run0 : Option (Grid 12) := box229_gram104_run0Rows.map Grid.ofRows
private theorem box229_gram104_run0_eq : (box229_gram94_right.bind (run (encodedSigns sides) 11 0x638165a88163a863603163108095a985602121307310)) = box229_gram104_run0 := by decide +kernel

private theorem box229_gram104_run : box229_gram94_right.bind (run (encodedSigns sides) 11 0x638165a88163a863603163108095a985602121307310) = box229_gram104_run0 :=
  box229_gram104_run0_eq

private def box229_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram104_run0 0 0 3 5 (-81865554885515) false).map Grid.toRows)
private def box229_gram104_left : Option (Grid 12) := box229_gram104_leftRows.map Grid.ofRows
private theorem box229_gram104_left_eq : splitChild? (encodedSigns sides) box229_gram104_run0 0 0 3 5 (-81865554885515) false = box229_gram104_left := by decide +kernel

private def box229_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram104_run0 0 0 3 5 (-81865554885515) true).map Grid.toRows)
private def box229_gram104_right : Option (Grid 12) := box229_gram104_rightRows.map Grid.ofRows
private theorem box229_gram104_right_eq : splitChild? (encodedSigns sides) box229_gram104_run0 0 0 3 5 (-81865554885515) true = box229_gram104_right := by decide +kernel

private def box229_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram104_left.bind (run (encodedSigns sides) 28 0x7310715421637540409773a440317590945043a6b89350616451a731403165a8b3a5a89390836083a9539853a15380533281506143516531))).map Grid.toRows)
private def box229_gram105_run0 : Option (Grid 12) := box229_gram105_run0Rows.map Grid.ofRows
private theorem box229_gram105_run0_eq : (box229_gram104_left.bind (run (encodedSigns sides) 28 0x7310715421637540409773a440317590945043a6b89350616451a731403165a8b3a5a89390836083a9539853a15380533281506143516531)) = box229_gram105_run0 := by decide +kernel

private theorem box229_gram105_run : box229_gram104_left.bind (run (encodedSigns sides) 28 0x7310715421637540409773a440317590945043a6b89350616451a731403165a8b3a5a89390836083a9539853a15380533281506143516531) = box229_gram105_run0 :=
  box229_gram105_run0_eq

private def box229_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram105_run0 0 0 1 3 (102583726909305) false).map Grid.toRows)
private def box229_gram105_left : Option (Grid 12) := box229_gram105_leftRows.map Grid.ofRows
private theorem box229_gram105_left_eq : splitChild? (encodedSigns sides) box229_gram105_run0 0 0 1 3 (102583726909305) false = box229_gram105_left := by decide +kernel

private def box229_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram105_run0 0 0 1 3 (102583726909305) true).map Grid.toRows)
private def box229_gram105_right : Option (Grid 12) := box229_gram105_rightRows.map Grid.ofRows
private theorem box229_gram105_right_eq : splitChild? (encodedSigns sides) box229_gram105_run0 0 0 1 3 (102583726909305) true = box229_gram105_right := by decide +kernel

private def box229_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram105_left.bind (run (encodedSigns sides) 32 0xb3a7b397b3a573a5a57497a375a3a793a953b371b59075907310b08673a5a5747154a793a953b0627062b891b871b27176318721759091707540213073104097b18673a5a57471547062b89187913281a7317631603175909450754073104097b18673a5a564b2647154216380537062b891328150616451763142317590a750945075402130731032104097b1967154968365832163915370626381328150617631a03140317590945075403210a18673a4658391838163216376433281326150616451435186316531403121306310))).map Grid.toRows)
private def box229_gram106_run0 : Option (Grid 12) := box229_gram106_run0Rows.map Grid.ofRows
private theorem box229_gram106_run0_eq : (box229_gram105_left.bind (run (encodedSigns sides) 32 0xb3a7b397b3a573a5a57497a375a3a793a953b371b59075907310b08673a5a5747154a793a953b0627062b891b871b27176318721759091707540213073104097b18673a5a57471547062b89187913281a7317631603175909450754073104097b18673a5a564b2647154216380537062b891328150616451763142317590a750945075402130731032104097b1967154968365832163915370626381328150617631a03140317590945075403210a18673a4658391838163216376433281326150616451435186316531403121306310)) = box229_gram106_run0 := by decide +kernel

private def box229_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram106_run0.bind (run (encodedSigns sides) 32 0xb3a7b397b3a573a5a57497a375a3a793a953b371b59075907310b08673a5a5747154a793a953b0627062b891b871b27176318721759091707540213073104097b18673a5a57471547062b89187913281a7317631603175909450754073104097b18673a5a564b2647154216380537062b891328150616451763142317590a750945075402130731032104097b1967154))).map Grid.toRows)
private def box229_gram106_run32 : Option (Grid 12) := box229_gram106_run32Rows.map Grid.ofRows
private theorem box229_gram106_run32_eq : (box229_gram106_run0.bind (run (encodedSigns sides) 32 0xb3a7b397b3a573a5a57497a375a3a793a953b371b59075907310b08673a5a5747154a793a953b0627062b891b871b27176318721759091707540213073104097b18673a5a57471547062b89187913281a7317631603175909450754073104097b18673a5a564b2647154216380537062b891328150616451763142317590a750945075402130731032104097b1967154)) = box229_gram106_run32 := by decide +kernel

private def box229_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram106_run32.bind (run (encodedSigns sides) 32 0xb3a7b397b3a573a5a57497a375a3a793a953b371b59075907310b08673a5a5747154a793a953b0627062b891b871b27176318721759091707540213073104097b18673a5a57471547062b89187913281))).map Grid.toRows)
private def box229_gram106_run64 : Option (Grid 12) := box229_gram106_run64Rows.map Grid.ofRows
private theorem box229_gram106_run64_eq : (box229_gram106_run32.bind (run (encodedSigns sides) 32 0xb3a7b397b3a573a5a57497a375a3a793a953b371b59075907310b08673a5a5747154a793a953b0627062b891b871b27176318721759091707540213073104097b18673a5a57471547062b89187913281)) = box229_gram106_run64 := by decide +kernel

private def box229_gram106_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram106_run64.bind (run (encodedSigns sides) 8 0xb3a7b397b3a573a5a57497a375a3a793))).map Grid.toRows)
private def box229_gram106_run96 : Option (Grid 12) := box229_gram106_run96Rows.map Grid.ofRows
private theorem box229_gram106_run96_eq : (box229_gram106_run64.bind (run (encodedSigns sides) 8 0xb3a7b397b3a573a5a57497a375a3a793)) = box229_gram106_run96 := by decide +kernel

private theorem box229_gram106_run : box229_gram105_left.bind (run (encodedSigns sides) 104 0xb3a7b397b3a573a5a57497a375a3a793a953b371b59075907310b08673a5a5747154a793a953b0627062b891b871b27176318721759091707540213073104097b18673a5a57471547062b89187913281a7317631603175909450754073104097b18673a5a564b2647154216380537062b891328150616451763142317590a750945075402130731032104097b1967154968365832163915370626381328150617631a03140317590945075403210a18673a4658391838163216376433281326150616451435186316531403121306310) = box229_gram106_run96 :=
  run_from_eq (encodedSigns sides) 32 72 0xb3a7b397b3a573a5a57497a375a3a793a953b371b59075907310b08673a5a5747154a793a953b0627062b891b871b27176318721759091707540213073104097b18673a5a57471547062b89187913281a7317631603175909450754073104097b18673a5a564b2647154216380537062b891328150616451763142317590a750945075402130731032104097b1967154968365832163915370626381328150617631a03140317590945075403210a18673a4658391838163216376433281326150616451435186316531403121306310 box229_gram106_run0_eq (run_from_eq (encodedSigns sides) 32 40 0xb3a7b397b3a573a5a57497a375a3a793a953b371b59075907310b08673a5a5747154a793a953b0627062b891b871b27176318721759091707540213073104097b18673a5a57471547062b89187913281a7317631603175909450754073104097b18673a5a564b2647154216380537062b891328150616451763142317590a750945075402130731032104097b1967154 box229_gram106_run32_eq (run_from_eq (encodedSigns sides) 32 8 0xb3a7b397b3a573a5a57497a375a3a793a953b371b59075907310b08673a5a5747154a793a953b0627062b891b871b27176318721759091707540213073104097b18673a5a57471547062b89187913281 box229_gram106_run64_eq (box229_gram106_run96_eq)))

def box229_gram106 : Tree 12 := .close 104 0xb3a7b397b3a573a5a57497a375a3a793a953b371b59075907310b08673a5a5747154a793a953b0627062b891b871b27176318721759091707540213073104097b18673a5a57471547062b89187913281a7317631603175909450754073104097b18673a5a564b2647154216380537062b891328150616451763142317590a750945075402130731032104097b1967154968365832163915370626381328150617631a03140317590945075403210a18673a4658391838163216376433281326150616451435186316531403121306310
private theorem box229_gram106_checked : box229_gram106.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram105_left = true :=
  Tree.checkToFrom_close_eq box229_gram106_run (by decide +kernel)

private def box229_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box229_gram107_run0 : Option (Grid 12) := box229_gram107_run0Rows.map Grid.ofRows
private theorem box229_gram107_run0_eq : (box229_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box229_gram107_run0 := by decide +kernel

private theorem box229_gram107_run : box229_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box229_gram107_run0 :=
  box229_gram107_run0_eq

def box229_gram107 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box229_gram107_checked : box229_gram107.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram105_right = true :=
  Tree.checkToFrom_close_eq box229_gram107_run (by decide +kernel)

def box229_gram105 : Tree 12 := .split 28 0x7310715421637540409773a440317590945043a6b89350616451a731403165a8b3a5a89390836083a9539853a15380533281506143516531 1 3 (102583726909305) box229_gram106 box229_gram107
private theorem box229_gram105_checked : box229_gram105.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram104_left = true :=
  Tree.checkToFrom_split_eq box229_gram105_run box229_gram105_left_eq box229_gram105_right_eq box229_gram106_checked box229_gram107_checked

private def box229_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram104_right.bind (run (encodedSigns sides) 2 0xa793a953))).map Grid.toRows)
private def box229_gram108_run0 : Option (Grid 12) := box229_gram108_run0Rows.map Grid.ofRows
private theorem box229_gram108_run0_eq : (box229_gram104_right.bind (run (encodedSigns sides) 2 0xa793a953)) = box229_gram108_run0 := by decide +kernel

private theorem box229_gram108_run : box229_gram104_right.bind (run (encodedSigns sides) 2 0xa793a953) = box229_gram108_run0 :=
  box229_gram108_run0_eq

private def box229_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram108_run0 0 0 1 3 (102583726909305) false).map Grid.toRows)
private def box229_gram108_left : Option (Grid 12) := box229_gram108_leftRows.map Grid.ofRows
private theorem box229_gram108_left_eq : splitChild? (encodedSigns sides) box229_gram108_run0 0 0 1 3 (102583726909305) false = box229_gram108_left := by decide +kernel

private def box229_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram108_run0 0 0 1 3 (102583726909305) true).map Grid.toRows)
private def box229_gram108_right : Option (Grid 12) := box229_gram108_rightRows.map Grid.ofRows
private theorem box229_gram108_right_eq : splitChild? (encodedSigns sides) box229_gram108_run0 0 0 1 3 (102583726909305) true = box229_gram108_right := by decide +kernel

private def box229_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram108_left.bind (run (encodedSigns sides) 16 0x73417130731073a47062763143a673a47643643143a673a46451435165316310))).map Grid.toRows)
private def box229_gram109_run0 : Option (Grid 12) := box229_gram109_run0Rows.map Grid.ofRows
private theorem box229_gram109_run0_eq : (box229_gram108_left.bind (run (encodedSigns sides) 16 0x73417130731073a47062763143a673a47643643143a673a46451435165316310)) = box229_gram109_run0 := by decide +kernel

private theorem box229_gram109_run : box229_gram108_left.bind (run (encodedSigns sides) 16 0x73417130731073a47062763143a673a47643643143a673a46451435165316310) = box229_gram109_run0 :=
  box229_gram109_run0_eq

def box229_gram109 : Tree 12 := .close 16 0x73417130731073a47062763143a673a47643643143a673a46451435165316310
private theorem box229_gram109_checked : box229_gram109.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram108_left = true :=
  Tree.checkToFrom_close_eq box229_gram109_run (by decide +kernel)

private def box229_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box229_gram110_run0 : Option (Grid 12) := box229_gram110_run0Rows.map Grid.ofRows
private theorem box229_gram110_run0_eq : (box229_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box229_gram110_run0 := by decide +kernel

private theorem box229_gram110_run : box229_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box229_gram110_run0 :=
  box229_gram110_run0_eq

def box229_gram110 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box229_gram110_checked : box229_gram110.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram108_right = true :=
  Tree.checkToFrom_close_eq box229_gram110_run (by decide +kernel)

def box229_gram108 : Tree 12 := .split 2 0xa793a953 1 3 (102583726909305) box229_gram109 box229_gram110
private theorem box229_gram108_checked : box229_gram108.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram104_right = true :=
  Tree.checkToFrom_split_eq box229_gram108_run box229_gram108_left_eq box229_gram108_right_eq box229_gram109_checked box229_gram110_checked

def box229_gram104 : Tree 12 := .split 11 0x638165a88163a863603163108095a985602121307310 3 5 (-81865554885515) box229_gram105 box229_gram108
private theorem box229_gram104_checked : box229_gram104.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram94_right = true :=
  Tree.checkToFrom_split_eq box229_gram104_run box229_gram104_left_eq box229_gram104_right_eq box229_gram105_checked box229_gram108_checked

def box229_gram94 : Tree 12 := .split 1 0x9853 1 3 (92037898117320) box229_gram95 box229_gram104
theorem box229_gram94_checked : box229_gram94.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram82_right = true :=
  Tree.checkToFrom_split_eq box229_gram94_run box229_gram94_left_eq box229_gram94_right_eq box229_gram95_checked box229_gram104_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
