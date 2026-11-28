module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box227.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box227.Bounds

/-! # Motion replay on coherence interval 227
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box227_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram80_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box227_gram92_run0 : Option (Grid 12) := box227_gram92_run0Rows.map Grid.ofRows
private theorem box227_gram92_run0_eq : (box227_gram80_right.bind (run (encodedSigns sides) 1 0x9853)) = box227_gram92_run0 := by decide +kernel

private theorem box227_gram92_run : box227_gram80_right.bind (run (encodedSigns sides) 1 0x9853) = box227_gram92_run0 :=
  box227_gram92_run0_eq

private def box227_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram92_run0 0 0 1 3 (91997268384130) false).map Grid.toRows)
private def box227_gram92_left : Option (Grid 12) := box227_gram92_leftRows.map Grid.ofRows
private theorem box227_gram92_left_eq : splitChild? (encodedSigns sides) box227_gram92_run0 0 0 1 3 (91997268384130) false = box227_gram92_left := by decide +kernel

private def box227_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram92_run0 0 0 1 3 (91997268384130) true).map Grid.toRows)
private def box227_gram92_right : Option (Grid 12) := box227_gram92_rightRows.map Grid.ofRows
private theorem box227_gram92_right_eq : splitChild? (encodedSigns sides) box227_gram92_run0 0 0 1 3 (91997268384130) true = box227_gram92_right := by decide +kernel

private def box227_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram92_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310))).map Grid.toRows)
private def box227_gram93_run0 : Option (Grid 12) := box227_gram93_run0Rows.map Grid.ofRows
private theorem box227_gram93_run0_eq : (box227_gram92_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310)) = box227_gram93_run0 := by decide +kernel

private theorem box227_gram93_run : box227_gram92_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310) = box227_gram93_run0 :=
  box227_gram93_run0_eq

private def box227_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram93_run0 0 0 3 5 (-81847112910005) false).map Grid.toRows)
private def box227_gram93_left : Option (Grid 12) := box227_gram93_leftRows.map Grid.ofRows
private theorem box227_gram93_left_eq : splitChild? (encodedSigns sides) box227_gram93_run0 0 0 3 5 (-81847112910005) false = box227_gram93_left := by decide +kernel

private def box227_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram93_run0 0 0 3 5 (-81847112910005) true).map Grid.toRows)
private def box227_gram93_right : Option (Grid 12) := box227_gram93_rightRows.map Grid.ofRows
private theorem box227_gram93_right_eq : splitChild? (encodedSigns sides) box227_gram93_run0 0 0 3 5 (-81847112910005) true = box227_gram93_right := by decide +kernel

private def box227_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram93_left.bind (run (encodedSigns sides) 18 0x43a6643143a6643143a663816431a75081959153638175909183908398538153a0535031))).map Grid.toRows)
private def box227_gram94_run0 : Option (Grid 12) := box227_gram94_run0Rows.map Grid.ofRows
private theorem box227_gram94_run0_eq : (box227_gram93_left.bind (run (encodedSigns sides) 18 0x43a6643143a6643143a663816431a75081959153638175909183908398538153a0535031)) = box227_gram94_run0 := by decide +kernel

private theorem box227_gram94_run : box227_gram93_left.bind (run (encodedSigns sides) 18 0x43a6643143a6643143a663816431a75081959153638175909183908398538153a0535031) = box227_gram94_run0 :=
  box227_gram94_run0_eq

private def box227_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram94_run0 0 0 1 3 (81435880670736) false).map Grid.toRows)
private def box227_gram94_left : Option (Grid 12) := box227_gram94_leftRows.map Grid.ofRows
private theorem box227_gram94_left_eq : splitChild? (encodedSigns sides) box227_gram94_run0 0 0 1 3 (81435880670736) false = box227_gram94_left := by decide +kernel

private def box227_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram94_run0 0 0 1 3 (81435880670736) true).map Grid.toRows)
private def box227_gram94_right : Option (Grid 12) := box227_gram94_rightRows.map Grid.ofRows
private theorem box227_gram94_right_eq : splitChild? (encodedSigns sides) box227_gram94_run0 0 0 1 3 (81435880670736) true = box227_gram94_right := by decide +kernel

private def box227_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram94_left.bind (run (encodedSigns sides) 32 0x107471547054407370827541734187317531403175407130731043a6819573a4715491734073805371437082504187317531643140317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a473949083915380534351643150316310))).map Grid.toRows)
private def box227_gram95_run0 : Option (Grid 12) := box227_gram95_run0Rows.map Grid.ofRows
private theorem box227_gram95_run0_eq : (box227_gram94_left.bind (run (encodedSigns sides) 32 0x107471547054407370827541734187317531403175407130731043a6819573a4715491734073805371437082504187317531643140317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a473949083915380534351643150316310)) = box227_gram95_run0 := by decide +kernel

private def box227_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram95_run0.bind (run (encodedSigns sides) 32 0x107471547054407370827541734187317531403175407130731043a6819573a4715491734073805371437082504187317531643140317540731043a6819573a463a47154))).map Grid.toRows)
private def box227_gram95_run32 : Option (Grid 12) := box227_gram95_run32Rows.map Grid.ofRows
private theorem box227_gram95_run32_eq : (box227_gram95_run0.bind (run (encodedSigns sides) 32 0x107471547054407370827541734187317531403175407130731043a6819573a4715491734073805371437082504187317531643140317540731043a6819573a463a47154)) = box227_gram95_run32 := by decide +kernel

private def box227_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram95_run32.bind (run (encodedSigns sides) 2 0x10747154))).map Grid.toRows)
private def box227_gram95_run64 : Option (Grid 12) := box227_gram95_run64Rows.map Grid.ofRows
private theorem box227_gram95_run64_eq : (box227_gram95_run32.bind (run (encodedSigns sides) 2 0x10747154)) = box227_gram95_run64 := by decide +kernel

private theorem box227_gram95_run : box227_gram94_left.bind (run (encodedSigns sides) 66 0x107471547054407370827541734187317531403175407130731043a6819573a4715491734073805371437082504187317531643140317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a473949083915380534351643150316310) = box227_gram95_run64 :=
  run_from_eq (encodedSigns sides) 32 34 0x107471547054407370827541734187317531403175407130731043a6819573a4715491734073805371437082504187317531643140317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a473949083915380534351643150316310 box227_gram95_run0_eq (run_from_eq (encodedSigns sides) 32 2 0x107471547054407370827541734187317531403175407130731043a6819573a4715491734073805371437082504187317531643140317540731043a6819573a463a47154 box227_gram95_run32_eq (box227_gram95_run64_eq))

def box227_gram95 : Tree 12 := .close 66 0x107471547054407370827541734187317531403175407130731043a6819573a4715491734073805371437082504187317531643140317540731043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a473949083915380534351643150316310
private theorem box227_gram95_checked : box227_gram95.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram94_left = true :=
  Tree.checkToFrom_close_eq box227_gram95_run (by decide +kernel)

private def box227_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram94_right.bind (run (encodedSigns sides) 32 0xa154a593a973a953a1539750731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a95370627631403175907540731043a673a4715470627631643175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759073a490838153805363814351a7315031a13073106310))).map Grid.toRows)
private def box227_gram96_run0 : Option (Grid 12) := box227_gram96_run0Rows.map Grid.ofRows
private theorem box227_gram96_run0_eq : (box227_gram94_right.bind (run (encodedSigns sides) 32 0xa154a593a973a953a1539750731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a95370627631403175907540731043a673a4715470627631643175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759073a490838153805363814351a7315031a13073106310)) = box227_gram96_run0 := by decide +kernel

private def box227_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram96_run0.bind (run (encodedSigns sides) 32 0xa154a593a973a953a1539750731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a95370627631403175907540731043a673a4715470627631643175907540731043a673a471547082873164314031))).map Grid.toRows)
private def box227_gram96_run32 : Option (Grid 12) := box227_gram96_run32Rows.map Grid.ofRows
private theorem box227_gram96_run32_eq : (box227_gram96_run0.bind (run (encodedSigns sides) 32 0xa154a593a973a953a1539750731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a95370627631403175907540731043a673a4715470627631643175907540731043a673a471547082873164314031)) = box227_gram96_run32 := by decide +kernel

private def box227_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram96_run32.bind (run (encodedSigns sides) 32 0xa154a593a973a953a1539750731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953))).map Grid.toRows)
private def box227_gram96_run64 : Option (Grid 12) := box227_gram96_run64Rows.map Grid.ofRows
private theorem box227_gram96_run64_eq : (box227_gram96_run32.bind (run (encodedSigns sides) 32 0xa154a593a973a953a1539750731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953)) = box227_gram96_run64 := by decide +kernel

private def box227_gram96_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram96_run64.bind (run (encodedSigns sides) 10 0xa154a593a973a953a1539750731073bab3a9a574))).map Grid.toRows)
private def box227_gram96_run96 : Option (Grid 12) := box227_gram96_run96Rows.map Grid.ofRows
private theorem box227_gram96_run96_eq : (box227_gram96_run64.bind (run (encodedSigns sides) 10 0xa154a593a973a953a1539750731073bab3a9a574)) = box227_gram96_run96 := by decide +kernel

private theorem box227_gram96_run : box227_gram94_right.bind (run (encodedSigns sides) 106 0xa154a593a973a953a1539750731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a95370627631403175907540731043a673a4715470627631643175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759073a490838153805363814351a7315031a13073106310) = box227_gram96_run96 :=
  run_from_eq (encodedSigns sides) 32 74 0xa154a593a973a953a1539750731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a95370627631403175907540731043a673a4715470627631643175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759073a490838153805363814351a7315031a13073106310 box227_gram96_run0_eq (run_from_eq (encodedSigns sides) 32 42 0xa154a593a973a953a1539750731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a95370627631403175907540731043a673a4715470627631643175907540731043a673a471547082873164314031 box227_gram96_run32_eq (run_from_eq (encodedSigns sides) 32 10 0xa154a593a973a953a1539750731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953 box227_gram96_run64_eq (box227_gram96_run96_eq)))

def box227_gram96 : Tree 12 := .close 106 0xa154a593a973a953a1539750731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a953708275907540731073a4a5747154a7938793a95370627631403175907540731043a673a4715470627631643175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759073a490838153805363814351a7315031a13073106310
private theorem box227_gram96_checked : box227_gram96.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram94_right = true :=
  Tree.checkToFrom_close_eq box227_gram96_run (by decide +kernel)

def box227_gram94 : Tree 12 := .split 18 0x43a6643143a6643143a663816431a75081959153638175909183908398538153a0535031 1 3 (81435880670736) box227_gram95 box227_gram96
private theorem box227_gram94_checked : box227_gram94.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram93_left = true :=
  Tree.checkToFrom_split_eq box227_gram94_run box227_gram94_left_eq box227_gram94_right_eq box227_gram95_checked box227_gram96_checked

private def box227_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram93_right.bind (run (encodedSigns sides) 22 0x43a6819573a471547531643143a673a4643143a69153638164317590a750918390838153a053805343515031))).map Grid.toRows)
private def box227_gram97_run0 : Option (Grid 12) := box227_gram97_run0Rows.map Grid.ofRows
private theorem box227_gram97_run0_eq : (box227_gram93_right.bind (run (encodedSigns sides) 22 0x43a6819573a471547531643143a673a4643143a69153638164317590a750918390838153a053805343515031)) = box227_gram97_run0 := by decide +kernel

private theorem box227_gram97_run : box227_gram93_right.bind (run (encodedSigns sides) 22 0x43a6819573a471547531643143a673a4643143a69153638164317590a750918390838153a053805343515031) = box227_gram97_run0 :=
  box227_gram97_run0_eq

private def box227_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram97_run0 0 0 1 3 (81435880670736) false).map Grid.toRows)
private def box227_gram97_left : Option (Grid 12) := box227_gram97_leftRows.map Grid.ofRows
private theorem box227_gram97_left_eq : splitChild? (encodedSigns sides) box227_gram97_run0 0 0 1 3 (81435880670736) false = box227_gram97_left := by decide +kernel

private def box227_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram97_run0 0 0 1 3 (81435880670736) true).map Grid.toRows)
private def box227_gram97_right : Option (Grid 12) := box227_gram97_rightRows.map Grid.ofRows
private theorem box227_gram97_right_eq : splitChild? (encodedSigns sides) box227_gram97_run0 0 0 1 3 (81435880670736) true = box227_gram97_right := by decide +kernel

private def box227_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram97_left.bind (run (encodedSigns sides) 25 0xa0744073a053a54370825341504187314031731043a6819573a4715491739153805370824351873175316431503173106310))).map Grid.toRows)
private def box227_gram98_run0 : Option (Grid 12) := box227_gram98_run0Rows.map Grid.ofRows
private theorem box227_gram98_run0_eq : (box227_gram97_left.bind (run (encodedSigns sides) 25 0xa0744073a053a54370825341504187314031731043a6819573a4715491739153805370824351873175316431503173106310)) = box227_gram98_run0 := by decide +kernel

private theorem box227_gram98_run : box227_gram97_left.bind (run (encodedSigns sides) 25 0xa0744073a053a54370825341504187314031731043a6819573a4715491739153805370824351873175316431503173106310) = box227_gram98_run0 :=
  box227_gram98_run0_eq

def box227_gram98 : Tree 12 := .close 25 0xa0744073a053a54370825341504187314031731043a6819573a4715491739153805370824351873175316431503173106310
private theorem box227_gram98_checked : box227_gram98.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram97_left = true :=
  Tree.checkToFrom_close_eq box227_gram98_run (by decide +kernel)

private def box227_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram97_right.bind (run (encodedSigns sides) 27 0x8730872073a470a4a074879340738053a0437082504187314031731043a673a471548153805370824351873175316431503173106310))).map Grid.toRows)
private def box227_gram99_run0 : Option (Grid 12) := box227_gram99_run0Rows.map Grid.ofRows
private theorem box227_gram99_run0_eq : (box227_gram97_right.bind (run (encodedSigns sides) 27 0x8730872073a470a4a074879340738053a0437082504187314031731043a673a471548153805370824351873175316431503173106310)) = box227_gram99_run0 := by decide +kernel

private theorem box227_gram99_run : box227_gram97_right.bind (run (encodedSigns sides) 27 0x8730872073a470a4a074879340738053a0437082504187314031731043a673a471548153805370824351873175316431503173106310) = box227_gram99_run0 :=
  box227_gram99_run0_eq

def box227_gram99 : Tree 12 := .close 27 0x8730872073a470a4a074879340738053a0437082504187314031731043a673a471548153805370824351873175316431503173106310
private theorem box227_gram99_checked : box227_gram99.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram97_right = true :=
  Tree.checkToFrom_close_eq box227_gram99_run (by decide +kernel)

def box227_gram97 : Tree 12 := .split 22 0x43a6819573a471547531643143a673a4643143a69153638164317590a750918390838153a053805343515031 1 3 (81435880670736) box227_gram98 box227_gram99
private theorem box227_gram97_checked : box227_gram97.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram93_right = true :=
  Tree.checkToFrom_split_eq box227_gram97_run box227_gram97_left_eq box227_gram97_right_eq box227_gram98_checked box227_gram99_checked

def box227_gram93 : Tree 12 := .split 8 0x6310a985608380538095435150316310 3 5 (-81847112910005) box227_gram94 box227_gram97
private theorem box227_gram93_checked : box227_gram93.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram92_left = true :=
  Tree.checkToFrom_split_eq box227_gram93_run box227_gram93_left_eq box227_gram93_right_eq box227_gram94_checked box227_gram97_checked

private def box227_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram92_right.bind (run (encodedSigns sides) 11 0x65a863816031a863816363108095a985602121307310))).map Grid.toRows)
private def box227_gram100_run0 : Option (Grid 12) := box227_gram100_run0Rows.map Grid.ofRows
private theorem box227_gram100_run0_eq : (box227_gram92_right.bind (run (encodedSigns sides) 11 0x65a863816031a863816363108095a985602121307310)) = box227_gram100_run0 := by decide +kernel

private theorem box227_gram100_run : box227_gram92_right.bind (run (encodedSigns sides) 11 0x65a863816031a863816363108095a985602121307310) = box227_gram100_run0 :=
  box227_gram100_run0_eq

private def box227_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram100_run0 0 0 3 5 (-81847112910005) false).map Grid.toRows)
private def box227_gram100_left : Option (Grid 12) := box227_gram100_leftRows.map Grid.ofRows
private theorem box227_gram100_left_eq : splitChild? (encodedSigns sides) box227_gram100_run0 0 0 3 5 (-81847112910005) false = box227_gram100_left := by decide +kernel

private def box227_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram100_run0 0 0 3 5 (-81847112910005) true).map Grid.toRows)
private def box227_gram100_right : Option (Grid 12) := box227_gram100_rightRows.map Grid.ofRows
private theorem box227_gram100_right_eq : splitChild? (encodedSigns sides) box227_gram100_run0 0 0 3 5 (-81847112910005) true = box227_gram100_right := by decide +kernel

private def box227_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram100_left.bind (run (encodedSigns sides) 22 0x731071547540409773a440317590945043a650616451403165a8a893a7939083a95398538053506143516531))).map Grid.toRows)
private def box227_gram101_run0 : Option (Grid 12) := box227_gram101_run0Rows.map Grid.ofRows
private theorem box227_gram101_run0_eq : (box227_gram100_left.bind (run (encodedSigns sides) 22 0x731071547540409773a440317590945043a650616451403165a8a893a7939083a95398538053506143516531)) = box227_gram101_run0 := by decide +kernel

private theorem box227_gram101_run : box227_gram100_left.bind (run (encodedSigns sides) 22 0x731071547540409773a440317590945043a650616451403165a8a893a7939083a95398538053506143516531) = box227_gram101_run0 :=
  box227_gram101_run0_eq

private def box227_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram101_run0 0 0 1 3 (102558656097524) false).map Grid.toRows)
private def box227_gram101_left : Option (Grid 12) := box227_gram101_leftRows.map Grid.ofRows
private theorem box227_gram101_left_eq : splitChild? (encodedSigns sides) box227_gram101_run0 0 0 1 3 (102558656097524) false = box227_gram101_left := by decide +kernel

private def box227_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram101_run0 0 0 1 3 (102558656097524) true).map Grid.toRows)
private def box227_gram101_right : Option (Grid 12) := box227_gram101_rightRows.map Grid.ofRows
private theorem box227_gram101_right_eq : splitChild? (encodedSigns sides) box227_gram101_run0 0 0 1 3 (102558656097524) true = box227_gram101_right := by decide +kernel

private def box227_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram101_left.bind (run (encodedSigns sides) 32 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793706250617631759075407310409773a571546583706276317590a750945075407310409771547062638150617631a0314031759094507540a18673a46583816376437062506164514351863176316531603140316310))).map Grid.toRows)
private def box227_gram102_run0 : Option (Grid 12) := box227_gram102_run0Rows.map Grid.ofRows
private theorem box227_gram102_run0_eq : (box227_gram101_left.bind (run (encodedSigns sides) 32 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793706250617631759075407310409773a571546583706276317590a750945075407310409771547062638150617631a0314031759094507540a18673a46583816376437062506164514351863176316531603140316310)) = box227_gram102_run0 := by decide +kernel

private def box227_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram102_run0.bind (run (encodedSigns sides) 32 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793706250617631759075407310409773a5715465837062))).map Grid.toRows)
private def box227_gram102_run32 : Option (Grid 12) := box227_gram102_run32Rows.map Grid.ofRows
private theorem box227_gram102_run32_eq : (box227_gram102_run0.bind (run (encodedSigns sides) 32 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793706250617631759075407310409773a5715465837062)) = box227_gram102_run32 := by decide +kernel

private theorem box227_gram102_run : box227_gram101_left.bind (run (encodedSigns sides) 64 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793706250617631759075407310409773a571546583706276317590a750945075407310409771547062638150617631a0314031759094507540a18673a46583816376437062506164514351863176316531603140316310) = box227_gram102_run32 :=
  run_from_eq (encodedSigns sides) 32 32 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793706250617631759075407310409773a571546583706276317590a750945075407310409771547062638150617631a0314031759094507540a18673a46583816376437062506164514351863176316531603140316310 box227_gram102_run0_eq (box227_gram102_run32_eq)

def box227_gram102 : Tree 12 := .close 64 0xa154a593a973a953731073a5a5747154a793a953706276317590975075407310409773a5a5747154a793706250617631759075407310409773a571546583706276317590a750945075407310409771547062638150617631a0314031759094507540a18673a46583816376437062506164514351863176316531603140316310
private theorem box227_gram102_checked : box227_gram102.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram101_left = true :=
  Tree.checkToFrom_close_eq box227_gram102_run (by decide +kernel)

private def box227_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram101_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box227_gram103_run0 : Option (Grid 12) := box227_gram103_run0Rows.map Grid.ofRows
private theorem box227_gram103_run0_eq : (box227_gram101_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box227_gram103_run0 := by decide +kernel

private theorem box227_gram103_run : box227_gram101_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box227_gram103_run0 :=
  box227_gram103_run0_eq

def box227_gram103 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box227_gram103_checked : box227_gram103.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram101_right = true :=
  Tree.checkToFrom_close_eq box227_gram103_run (by decide +kernel)

def box227_gram101 : Tree 12 := .split 22 0x731071547540409773a440317590945043a650616451403165a8a893a7939083a95398538053506143516531 1 3 (102558656097524) box227_gram102 box227_gram103
private theorem box227_gram101_checked : box227_gram101.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram100_left = true :=
  Tree.checkToFrom_split_eq box227_gram101_run box227_gram101_left_eq box227_gram101_right_eq box227_gram102_checked box227_gram103_checked

private def box227_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram100_right.bind (run (encodedSigns sides) 2 0xa75043a6))).map Grid.toRows)
private def box227_gram104_run0 : Option (Grid 12) := box227_gram104_run0Rows.map Grid.ofRows
private theorem box227_gram104_run0_eq : (box227_gram100_right.bind (run (encodedSigns sides) 2 0xa75043a6)) = box227_gram104_run0 := by decide +kernel

private theorem box227_gram104_run : box227_gram100_right.bind (run (encodedSigns sides) 2 0xa75043a6) = box227_gram104_run0 :=
  box227_gram104_run0_eq

private def box227_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram104_run0 0 0 1 3 (102558656097524) false).map Grid.toRows)
private def box227_gram104_left : Option (Grid 12) := box227_gram104_leftRows.map Grid.ofRows
private theorem box227_gram104_left_eq : splitChild? (encodedSigns sides) box227_gram104_run0 0 0 1 3 (102558656097524) false = box227_gram104_left := by decide +kernel

private def box227_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram104_run0 0 0 1 3 (102558656097524) true).map Grid.toRows)
private def box227_gram104_right : Option (Grid 12) := box227_gram104_rightRows.map Grid.ofRows
private theorem box227_gram104_right_eq : splitChild? (encodedSigns sides) box227_gram104_run0 0 0 1 3 (102558656097524) true = box227_gram104_right := by decide +kernel

private def box227_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram104_left.bind (run (encodedSigns sides) 21 0x73417130731073a471437062763143a673a476436431a75043a673a4a043645143516531503140316310))).map Grid.toRows)
private def box227_gram105_run0 : Option (Grid 12) := box227_gram105_run0Rows.map Grid.ofRows
private theorem box227_gram105_run0_eq : (box227_gram104_left.bind (run (encodedSigns sides) 21 0x73417130731073a471437062763143a673a476436431a75043a673a4a043645143516531503140316310)) = box227_gram105_run0 := by decide +kernel

private theorem box227_gram105_run : box227_gram104_left.bind (run (encodedSigns sides) 21 0x73417130731073a471437062763143a673a476436431a75043a673a4a043645143516531503140316310) = box227_gram105_run0 :=
  box227_gram105_run0_eq

def box227_gram105 : Tree 12 := .close 21 0x73417130731073a471437062763143a673a476436431a75043a673a4a043645143516531503140316310
private theorem box227_gram105_checked : box227_gram105.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram104_left = true :=
  Tree.checkToFrom_close_eq box227_gram105_run (by decide +kernel)

private def box227_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram104_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box227_gram106_run0 : Option (Grid 12) := box227_gram106_run0Rows.map Grid.ofRows
private theorem box227_gram106_run0_eq : (box227_gram104_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box227_gram106_run0 := by decide +kernel

private theorem box227_gram106_run : box227_gram104_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box227_gram106_run0 :=
  box227_gram106_run0_eq

def box227_gram106 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box227_gram106_checked : box227_gram106.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram104_right = true :=
  Tree.checkToFrom_close_eq box227_gram106_run (by decide +kernel)

def box227_gram104 : Tree 12 := .split 2 0xa75043a6 1 3 (102558656097524) box227_gram105 box227_gram106
private theorem box227_gram104_checked : box227_gram104.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram100_right = true :=
  Tree.checkToFrom_split_eq box227_gram104_run box227_gram104_left_eq box227_gram104_right_eq box227_gram105_checked box227_gram106_checked

def box227_gram100 : Tree 12 := .split 11 0x65a863816031a863816363108095a985602121307310 3 5 (-81847112910005) box227_gram101 box227_gram104
private theorem box227_gram100_checked : box227_gram100.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram92_right = true :=
  Tree.checkToFrom_split_eq box227_gram100_run box227_gram100_left_eq box227_gram100_right_eq box227_gram101_checked box227_gram104_checked

def box227_gram92 : Tree 12 := .split 1 0x9853 1 3 (91997268384130) box227_gram93 box227_gram100
theorem box227_gram92_checked : box227_gram92.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram80_right = true :=
  Tree.checkToFrom_split_eq box227_gram92_run box227_gram92_left_eq box227_gram92_right_eq box227_gram93_checked box227_gram100_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
