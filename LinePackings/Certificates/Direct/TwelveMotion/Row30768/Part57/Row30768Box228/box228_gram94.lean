module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.Bounds

/-! # Motion replay on coherence interval 228
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box228_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram82_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box228_gram94_run0 : Option (Grid 12) := box228_gram94_run0Rows.map Grid.ofRows
private theorem box228_gram94_run0_eq : (box228_gram82_right.bind (run (encodedSigns sides) 1 0x9853)) = box228_gram94_run0 := by decide +kernel

private theorem box228_gram94_run : box228_gram82_right.bind (run (encodedSigns sides) 1 0x9853) = box228_gram94_run0 :=
  box228_gram94_run0_eq

private def box228_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram94_run0 0 0 1 3 (92017590943915) false).map Grid.toRows)
private def box228_gram94_left : Option (Grid 12) := box228_gram94_leftRows.map Grid.ofRows
private theorem box228_gram94_left_eq : splitChild? (encodedSigns sides) box228_gram94_run0 0 0 1 3 (92017590943915) false = box228_gram94_left := by decide +kernel

private def box228_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram94_run0 0 0 1 3 (92017590943915) true).map Grid.toRows)
private def box228_gram94_right : Option (Grid 12) := box228_gram94_rightRows.map Grid.ofRows
private theorem box228_gram94_right_eq : splitChild? (encodedSigns sides) box228_gram94_run0 0 0 1 3 (92017590943915) true = box228_gram94_right := by decide +kernel

private def box228_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310))).map Grid.toRows)
private def box228_gram95_run0 : Option (Grid 12) := box228_gram95_run0Rows.map Grid.ofRows
private theorem box228_gram95_run0_eq : (box228_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310)) = box228_gram95_run0 := by decide +kernel

private theorem box228_gram95_run : box228_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310) = box228_gram95_run0 :=
  box228_gram95_run0_eq

private def box228_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram95_run0 0 0 3 5 (-81856340626474) false).map Grid.toRows)
private def box228_gram95_left : Option (Grid 12) := box228_gram95_leftRows.map Grid.ofRows
private theorem box228_gram95_left_eq : splitChild? (encodedSigns sides) box228_gram95_run0 0 0 3 5 (-81856340626474) false = box228_gram95_left := by decide +kernel

private def box228_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram95_run0 0 0 3 5 (-81856340626474) true).map Grid.toRows)
private def box228_gram95_right : Option (Grid 12) := box228_gram95_rightRows.map Grid.ofRows
private theorem box228_gram95_right_eq : splitChild? (encodedSigns sides) box228_gram95_run0 0 0 3 5 (-81856340626474) true = box228_gram95_right := by decide +kernel

private def box228_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram95_left.bind (run (encodedSigns sides) 8 0x43a66381a7949183a95398538153a053))).map Grid.toRows)
private def box228_gram96_run0 : Option (Grid 12) := box228_gram96_run0Rows.map Grid.ofRows
private theorem box228_gram96_run0_eq : (box228_gram95_left.bind (run (encodedSigns sides) 8 0x43a66381a7949183a95398538153a053)) = box228_gram96_run0 := by decide +kernel

private theorem box228_gram96_run : box228_gram95_left.bind (run (encodedSigns sides) 8 0x43a66381a7949183a95398538153a053) = box228_gram96_run0 :=
  box228_gram96_run0_eq

private def box228_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram96_run0 0 0 1 3 (81463980806150) false).map Grid.toRows)
private def box228_gram96_left : Option (Grid 12) := box228_gram96_leftRows.map Grid.ofRows
private theorem box228_gram96_left_eq : splitChild? (encodedSigns sides) box228_gram96_run0 0 0 1 3 (81463980806150) false = box228_gram96_left := by decide +kernel

private def box228_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram96_run0 0 0 1 3 (81463980806150) true).map Grid.toRows)
private def box228_gram96_right : Option (Grid 12) := box228_gram96_rightRows.map Grid.ofRows
private theorem box228_gram96_right_eq : splitChild? (encodedSigns sides) box228_gram96_run0 0 0 1 3 (81463980806150) true = box228_gram96_right := by decide +kernel

private def box228_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram96_left.bind (run (encodedSigns sides) 32 0x734131707130731043a673a4715470828731753164317540713043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471548053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310))).map Grid.toRows)
private def box228_gram97_run0 : Option (Grid 12) := box228_gram97_run0Rows.map Grid.ofRows
private theorem box228_gram97_run0_eq : (box228_gram96_left.bind (run (encodedSigns sides) 32 0x734131707130731043a673a4715470828731753164317540713043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471548053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310)) = box228_gram97_run0 := by decide +kernel

private def box228_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram97_run0.bind (run (encodedSigns sides) 29 0x734131707130731043a673a4715470828731753164317540713043a6819573a463a47154917380537082504187317531643140317540731043a6))).map Grid.toRows)
private def box228_gram97_run32 : Option (Grid 12) := box228_gram97_run32Rows.map Grid.ofRows
private theorem box228_gram97_run32_eq : (box228_gram97_run0.bind (run (encodedSigns sides) 29 0x734131707130731043a673a4715470828731753164317540713043a6819573a463a47154917380537082504187317531643140317540731043a6)) = box228_gram97_run32 := by decide +kernel

private theorem box228_gram97_run : box228_gram96_left.bind (run (encodedSigns sides) 61 0x734131707130731043a673a4715470828731753164317540713043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471548053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310) = box228_gram97_run32 :=
  run_from_eq (encodedSigns sides) 32 29 0x734131707130731043a673a4715470828731753164317540713043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471548053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310 box228_gram97_run0_eq (box228_gram97_run32_eq)

def box228_gram97 : Tree 12 := .close 61 0x734131707130731043a673a4715470828731753164317540713043a6819573a463a47154917380537082504187317531643140317540731043a673a463a471548053708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310
private theorem box228_gram97_checked : box228_gram97.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram96_left = true :=
  Tree.checkToFrom_close_eq box228_gram97_run (by decide +kernel)

private def box228_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram96_right.bind (run (encodedSigns sides) 32 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827540731073a4a5747154a7938793a9537082403175907540731043a673a4a5747154a793879370627631643175907540731043a673a47154706276316431403175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759073a490838153805363814351a7315031a13073106310))).map Grid.toRows)
private def box228_gram98_run0 : Option (Grid 12) := box228_gram98_run0Rows.map Grid.ofRows
private theorem box228_gram98_run0_eq : (box228_gram96_right.bind (run (encodedSigns sides) 32 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827540731073a4a5747154a7938793a9537082403175907540731043a673a4a5747154a793879370627631643175907540731043a673a47154706276316431403175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759073a490838153805363814351a7315031a13073106310)) = box228_gram98_run0 := by decide +kernel

private def box228_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram98_run0.bind (run (encodedSigns sides) 32 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827540731073a4a5747154a7938793a9537082403175907540731043a673a4a5747154a793879370627631643175907540731043a673a47154706276316431403175907540731043a673a471547082873164314031))).map Grid.toRows)
private def box228_gram98_run32 : Option (Grid 12) := box228_gram98_run32Rows.map Grid.ofRows
private theorem box228_gram98_run32_eq : (box228_gram98_run0.bind (run (encodedSigns sides) 32 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827540731073a4a5747154a7938793a9537082403175907540731043a673a4a5747154a793879370627631643175907540731043a673a47154706276316431403175907540731043a673a471547082873164314031)) = box228_gram98_run32 := by decide +kernel

private def box228_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram98_run32.bind (run (encodedSigns sides) 32 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827540731073a4a5747154a7938793a95370824031))).map Grid.toRows)
private def box228_gram98_run64 : Option (Grid 12) := box228_gram98_run64Rows.map Grid.ofRows
private theorem box228_gram98_run64_eq : (box228_gram98_run32.bind (run (encodedSigns sides) 32 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827540731073a4a5747154a7938793a95370824031)) = box228_gram98_run64 := by decide +kernel

private def box228_gram98_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram98_run64.bind (run (encodedSigns sides) 24 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154))).map Grid.toRows)
private def box228_gram98_run96 : Option (Grid 12) := box228_gram98_run96Rows.map Grid.ofRows
private theorem box228_gram98_run96_eq : (box228_gram98_run64.bind (run (encodedSigns sides) 24 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154)) = box228_gram98_run96 := by decide +kernel

private theorem box228_gram98_run : box228_gram96_right.bind (run (encodedSigns sides) 120 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827540731073a4a5747154a7938793a9537082403175907540731043a673a4a5747154a793879370627631643175907540731043a673a47154706276316431403175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759073a490838153805363814351a7315031a13073106310) = box228_gram98_run96 :=
  run_from_eq (encodedSigns sides) 32 88 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827540731073a4a5747154a7938793a9537082403175907540731043a673a4a5747154a793879370627631643175907540731043a673a47154706276316431403175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759073a490838153805363814351a7315031a13073106310 box228_gram98_run0_eq (run_from_eq (encodedSigns sides) 32 56 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827540731073a4a5747154a7938793a9537082403175907540731043a673a4a5747154a793879370627631643175907540731043a673a47154706276316431403175907540731043a673a471547082873164314031 box228_gram98_run32_eq (run_from_eq (encodedSigns sides) 32 24 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827540731073a4a5747154a7938793a95370824031 box228_gram98_run64_eq (box228_gram98_run96_eq)))

def box228_gram98 : Tree 12 := .close 120 0xb3a7b39773a5a57497a375a3a793a9537590731073bab3a9a574b364715475a3a793a953708275907310b4a7a5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827540731073a4a5747154a7938793a9537082403175907540731043a673a4a5747154a793879370627631643175907540731043a673a47154706276316431403175907540731043a673a4715470828731643140317590754043a673a471547062763164316031403175907540731043a6715470826381873164314031759073a490838153805363814351a7315031a13073106310
private theorem box228_gram98_checked : box228_gram98.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram96_right = true :=
  Tree.checkToFrom_close_eq box228_gram98_run (by decide +kernel)

def box228_gram96 : Tree 12 := .split 8 0x43a66381a7949183a95398538153a053 1 3 (81463980806150) box228_gram97 box228_gram98
private theorem box228_gram96_checked : box228_gram96.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram95_left = true :=
  Tree.checkToFrom_split_eq box228_gram96_run box228_gram96_left_eq box228_gram96_right_eq box228_gram97_checked box228_gram98_checked

private def box228_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram95_right.bind (run (encodedSigns sides) 32 0x43a6819573a4715491737082638187317531643143a6819573a47394643143a69451643143a69153638164317590a7509183908398538153a053805343515031))).map Grid.toRows)
private def box228_gram99_run0 : Option (Grid 12) := box228_gram99_run0Rows.map Grid.ofRows
private theorem box228_gram99_run0_eq : (box228_gram95_right.bind (run (encodedSigns sides) 32 0x43a6819573a4715491737082638187317531643143a6819573a47394643143a69451643143a69153638164317590a7509183908398538153a053805343515031)) = box228_gram99_run0 := by decide +kernel

private theorem box228_gram99_run : box228_gram95_right.bind (run (encodedSigns sides) 32 0x43a6819573a4715491737082638187317531643143a6819573a47394643143a69451643143a69153638164317590a7509183908398538153a053805343515031) = box228_gram99_run0 :=
  box228_gram99_run0_eq

private def box228_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram99_run0 0 0 1 3 (81463980806150) false).map Grid.toRows)
private def box228_gram99_left : Option (Grid 12) := box228_gram99_leftRows.map Grid.ofRows
private theorem box228_gram99_left_eq : splitChild? (encodedSigns sides) box228_gram99_run0 0 0 1 3 (81463980806150) false = box228_gram99_left := by decide +kernel

private def box228_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram99_run0 0 0 1 3 (81463980806150) true).map Grid.toRows)
private def box228_gram99_right : Option (Grid 12) := box228_gram99_rightRows.map Grid.ofRows
private theorem box228_gram99_right_eq : splitChild? (encodedSigns sides) box228_gram99_run0 0 0 1 3 (81463980806150) true = box228_gram99_right := by decide +kernel

private def box228_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram99_left.bind (run (encodedSigns sides) 24 0xa0744073a043708287314031731043a6819573a4715491a3a95391538053a543a1437082435187317531643150316310))).map Grid.toRows)
private def box228_gram100_run0 : Option (Grid 12) := box228_gram100_run0Rows.map Grid.ofRows
private theorem box228_gram100_run0_eq : (box228_gram99_left.bind (run (encodedSigns sides) 24 0xa0744073a043708287314031731043a6819573a4715491a3a95391538053a543a1437082435187317531643150316310)) = box228_gram100_run0 := by decide +kernel

private theorem box228_gram100_run : box228_gram99_left.bind (run (encodedSigns sides) 24 0xa0744073a043708287314031731043a6819573a4715491a3a95391538053a543a1437082435187317531643150316310) = box228_gram100_run0 :=
  box228_gram100_run0_eq

def box228_gram100 : Tree 12 := .close 24 0xa0744073a043708287314031731043a6819573a4715491a3a95391538053a543a1437082435187317531643150316310
private theorem box228_gram100_checked : box228_gram100.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram99_left = true :=
  Tree.checkToFrom_close_eq box228_gram100_run (by decide +kernel)

private def box228_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram99_right.bind (run (encodedSigns sides) 29 0x8730872073a470a4a074879340738053a0437082504187314031731043a6819573a4715491739153805370824351873175316431503173106310))).map Grid.toRows)
private def box228_gram101_run0 : Option (Grid 12) := box228_gram101_run0Rows.map Grid.ofRows
private theorem box228_gram101_run0_eq : (box228_gram99_right.bind (run (encodedSigns sides) 29 0x8730872073a470a4a074879340738053a0437082504187314031731043a6819573a4715491739153805370824351873175316431503173106310)) = box228_gram101_run0 := by decide +kernel

private theorem box228_gram101_run : box228_gram99_right.bind (run (encodedSigns sides) 29 0x8730872073a470a4a074879340738053a0437082504187314031731043a6819573a4715491739153805370824351873175316431503173106310) = box228_gram101_run0 :=
  box228_gram101_run0_eq

def box228_gram101 : Tree 12 := .close 29 0x8730872073a470a4a074879340738053a0437082504187314031731043a6819573a4715491739153805370824351873175316431503173106310
private theorem box228_gram101_checked : box228_gram101.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram99_right = true :=
  Tree.checkToFrom_close_eq box228_gram101_run (by decide +kernel)

def box228_gram99 : Tree 12 := .split 32 0x43a6819573a4715491737082638187317531643143a6819573a47394643143a69451643143a69153638164317590a7509183908398538153a053805343515031 1 3 (81463980806150) box228_gram100 box228_gram101
private theorem box228_gram99_checked : box228_gram99.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram95_right = true :=
  Tree.checkToFrom_split_eq box228_gram99_run box228_gram99_left_eq box228_gram99_right_eq box228_gram100_checked box228_gram101_checked

def box228_gram95 : Tree 12 := .split 8 0x6310a985608380538095435150316310 3 5 (-81856340626474) box228_gram96 box228_gram99
private theorem box228_gram95_checked : box228_gram95.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram94_left = true :=
  Tree.checkToFrom_split_eq box228_gram95_run box228_gram95_left_eq box228_gram95_right_eq box228_gram96_checked box228_gram99_checked

private def box228_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram94_right.bind (run (encodedSigns sides) 11 0x65a863816031a863816363108095a985602121307310))).map Grid.toRows)
private def box228_gram102_run0 : Option (Grid 12) := box228_gram102_run0Rows.map Grid.ofRows
private theorem box228_gram102_run0_eq : (box228_gram94_right.bind (run (encodedSigns sides) 11 0x65a863816031a863816363108095a985602121307310)) = box228_gram102_run0 := by decide +kernel

private theorem box228_gram102_run : box228_gram94_right.bind (run (encodedSigns sides) 11 0x65a863816031a863816363108095a985602121307310) = box228_gram102_run0 :=
  box228_gram102_run0_eq

private def box228_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram102_run0 0 0 3 5 (-81856340626474) false).map Grid.toRows)
private def box228_gram102_left : Option (Grid 12) := box228_gram102_leftRows.map Grid.ofRows
private theorem box228_gram102_left_eq : splitChild? (encodedSigns sides) box228_gram102_run0 0 0 3 5 (-81856340626474) false = box228_gram102_left := by decide +kernel

private def box228_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram102_run0 0 0 3 5 (-81856340626474) true).map Grid.toRows)
private def box228_gram102_right : Option (Grid 12) := box228_gram102_rightRows.map Grid.ofRows
private theorem box228_gram102_right_eq : splitChild? (encodedSigns sides) box228_gram102_run0 0 0 3 5 (-81856340626474) true = box228_gram102_right := by decide +kernel

private def box228_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram102_left.bind (run (encodedSigns sides) 18 0x73107154754073a44031759043a65061645165a8a893a7939083a9539853805350616531))).map Grid.toRows)
private def box228_gram103_run0 : Option (Grid 12) := box228_gram103_run0Rows.map Grid.ofRows
private theorem box228_gram103_run0_eq : (box228_gram102_left.bind (run (encodedSigns sides) 18 0x73107154754073a44031759043a65061645165a8a893a7939083a9539853805350616531)) = box228_gram103_run0 := by decide +kernel

private theorem box228_gram103_run : box228_gram102_left.bind (run (encodedSigns sides) 18 0x73107154754073a44031759043a65061645165a8a893a7939083a9539853805350616531) = box228_gram103_run0 :=
  box228_gram103_run0_eq

private def box228_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram103_run0 0 0 1 3 (102571201081680) false).map Grid.toRows)
private def box228_gram103_left : Option (Grid 12) := box228_gram103_leftRows.map Grid.ofRows
private theorem box228_gram103_left_eq : splitChild? (encodedSigns sides) box228_gram103_run0 0 0 1 3 (102571201081680) false = box228_gram103_left := by decide +kernel

private def box228_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram103_run0 0 0 1 3 (102571201081680) true).map Grid.toRows)
private def box228_gram103_right : Option (Grid 12) := box228_gram103_rightRows.map Grid.ofRows
private theorem box228_gram103_right_eq : splitChild? (encodedSigns sides) box228_gram103_run0 0 0 1 3 (102571201081680) true = box228_gram103_right := by decide +kernel

private def box228_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram103_left.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375407310409773a5a5747154a793a953706276317590945075407310409773a5a5747154a793706250617631759075407310409773a571546583706276317590a750945075407310409771547062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310))).map Grid.toRows)
private def box228_gram104_run0 : Option (Grid 12) := box228_gram104_run0Rows.map Grid.ofRows
private theorem box228_gram104_run0_eq : (box228_gram103_left.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375407310409773a5a5747154a793a953706276317590945075407310409773a5a5747154a793706250617631759075407310409773a571546583706276317590a750945075407310409771547062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310)) = box228_gram104_run0 := by decide +kernel

private def box228_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram104_run0.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375407310409773a5a5747154a793a953706276317590945075407310409773a5a5747154a793706250617631759075407310409773a571546583))).map Grid.toRows)
private def box228_gram104_run32 : Option (Grid 12) := box228_gram104_run32Rows.map Grid.ofRows
private theorem box228_gram104_run32_eq : (box228_gram104_run0.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953975375407310409773a5a5747154a793a953706276317590945075407310409773a5a5747154a793706250617631759075407310409773a571546583)) = box228_gram104_run32 := by decide +kernel

private def box228_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram104_run32.bind (run (encodedSigns sides) 3 0xa754a793a593))).map Grid.toRows)
private def box228_gram104_run64 : Option (Grid 12) := box228_gram104_run64Rows.map Grid.ofRows
private theorem box228_gram104_run64_eq : (box228_gram104_run32.bind (run (encodedSigns sides) 3 0xa754a793a593)) = box228_gram104_run64 := by decide +kernel

private theorem box228_gram104_run : box228_gram103_left.bind (run (encodedSigns sides) 67 0xa754a793a593a973a953975375407310409773a5a5747154a793a953706276317590945075407310409773a5a5747154a793706250617631759075407310409773a571546583706276317590a750945075407310409771547062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310) = box228_gram104_run64 :=
  run_from_eq (encodedSigns sides) 32 35 0xa754a793a593a973a953975375407310409773a5a5747154a793a953706276317590945075407310409773a5a5747154a793706250617631759075407310409773a571546583706276317590a750945075407310409771547062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310 box228_gram104_run0_eq (run_from_eq (encodedSigns sides) 32 3 0xa754a793a593a973a953975375407310409773a5a5747154a793a953706276317590945075407310409773a5a5747154a793706250617631759075407310409773a571546583 box228_gram104_run32_eq (box228_gram104_run64_eq))

def box228_gram104 : Tree 12 := .close 67 0xa754a793a593a973a953975375407310409773a5a5747154a793a953706276317590945075407310409773a5a5747154a793706250617631759075407310409773a571546583706276317590a750945075407310409771547062638150617631a0314031759094507540a18673a4658381637643506164514351a73186316531603140316310
private theorem box228_gram104_checked : box228_gram104.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram103_left = true :=
  Tree.checkToFrom_close_eq box228_gram104_run (by decide +kernel)

private def box228_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram103_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box228_gram105_run0 : Option (Grid 12) := box228_gram105_run0Rows.map Grid.ofRows
private theorem box228_gram105_run0_eq : (box228_gram103_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box228_gram105_run0 := by decide +kernel

private theorem box228_gram105_run : box228_gram103_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box228_gram105_run0 :=
  box228_gram105_run0_eq

def box228_gram105 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box228_gram105_checked : box228_gram105.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram103_right = true :=
  Tree.checkToFrom_close_eq box228_gram105_run (by decide +kernel)

def box228_gram103 : Tree 12 := .split 18 0x73107154754073a44031759043a65061645165a8a893a7939083a9539853805350616531 1 3 (102571201081680) box228_gram104 box228_gram105
private theorem box228_gram103_checked : box228_gram103.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram102_left = true :=
  Tree.checkToFrom_split_eq box228_gram103_run box228_gram103_left_eq box228_gram103_right_eq box228_gram104_checked box228_gram105_checked

private def box228_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram102_right.bind (run (encodedSigns sides) 2 0xa75043a6))).map Grid.toRows)
private def box228_gram106_run0 : Option (Grid 12) := box228_gram106_run0Rows.map Grid.ofRows
private theorem box228_gram106_run0_eq : (box228_gram102_right.bind (run (encodedSigns sides) 2 0xa75043a6)) = box228_gram106_run0 := by decide +kernel

private theorem box228_gram106_run : box228_gram102_right.bind (run (encodedSigns sides) 2 0xa75043a6) = box228_gram106_run0 :=
  box228_gram106_run0_eq

private def box228_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram106_run0 0 0 1 3 (102571201081680) false).map Grid.toRows)
private def box228_gram106_left : Option (Grid 12) := box228_gram106_leftRows.map Grid.ofRows
private theorem box228_gram106_left_eq : splitChild? (encodedSigns sides) box228_gram106_run0 0 0 1 3 (102571201081680) false = box228_gram106_left := by decide +kernel

private def box228_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram106_run0 0 0 1 3 (102571201081680) true).map Grid.toRows)
private def box228_gram106_right : Option (Grid 12) := box228_gram106_rightRows.map Grid.ofRows
private theorem box228_gram106_right_eq : splitChild? (encodedSigns sides) box228_gram106_run0 0 0 1 3 (102571201081680) true = box228_gram106_right := by decide +kernel

private def box228_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram106_left.bind (run (encodedSigns sides) 28 0x73417130731073a4715470627631754043a673a476436381643140317590a75043a673a4908381638053a043645143516531503140316310))).map Grid.toRows)
private def box228_gram107_run0 : Option (Grid 12) := box228_gram107_run0Rows.map Grid.ofRows
private theorem box228_gram107_run0_eq : (box228_gram106_left.bind (run (encodedSigns sides) 28 0x73417130731073a4715470627631754043a673a476436381643140317590a75043a673a4908381638053a043645143516531503140316310)) = box228_gram107_run0 := by decide +kernel

private theorem box228_gram107_run : box228_gram106_left.bind (run (encodedSigns sides) 28 0x73417130731073a4715470627631754043a673a476436381643140317590a75043a673a4908381638053a043645143516531503140316310) = box228_gram107_run0 :=
  box228_gram107_run0_eq

def box228_gram107 : Tree 12 := .close 28 0x73417130731073a4715470627631754043a673a476436381643140317590a75043a673a4908381638053a043645143516531503140316310
private theorem box228_gram107_checked : box228_gram107.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram106_left = true :=
  Tree.checkToFrom_close_eq box228_gram107_run (by decide +kernel)

private def box228_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram106_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box228_gram108_run0 : Option (Grid 12) := box228_gram108_run0Rows.map Grid.ofRows
private theorem box228_gram108_run0_eq : (box228_gram106_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box228_gram108_run0 := by decide +kernel

private theorem box228_gram108_run : box228_gram106_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box228_gram108_run0 :=
  box228_gram108_run0_eq

def box228_gram108 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box228_gram108_checked : box228_gram108.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram106_right = true :=
  Tree.checkToFrom_close_eq box228_gram108_run (by decide +kernel)

def box228_gram106 : Tree 12 := .split 2 0xa75043a6 1 3 (102571201081680) box228_gram107 box228_gram108
private theorem box228_gram106_checked : box228_gram106.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram102_right = true :=
  Tree.checkToFrom_split_eq box228_gram106_run box228_gram106_left_eq box228_gram106_right_eq box228_gram107_checked box228_gram108_checked

def box228_gram102 : Tree 12 := .split 11 0x65a863816031a863816363108095a985602121307310 3 5 (-81856340626474) box228_gram103 box228_gram106
private theorem box228_gram102_checked : box228_gram102.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram94_right = true :=
  Tree.checkToFrom_split_eq box228_gram102_run box228_gram102_left_eq box228_gram102_right_eq box228_gram103_checked box228_gram106_checked

def box228_gram94 : Tree 12 := .split 1 0x9853 1 3 (92017590943915) box228_gram95 box228_gram102
theorem box228_gram94_checked : box228_gram94.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram82_right = true :=
  Tree.checkToFrom_split_eq box228_gram94_run box228_gram94_left_eq box228_gram94_right_eq box228_gram95_checked box228_gram102_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
