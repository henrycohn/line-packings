module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box230.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box230.Bounds

/-! # Motion replay on coherence interval 230
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box230_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram82_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box230_gram94_run0 : Option (Grid 12) := box230_gram94_run0Rows.map Grid.ofRows
private theorem box230_gram94_run0_eq : (box230_gram82_right.bind (run (encodedSigns sides) 1 0x9853)) = box230_gram94_run0 := by decide +kernel

private theorem box230_gram94_run : box230_gram82_right.bind (run (encodedSigns sides) 1 0x9853) = box230_gram94_run0 :=
  box230_gram94_run0_eq

private def box230_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram94_run0 0 0 1 3 (92058189876446) false).map Grid.toRows)
private def box230_gram94_left : Option (Grid 12) := box230_gram94_leftRows.map Grid.ofRows
private theorem box230_gram94_left_eq : splitChild? (encodedSigns sides) box230_gram94_run0 0 0 1 3 (92058189876446) false = box230_gram94_left := by decide +kernel

private def box230_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram94_run0 0 0 1 3 (92058189876446) true).map Grid.toRows)
private def box230_gram94_right : Option (Grid 12) := box230_gram94_rightRows.map Grid.ofRows
private theorem box230_gram94_right_eq : splitChild? (encodedSigns sides) box230_gram94_run0 0 0 1 3 (92058189876446) true = box230_gram94_right := by decide +kernel

private def box230_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310))).map Grid.toRows)
private def box230_gram95_run0 : Option (Grid 12) := box230_gram95_run0Rows.map Grid.ofRows
private theorem box230_gram95_run0_eq : (box230_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310)) = box230_gram95_run0 := by decide +kernel

private theorem box230_gram95_run : box230_gram94_left.bind (run (encodedSigns sides) 8 0x6310a985608380538095435150316310) = box230_gram95_run0 :=
  box230_gram95_run0_eq

private def box230_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram95_run0 0 0 3 5 (-81874755676043) false).map Grid.toRows)
private def box230_gram95_left : Option (Grid 12) := box230_gram95_leftRows.map Grid.ofRows
private theorem box230_gram95_left_eq : splitChild? (encodedSigns sides) box230_gram95_run0 0 0 3 5 (-81874755676043) false = box230_gram95_left := by decide +kernel

private def box230_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram95_run0 0 0 3 5 (-81874755676043) true).map Grid.toRows)
private def box230_gram95_right : Option (Grid 12) := box230_gram95_rightRows.map Grid.ofRows
private theorem box230_gram95_right_eq : splitChild? (encodedSigns sides) box230_gram95_run0 0 0 3 5 (-81874755676043) true = box230_gram95_right := by decide +kernel

private def box230_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram95_left.bind (run (encodedSigns sides) 17 0x43a6643143a6643143a663816431a7508195915375909183908398538153a0535031))).map Grid.toRows)
private def box230_gram96_run0 : Option (Grid 12) := box230_gram96_run0Rows.map Grid.ofRows
private theorem box230_gram96_run0_eq : (box230_gram95_left.bind (run (encodedSigns sides) 17 0x43a6643143a6643143a663816431a7508195915375909183908398538153a0535031)) = box230_gram96_run0 := by decide +kernel

private theorem box230_gram96_run : box230_gram95_left.bind (run (encodedSigns sides) 17 0x43a6643143a6643143a663816431a7508195915375909183908398538153a0535031) = box230_gram96_run0 :=
  box230_gram96_run0_eq

private def box230_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram96_run0 0 0 1 3 (81520146205041) false).map Grid.toRows)
private def box230_gram96_left : Option (Grid 12) := box230_gram96_leftRows.map Grid.ofRows
private theorem box230_gram96_left_eq : splitChild? (encodedSigns sides) box230_gram96_run0 0 0 1 3 (81520146205041) false = box230_gram96_left := by decide +kernel

private def box230_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram96_run0 0 0 1 3 (81520146205041) true).map Grid.toRows)
private def box230_gram96_right : Option (Grid 12) := box230_gram96_rightRows.map Grid.ofRows
private theorem box230_gram96_right_eq : splitChild? (encodedSigns sides) box230_gram96_run0 0 0 1 3 (81520146205041) true = box230_gram96_right := by decide +kernel

private def box230_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram96_left.bind (run (encodedSigns sides) 32 0xa7317130731031a773a471a4a174715475a3a793a173a9537082a7318731753175407130731043a6a186819573a4a5747154a893a7939173a9538053a143708286725041873176317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a4715491738053a143708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310))).map Grid.toRows)
private def box230_gram97_run0 : Option (Grid 12) := box230_gram97_run0Rows.map Grid.ofRows
private theorem box230_gram97_run0_eq : (box230_gram96_left.bind (run (encodedSigns sides) 32 0xa7317130731031a773a471a4a174715475a3a793a173a9537082a7318731753175407130731043a6a186819573a4a5747154a893a7939173a9538053a143708286725041873176317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a4715491738053a143708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310)) = box230_gram97_run0 := by decide +kernel

private def box230_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram97_run0.bind (run (encodedSigns sides) 32 0xa7317130731031a773a471a4a174715475a3a793a173a9537082a7318731753175407130731043a6a186819573a4a5747154a893a7939173a9538053a143708286725041873176317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a4))).map Grid.toRows)
private def box230_gram97_run32 : Option (Grid 12) := box230_gram97_run32Rows.map Grid.ofRows
private theorem box230_gram97_run32_eq : (box230_gram97_run0.bind (run (encodedSigns sides) 32 0xa7317130731031a773a471a4a174715475a3a793a173a9537082a7318731753175407130731043a6a186819573a4a5747154a893a7939173a9538053a143708286725041873176317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a4)) = box230_gram97_run32 := by decide +kernel

private def box230_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram97_run32.bind (run (encodedSigns sides) 31 0xa7317130731031a773a471a4a174715475a3a793a173a9537082a7318731753175407130731043a6a186819573a4a5747154a893a7939173a9538053a143))).map Grid.toRows)
private def box230_gram97_run64 : Option (Grid 12) := box230_gram97_run64Rows.map Grid.ofRows
private theorem box230_gram97_run64_eq : (box230_gram97_run32.bind (run (encodedSigns sides) 31 0xa7317130731031a773a471a4a174715475a3a793a173a9537082a7318731753175407130731043a6a186819573a4a5747154a893a7939173a9538053a143)) = box230_gram97_run64 := by decide +kernel

private theorem box230_gram97_run : box230_gram96_left.bind (run (encodedSigns sides) 95 0xa7317130731031a773a471a4a174715475a3a793a173a9537082a7318731753175407130731043a6a186819573a4a5747154a893a7939173a9538053a143708286725041873176317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a4715491738053a143708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310) = box230_gram97_run64 :=
  run_from_eq (encodedSigns sides) 32 63 0xa7317130731031a773a471a4a174715475a3a793a173a9537082a7318731753175407130731043a6a186819573a4a5747154a893a7939173a9538053a143708286725041873176317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a4715491738053a143708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310 box230_gram97_run0_eq (run_from_eq (encodedSigns sides) 32 31 0xa7317130731031a773a471a4a174715475a3a793a173a9537082a7318731753175407130731043a6a186819573a4a5747154a893a7939173a9538053a143708286725041873176317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a4 box230_gram97_run32_eq (box230_gram97_run64_eq))

def box230_gram97 : Tree 12 := .close 95 0xa7317130731031a773a471a4a174715475a3a793a173a9537082a7318731753175407130731043a6a186819573a4a5747154a893a7939173a9538053a143708286725041873176317531643140317540731043a6819573a463a4a574715491738053714370825041a73187317531643140317540731043a6819573a463a4715491738053a143708250418731753164314031731043a673a463a471547082a731873175316431759043a6819573a473949083915380534351643150316310
private theorem box230_gram97_checked : box230_gram97.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram96_left = true :=
  Tree.checkToFrom_close_eq box230_gram97_run (by decide +kernel)

private def box230_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram96_right.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827590754073107154879370824031759075407310a5747154a7938793a95370827590754073107154879370627631843175907540731043a673a47154706276317590754073107154706276316431403175907540731043a673a4715470828731643140317590754043a673a470627631643160314031a750731043a671547082638187316431759073a490838153805363814351a7315031a13073106310))).map Grid.toRows)
private def box230_gram98_run0 : Option (Grid 12) := box230_gram98_run0Rows.map Grid.ofRows
private theorem box230_gram98_run0_eq : (box230_gram96_right.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827590754073107154879370824031759075407310a5747154a7938793a95370827590754073107154879370627631843175907540731043a673a47154706276317590754073107154706276316431403175907540731043a673a4715470828731643140317590754043a673a470627631643160314031a750731043a671547082638187316431759073a490838153805363814351a7315031a13073106310)) = box230_gram98_run0 := by decide +kernel

private def box230_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram98_run0.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827590754073107154879370824031759075407310a5747154a7938793a95370827590754073107154879370627631843175907540731043a673a47154706276317590754073107154706276316431403175907540731043a673a471547082))).map Grid.toRows)
private def box230_gram98_run32 : Option (Grid 12) := box230_gram98_run32Rows.map Grid.ofRows
private theorem box230_gram98_run32_eq : (box230_gram98_run0.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827590754073107154879370824031759075407310a5747154a7938793a95370827590754073107154879370627631843175907540731043a673a47154706276317590754073107154706276316431403175907540731043a673a471547082)) = box230_gram98_run32 := by decide +kernel

private def box230_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram98_run32.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827590754073107154879370824031759075407310a5747154a7938793a953))).map Grid.toRows)
private def box230_gram98_run64 : Option (Grid 12) := box230_gram98_run64Rows.map Grid.ofRows
private theorem box230_gram98_run64_eq : (box230_gram98_run32.bind (run (encodedSigns sides) 32 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827590754073107154879370824031759075407310a5747154a7938793a953)) = box230_gram98_run64 := by decide +kernel

private def box230_gram98_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram98_run64.bind (run (encodedSigns sides) 7 0xa5747154a7938793a95370827590))).map Grid.toRows)
private def box230_gram98_run96 : Option (Grid 12) := box230_gram98_run96Rows.map Grid.ofRows
private theorem box230_gram98_run96_eq : (box230_gram98_run64.bind (run (encodedSigns sides) 7 0xa5747154a7938793a95370827590)) = box230_gram98_run96 := by decide +kernel

private theorem box230_gram98_run : box230_gram96_right.bind (run (encodedSigns sides) 103 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827590754073107154879370824031759075407310a5747154a7938793a95370827590754073107154879370627631843175907540731043a673a47154706276317590754073107154706276316431403175907540731043a673a4715470828731643140317590754043a673a470627631643160314031a750731043a671547082638187316431759073a490838153805363814351a7315031a13073106310) = box230_gram98_run96 :=
  run_from_eq (encodedSigns sides) 32 71 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827590754073107154879370824031759075407310a5747154a7938793a95370827590754073107154879370627631843175907540731043a673a47154706276317590754073107154706276316431403175907540731043a673a4715470828731643140317590754043a673a470627631643160314031a750731043a671547082638187316431759073a490838153805363814351a7315031a13073106310 box230_gram98_run0_eq (run_from_eq (encodedSigns sides) 32 39 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827590754073107154879370824031759075407310a5747154a7938793a95370827590754073107154879370627631843175907540731043a673a47154706276317590754073107154706276316431403175907540731043a673a471547082 box230_gram98_run32_eq (run_from_eq (encodedSigns sides) 32 7 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827590754073107154879370824031759075407310a5747154a7938793a953 box230_gram98_run64_eq (box230_gram98_run96_eq)))

private def box230_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram98_run96 0 0 3 5 (-87179238458846) false).map Grid.toRows)
private def box230_gram98_left : Option (Grid 12) := box230_gram98_leftRows.map Grid.ofRows
private theorem box230_gram98_left_eq : splitChild? (encodedSigns sides) box230_gram98_run96 0 0 3 5 (-87179238458846) false = box230_gram98_left := by decide +kernel

private def box230_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram98_run96 0 0 3 5 (-87179238458846) true).map Grid.toRows)
private def box230_gram98_right : Option (Grid 12) := box230_gram98_rightRows.map Grid.ofRows
private theorem box230_gram98_right_eq : splitChild? (encodedSigns sides) box230_gram98_run96 0 0 3 5 (-87179238458846) true = box230_gram98_right := by decide +kernel

private def box230_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram98_left.bind (run (encodedSigns sides) 19 0x731073bab3a9b3647154a9537082759097bab4a7a574a79387939083a9539853805350317310))).map Grid.toRows)
private def box230_gram99_run0 : Option (Grid 12) := box230_gram99_run0Rows.map Grid.ofRows
private theorem box230_gram99_run0_eq : (box230_gram98_left.bind (run (encodedSigns sides) 19 0x731073bab3a9b3647154a9537082759097bab4a7a574a79387939083a9539853805350317310)) = box230_gram99_run0 := by decide +kernel

private theorem box230_gram99_run : box230_gram98_left.bind (run (encodedSigns sides) 19 0x731073bab3a9b3647154a9537082759097bab4a7a574a79387939083a9539853805350317310) = box230_gram99_run0 :=
  box230_gram99_run0_eq

def box230_gram99 : Tree 12 := .close 19 0x731073bab3a9b3647154a9537082759097bab4a7a574a79387939083a9539853805350317310
private theorem box230_gram99_checked : box230_gram99.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram98_left = true :=
  Tree.checkToFrom_close_eq box230_gram99_run (by decide +kernel)

private def box230_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram98_right.bind (run (encodedSigns sides) 32 0x10a4a174a074715475a3a793a1734073a953a053708275909750754087307130731097ba4097948573a4a5747154a79390838463a953985384538053708243515031759075407310))).map Grid.toRows)
private def box230_gram100_run0 : Option (Grid 12) := box230_gram100_run0Rows.map Grid.ofRows
private theorem box230_gram100_run0_eq : (box230_gram98_right.bind (run (encodedSigns sides) 32 0x10a4a174a074715475a3a793a1734073a953a053708275909750754087307130731097ba4097948573a4a5747154a79390838463a953985384538053708243515031759075407310)) = box230_gram100_run0 := by decide +kernel

private def box230_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram100_run0.bind (run (encodedSigns sides) 4 0x10a4a174a0747154))).map Grid.toRows)
private def box230_gram100_run32 : Option (Grid 12) := box230_gram100_run32Rows.map Grid.ofRows
private theorem box230_gram100_run32_eq : (box230_gram100_run0.bind (run (encodedSigns sides) 4 0x10a4a174a0747154)) = box230_gram100_run32 := by decide +kernel

private theorem box230_gram100_run : box230_gram98_right.bind (run (encodedSigns sides) 36 0x10a4a174a074715475a3a793a1734073a953a053708275909750754087307130731097ba4097948573a4a5747154a79390838463a953985384538053708243515031759075407310) = box230_gram100_run32 :=
  run_from_eq (encodedSigns sides) 32 4 0x10a4a174a074715475a3a793a1734073a953a053708275909750754087307130731097ba4097948573a4a5747154a79390838463a953985384538053708243515031759075407310 box230_gram100_run0_eq (box230_gram100_run32_eq)

def box230_gram100 : Tree 12 := .close 36 0x10a4a174a074715475a3a793a1734073a953a053708275909750754087307130731097ba4097948573a4a5747154a79390838463a953985384538053708243515031759075407310
private theorem box230_gram100_checked : box230_gram100.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram98_right = true :=
  Tree.checkToFrom_close_eq box230_gram100_run (by decide +kernel)

def box230_gram98 : Tree 12 := .split 103 0xa5747154a7938793a9537082759075407310a5747154a7938793a9537082759075407310a5747154a7938793a95370827590754073107154879370824031759075407310a5747154a7938793a95370827590754073107154879370627631843175907540731043a673a47154706276317590754073107154706276316431403175907540731043a673a4715470828731643140317590754043a673a470627631643160314031a750731043a671547082638187316431759073a490838153805363814351a7315031a13073106310 3 5 (-87179238458846) box230_gram99 box230_gram100
private theorem box230_gram98_checked : box230_gram98.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram96_right = true :=
  Tree.checkToFrom_split_eq box230_gram98_run box230_gram98_left_eq box230_gram98_right_eq box230_gram99_checked box230_gram100_checked

def box230_gram96 : Tree 12 := .split 17 0x43a6643143a6643143a663816431a7508195915375909183908398538153a0535031 1 3 (81520146205041) box230_gram97 box230_gram98
private theorem box230_gram96_checked : box230_gram96.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram95_left = true :=
  Tree.checkToFrom_split_eq box230_gram96_run box230_gram96_left_eq box230_gram96_right_eq box230_gram97_checked box230_gram98_checked

private def box230_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram95_right.bind (run (encodedSigns sides) 27 0x43a673a471547531643143a673a46381a731643143a6819573a473949153638164317590a7509183908398538153a053805343515031))).map Grid.toRows)
private def box230_gram101_run0 : Option (Grid 12) := box230_gram101_run0Rows.map Grid.ofRows
private theorem box230_gram101_run0_eq : (box230_gram95_right.bind (run (encodedSigns sides) 27 0x43a673a471547531643143a673a46381a731643143a6819573a473949153638164317590a7509183908398538153a053805343515031)) = box230_gram101_run0 := by decide +kernel

private theorem box230_gram101_run : box230_gram95_right.bind (run (encodedSigns sides) 27 0x43a673a471547531643143a673a46381a731643143a6819573a473949153638164317590a7509183908398538153a053805343515031) = box230_gram101_run0 :=
  box230_gram101_run0_eq

private def box230_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram101_run0 0 0 1 3 (81520146205041) false).map Grid.toRows)
private def box230_gram101_left : Option (Grid 12) := box230_gram101_leftRows.map Grid.ofRows
private theorem box230_gram101_left_eq : splitChild? (encodedSigns sides) box230_gram101_run0 0 0 1 3 (81520146205041) false = box230_gram101_left := by decide +kernel

private def box230_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram101_run0 0 0 1 3 (81520146205041) true).map Grid.toRows)
private def box230_gram101_right : Option (Grid 12) := box230_gram101_rightRows.map Grid.ofRows
private theorem box230_gram101_right_eq : splitChild? (encodedSigns sides) box230_gram101_run0 0 0 1 3 (81520146205041) true = box230_gram101_right := by decide +kernel

private def box230_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram101_left.bind (run (encodedSigns sides) 23 0x638563a46583867253418731763165316431731043a6819573a463a4715491739153708243518731753164316310))).map Grid.toRows)
private def box230_gram102_run0 : Option (Grid 12) := box230_gram102_run0Rows.map Grid.ofRows
private theorem box230_gram102_run0_eq : (box230_gram101_left.bind (run (encodedSigns sides) 23 0x638563a46583867253418731763165316431731043a6819573a463a4715491739153708243518731753164316310)) = box230_gram102_run0 := by decide +kernel

private theorem box230_gram102_run : box230_gram101_left.bind (run (encodedSigns sides) 23 0x638563a46583867253418731763165316431731043a6819573a463a4715491739153708243518731753164316310) = box230_gram102_run0 :=
  box230_gram102_run0_eq

def box230_gram102 : Tree 12 := .close 23 0x638563a46583867253418731763165316431731043a6819573a463a4715491739153708243518731753164316310
private theorem box230_gram102_checked : box230_gram102.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram101_left = true :=
  Tree.checkToFrom_close_eq box230_gram102_run (by decide +kernel)

private def box230_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram101_right.bind (run (encodedSigns sides) 19 0xa470a7507540a04370828731403143a6819573a4715487939153805343517531643150316310))).map Grid.toRows)
private def box230_gram103_run0 : Option (Grid 12) := box230_gram103_run0Rows.map Grid.ofRows
private theorem box230_gram103_run0_eq : (box230_gram101_right.bind (run (encodedSigns sides) 19 0xa470a7507540a04370828731403143a6819573a4715487939153805343517531643150316310)) = box230_gram103_run0 := by decide +kernel

private theorem box230_gram103_run : box230_gram101_right.bind (run (encodedSigns sides) 19 0xa470a7507540a04370828731403143a6819573a4715487939153805343517531643150316310) = box230_gram103_run0 :=
  box230_gram103_run0_eq

def box230_gram103 : Tree 12 := .close 19 0xa470a7507540a04370828731403143a6819573a4715487939153805343517531643150316310
private theorem box230_gram103_checked : box230_gram103.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram101_right = true :=
  Tree.checkToFrom_close_eq box230_gram103_run (by decide +kernel)

def box230_gram101 : Tree 12 := .split 27 0x43a673a471547531643143a673a46381a731643143a6819573a473949153638164317590a7509183908398538153a053805343515031 1 3 (81520146205041) box230_gram102 box230_gram103
private theorem box230_gram101_checked : box230_gram101.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram95_right = true :=
  Tree.checkToFrom_split_eq box230_gram101_run box230_gram101_left_eq box230_gram101_right_eq box230_gram102_checked box230_gram103_checked

def box230_gram95 : Tree 12 := .split 8 0x6310a985608380538095435150316310 3 5 (-81874755676043) box230_gram96 box230_gram101
private theorem box230_gram95_checked : box230_gram95.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram94_left = true :=
  Tree.checkToFrom_split_eq box230_gram95_run box230_gram95_left_eq box230_gram95_right_eq box230_gram96_checked box230_gram101_checked

private def box230_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram94_right.bind (run (encodedSigns sides) 11 0x638165a88163a863603163108095a985602121307310))).map Grid.toRows)
private def box230_gram104_run0 : Option (Grid 12) := box230_gram104_run0Rows.map Grid.ofRows
private theorem box230_gram104_run0_eq : (box230_gram94_right.bind (run (encodedSigns sides) 11 0x638165a88163a863603163108095a985602121307310)) = box230_gram104_run0 := by decide +kernel

private theorem box230_gram104_run : box230_gram94_right.bind (run (encodedSigns sides) 11 0x638165a88163a863603163108095a985602121307310) = box230_gram104_run0 :=
  box230_gram104_run0_eq

private def box230_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram104_run0 0 0 3 5 (-81874755676043) false).map Grid.toRows)
private def box230_gram104_left : Option (Grid 12) := box230_gram104_leftRows.map Grid.ofRows
private theorem box230_gram104_left_eq : splitChild? (encodedSigns sides) box230_gram104_run0 0 0 3 5 (-81874755676043) false = box230_gram104_left := by decide +kernel

private def box230_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram104_run0 0 0 3 5 (-81874755676043) true).map Grid.toRows)
private def box230_gram104_right : Option (Grid 12) := box230_gram104_rightRows.map Grid.ofRows
private theorem box230_gram104_right_eq : splitChild? (encodedSigns sides) box230_gram104_run0 0 0 3 5 (-81874755676043) true = box230_gram104_right := by decide +kernel

private def box230_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram104_left.bind (run (encodedSigns sides) 24 0x731071547540409773a440317590945043a650616451a731403165a8a89390836083a9539853a1538053506143516531))).map Grid.toRows)
private def box230_gram105_run0 : Option (Grid 12) := box230_gram105_run0Rows.map Grid.ofRows
private theorem box230_gram105_run0_eq : (box230_gram104_left.bind (run (encodedSigns sides) 24 0x731071547540409773a440317590945043a650616451a731403165a8a89390836083a9539853a1538053506143516531)) = box230_gram105_run0 := by decide +kernel

private theorem box230_gram105_run : box230_gram104_left.bind (run (encodedSigns sides) 24 0x731071547540409773a440317590945043a650616451a731403165a8a89390836083a9539853a1538053506143516531) = box230_gram105_run0 :=
  box230_gram105_run0_eq

private def box230_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram105_run0 0 0 1 3 (102596233547851) false).map Grid.toRows)
private def box230_gram105_left : Option (Grid 12) := box230_gram105_leftRows.map Grid.ofRows
private theorem box230_gram105_left_eq : splitChild? (encodedSigns sides) box230_gram105_run0 0 0 1 3 (102596233547851) false = box230_gram105_left := by decide +kernel

private def box230_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram105_run0 0 0 1 3 (102596233547851) true).map Grid.toRows)
private def box230_gram105_right : Option (Grid 12) := box230_gram105_rightRows.map Grid.ofRows
private theorem box230_gram105_right_eq : splitChild? (encodedSigns sides) box230_gram105_run0 0 0 1 3 (102596233547851) true = box230_gram105_right := by decide +kernel

private def box230_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram105_left.bind (run (encodedSigns sides) 32 0x63b9b3a9a9b796b797a3a793a95376319750731073a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a5a564715470625061645176317590a75094507540731040977154968365837062638150617631a0314031759094507540a18673a46583816376435061645143518631653140316310))).map Grid.toRows)
private def box230_gram106_run0 : Option (Grid 12) := box230_gram106_run0Rows.map Grid.ofRows
private theorem box230_gram106_run0_eq : (box230_gram105_left.bind (run (encodedSigns sides) 32 0x63b9b3a9a9b796b797a3a793a95376319750731073a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a5a564715470625061645176317590a75094507540731040977154968365837062638150617631a0314031759094507540a18673a46583816376435061645143518631653140316310)) = box230_gram106_run0 := by decide +kernel

private def box230_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram106_run0.bind (run (encodedSigns sides) 32 0x63b9b3a9a9b796b797a3a793a95376319750731073a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a5a564715470625061))).map Grid.toRows)
private def box230_gram106_run32 : Option (Grid 12) := box230_gram106_run32Rows.map Grid.ofRows
private theorem box230_gram106_run32_eq : (box230_gram106_run0.bind (run (encodedSigns sides) 32 0x63b9b3a9a9b796b797a3a793a95376319750731073a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a5a564715470625061)) = box230_gram106_run32 := by decide +kernel

private def box230_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram106_run32.bind (run (encodedSigns sides) 5 0x63b9b3a9a9b796b797a3))).map Grid.toRows)
private def box230_gram106_run64 : Option (Grid 12) := box230_gram106_run64Rows.map Grid.ofRows
private theorem box230_gram106_run64_eq : (box230_gram106_run32.bind (run (encodedSigns sides) 5 0x63b9b3a9a9b796b797a3)) = box230_gram106_run64 := by decide +kernel

private theorem box230_gram106_run : box230_gram105_left.bind (run (encodedSigns sides) 69 0x63b9b3a9a9b796b797a3a793a95376319750731073a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a5a564715470625061645176317590a75094507540731040977154968365837062638150617631a0314031759094507540a18673a46583816376435061645143518631653140316310) = box230_gram106_run64 :=
  run_from_eq (encodedSigns sides) 32 37 0x63b9b3a9a9b796b797a3a793a95376319750731073a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a5a564715470625061645176317590a75094507540731040977154968365837062638150617631a0314031759094507540a18673a46583816376435061645143518631653140316310 box230_gram106_run0_eq (run_from_eq (encodedSigns sides) 32 5 0x63b9b3a9a9b796b797a3a793a95376319750731073a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a5a564715470625061 box230_gram106_run32_eq (box230_gram106_run64_eq))

def box230_gram106 : Tree 12 := .close 69 0x63b9b3a9a9b796b797a3a793a95376319750731073a5a5747154a793a95370627631759075407310409773a5a57471547062a73176317590945075407310409773a5a564715470625061645176317590a75094507540731040977154968365837062638150617631a0314031759094507540a18673a46583816376435061645143518631653140316310
private theorem box230_gram106_checked : box230_gram106.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram105_left = true :=
  Tree.checkToFrom_close_eq box230_gram106_run (by decide +kernel)

private def box230_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box230_gram107_run0 : Option (Grid 12) := box230_gram107_run0Rows.map Grid.ofRows
private theorem box230_gram107_run0_eq : (box230_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box230_gram107_run0 := by decide +kernel

private theorem box230_gram107_run : box230_gram105_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box230_gram107_run0 :=
  box230_gram107_run0_eq

def box230_gram107 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box230_gram107_checked : box230_gram107.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram105_right = true :=
  Tree.checkToFrom_close_eq box230_gram107_run (by decide +kernel)

def box230_gram105 : Tree 12 := .split 24 0x731071547540409773a440317590945043a650616451a731403165a8a89390836083a9539853a1538053506143516531 1 3 (102596233547851) box230_gram106 box230_gram107
private theorem box230_gram105_checked : box230_gram105.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram104_left = true :=
  Tree.checkToFrom_split_eq box230_gram105_run box230_gram105_left_eq box230_gram105_right_eq box230_gram106_checked box230_gram107_checked

private def box230_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram104_right.bind (run (encodedSigns sides) 3 0xa750a0537590))).map Grid.toRows)
private def box230_gram108_run0 : Option (Grid 12) := box230_gram108_run0Rows.map Grid.ofRows
private theorem box230_gram108_run0_eq : (box230_gram104_right.bind (run (encodedSigns sides) 3 0xa750a0537590)) = box230_gram108_run0 := by decide +kernel

private theorem box230_gram108_run : box230_gram104_right.bind (run (encodedSigns sides) 3 0xa750a0537590) = box230_gram108_run0 :=
  box230_gram108_run0_eq

private def box230_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram108_run0 0 0 1 3 (102596233547851) false).map Grid.toRows)
private def box230_gram108_left : Option (Grid 12) := box230_gram108_leftRows.map Grid.ofRows
private theorem box230_gram108_left_eq : splitChild? (encodedSigns sides) box230_gram108_run0 0 0 1 3 (102596233547851) false = box230_gram108_left := by decide +kernel

private def box230_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box230_gram108_run0 0 0 1 3 (102596233547851) true).map Grid.toRows)
private def box230_gram108_right : Option (Grid 12) := box230_gram108_rightRows.map Grid.ofRows
private theorem box230_gram108_right_eq : splitChild? (encodedSigns sides) box230_gram108_run0 0 0 1 3 (102596233547851) true = box230_gram108_right := by decide +kernel

private def box230_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram108_left.bind (run (encodedSigns sides) 20 0x73417130731043a673a470627631643143a673a476436431a75043a673a464514351653150316310))).map Grid.toRows)
private def box230_gram109_run0 : Option (Grid 12) := box230_gram109_run0Rows.map Grid.ofRows
private theorem box230_gram109_run0_eq : (box230_gram108_left.bind (run (encodedSigns sides) 20 0x73417130731043a673a470627631643143a673a476436431a75043a673a464514351653150316310)) = box230_gram109_run0 := by decide +kernel

private theorem box230_gram109_run : box230_gram108_left.bind (run (encodedSigns sides) 20 0x73417130731043a673a470627631643143a673a476436431a75043a673a464514351653150316310) = box230_gram109_run0 :=
  box230_gram109_run0_eq

def box230_gram109 : Tree 12 := .close 20 0x73417130731043a673a470627631643143a673a476436431a75043a673a464514351653150316310
private theorem box230_gram109_checked : box230_gram109.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram108_left = true :=
  Tree.checkToFrom_close_eq box230_gram109_run (by decide +kernel)

private def box230_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box230_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box230_gram110_run0 : Option (Grid 12) := box230_gram110_run0Rows.map Grid.ofRows
private theorem box230_gram110_run0_eq : (box230_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box230_gram110_run0 := by decide +kernel

private theorem box230_gram110_run : box230_gram108_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box230_gram110_run0 :=
  box230_gram110_run0_eq

def box230_gram110 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box230_gram110_checked : box230_gram110.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram108_right = true :=
  Tree.checkToFrom_close_eq box230_gram110_run (by decide +kernel)

def box230_gram108 : Tree 12 := .split 3 0xa750a0537590 1 3 (102596233547851) box230_gram109 box230_gram110
private theorem box230_gram108_checked : box230_gram108.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram104_right = true :=
  Tree.checkToFrom_split_eq box230_gram108_run box230_gram108_left_eq box230_gram108_right_eq box230_gram109_checked box230_gram110_checked

def box230_gram104 : Tree 12 := .split 11 0x638165a88163a863603163108095a985602121307310 3 5 (-81874755676043) box230_gram105 box230_gram108
private theorem box230_gram104_checked : box230_gram104.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram94_right = true :=
  Tree.checkToFrom_split_eq box230_gram104_run box230_gram104_left_eq box230_gram104_right_eq box230_gram105_checked box230_gram108_checked

def box230_gram94 : Tree 12 := .split 1 0x9853 1 3 (92058189876446) box230_gram95 box230_gram104
theorem box230_gram94_checked : box230_gram94.checkToFrom (encodedSigns sides) (finish box230Bounds) box230_gram82_right = true :=
  Tree.checkToFrom_split_eq box230_gram94_run box230_gram94_left_eq box230_gram94_right_eq box230_gram95_checked box230_gram104_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
