module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box1373_6_start : Option (Grid 12) := box1373_6_startRows.map Grid.ofRows
private theorem box1373_6_start_eq : (some (angleStart row1373Pattern row1373Cuts (206004498580110, 206373934487043))) = box1373_6_start := by decide +kernel

private def box1373_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_start.bind (run row1373Orientation.signs 8 0xa195a865a2658265918431848431403195a865a8a8653184a49391439381843165a8a86531849143a0729381843165a8a286a8653184658284313180))).map Grid.toRows)
private def box1373_6_gram0_run0 : Option (Grid 12) := box1373_6_gram0_run0Rows.map Grid.ofRows
private theorem box1373_6_gram0_run0_eq : (box1373_6_start.bind (run row1373Orientation.signs 8 0xa195a865a2658265918431848431403195a865a8a8653184a49391439381843165a8a86531849143a0729381843165a8a286a8653184658284313180)) = box1373_6_gram0_run0 := by decide +kernel

private def box1373_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram0_run0.bind (run row1373Orientation.signs 8 0xa195a865a2658265918431848431403195a865a8a8653184a49391439381843165a8a86531849143a0729381))).map Grid.toRows)
private def box1373_6_gram0_run8 : Option (Grid 12) := box1373_6_gram0_run8Rows.map Grid.ofRows
private theorem box1373_6_gram0_run8_eq : (box1373_6_gram0_run0.bind (run row1373Orientation.signs 8 0xa195a865a2658265918431848431403195a865a8a8653184a49391439381843165a8a86531849143a0729381)) = box1373_6_gram0_run8 := by decide +kernel

private def box1373_6_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram0_run8.bind (run row1373Orientation.signs 8 0xa195a865a2658265918431848431403195a865a8a8653184a4939143))).map Grid.toRows)
private def box1373_6_gram0_run16 : Option (Grid 12) := box1373_6_gram0_run16Rows.map Grid.ofRows
private theorem box1373_6_gram0_run16_eq : (box1373_6_gram0_run8.bind (run row1373Orientation.signs 8 0xa195a865a2658265918431848431403195a865a8a8653184a4939143)) = box1373_6_gram0_run16 := by decide +kernel

private def box1373_6_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram0_run16.bind (run row1373Orientation.signs 6 0xa195a865a265826591843184))).map Grid.toRows)
private def box1373_6_gram0_run24 : Option (Grid 12) := box1373_6_gram0_run24Rows.map Grid.ofRows
private theorem box1373_6_gram0_run24_eq : (box1373_6_gram0_run16.bind (run row1373Orientation.signs 6 0xa195a865a265826591843184)) = box1373_6_gram0_run24 := by decide +kernel

private theorem box1373_6_gram0_run : box1373_6_start.bind (run row1373Orientation.signs 30 0xa195a865a2658265918431848431403195a865a8a8653184a49391439381843165a8a86531849143a0729381843165a8a286a8653184658284313180) = box1373_6_gram0_run24 :=
  run_from_eq row1373Orientation.signs 8 22 0xa195a865a2658265918431848431403195a865a8a8653184a49391439381843165a8a86531849143a0729381843165a8a286a8653184658284313180 box1373_6_gram0_run0_eq (run_from_eq row1373Orientation.signs 8 14 0xa195a865a2658265918431848431403195a865a8a8653184a49391439381843165a8a86531849143a0729381 box1373_6_gram0_run8_eq (run_from_eq row1373Orientation.signs 8 6 0xa195a865a2658265918431848431403195a865a8a8653184a4939143 box1373_6_gram0_run16_eq (box1373_6_gram0_run24_eq)))

private def box1373_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram0_run24 0 0 0 5 (113065928756824) false).map Grid.toRows)
private def box1373_6_gram0_left : Option (Grid 12) := box1373_6_gram0_leftRows.map Grid.ofRows
private theorem box1373_6_gram0_left_eq : splitChild? row1373Orientation.signs box1373_6_gram0_run24 0 0 0 5 (113065928756824) false = box1373_6_gram0_left := by decide +kernel

private def box1373_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram0_run24 0 0 0 5 (113065928756824) true).map Grid.toRows)
private def box1373_6_gram0_right : Option (Grid 12) := box1373_6_gram0_rightRows.map Grid.ofRows
private theorem box1373_6_gram0_right_eq : splitChild? row1373Orientation.signs box1373_6_gram0_run24 0 0 0 5 (113065928756824) true = box1373_6_gram0_right := by decide +kernel

private def box1373_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram0_left.bind (run row1373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box1373_6_gram1_run0 : Option (Grid 12) := box1373_6_gram1_run0Rows.map Grid.ofRows
private theorem box1373_6_gram1_run0_eq : (box1373_6_gram0_left.bind (run row1373Orientation.signs 1 0x2150)) = box1373_6_gram1_run0 := by decide +kernel

private theorem box1373_6_gram1_run : box1373_6_gram0_left.bind (run row1373Orientation.signs 1 0x2150) = box1373_6_gram1_run0 :=
  box1373_6_gram1_run0_eq

private def box1373_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram1_run0 0 0 3 5 (-118776694743130) false).map Grid.toRows)
private def box1373_6_gram1_left : Option (Grid 12) := box1373_6_gram1_leftRows.map Grid.ofRows
private theorem box1373_6_gram1_left_eq : splitChild? row1373Orientation.signs box1373_6_gram1_run0 0 0 3 5 (-118776694743130) false = box1373_6_gram1_left := by decide +kernel

private def box1373_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram1_run0 0 0 3 5 (-118776694743130) true).map Grid.toRows)
private def box1373_6_gram1_right : Option (Grid 12) := box1373_6_gram1_rightRows.map Grid.ofRows
private theorem box1373_6_gram1_right_eq : splitChild? row1373Orientation.signs box1373_6_gram1_run0 0 0 3 5 (-118776694743130) true = box1373_6_gram1_right := by decide +kernel

private def box1373_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram1_left.bind (run row1373Orientation.signs 8 0xa3815486a186a8656531612060535361612060535361645164306120a365615360535431))).map Grid.toRows)
private def box1373_6_gram2_run0 : Option (Grid 12) := box1373_6_gram2_run0Rows.map Grid.ofRows
private theorem box1373_6_gram2_run0_eq : (box1373_6_gram1_left.bind (run row1373Orientation.signs 8 0xa3815486a186a8656531612060535361612060535361645164306120a365615360535431)) = box1373_6_gram2_run0 := by decide +kernel

private def box1373_6_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram2_run0.bind (run row1373Orientation.signs 8 0xa3815486a186a865653161206053536161206053))).map Grid.toRows)
private def box1373_6_gram2_run8 : Option (Grid 12) := box1373_6_gram2_run8Rows.map Grid.ofRows
private theorem box1373_6_gram2_run8_eq : (box1373_6_gram2_run0.bind (run row1373Orientation.signs 8 0xa3815486a186a865653161206053536161206053)) = box1373_6_gram2_run8 := by decide +kernel

private def box1373_6_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram2_run8.bind (run row1373Orientation.signs 2 0xa3815486))).map Grid.toRows)
private def box1373_6_gram2_run16 : Option (Grid 12) := box1373_6_gram2_run16Rows.map Grid.ofRows
private theorem box1373_6_gram2_run16_eq : (box1373_6_gram2_run8.bind (run row1373Orientation.signs 2 0xa3815486)) = box1373_6_gram2_run16 := by decide +kernel

private theorem box1373_6_gram2_run : box1373_6_gram1_left.bind (run row1373Orientation.signs 18 0xa3815486a186a8656531612060535361612060535361645164306120a365615360535431) = box1373_6_gram2_run16 :=
  run_from_eq row1373Orientation.signs 8 10 0xa3815486a186a8656531612060535361612060535361645164306120a365615360535431 box1373_6_gram2_run0_eq (run_from_eq row1373Orientation.signs 8 2 0xa3815486a186a865653161206053536161206053 box1373_6_gram2_run8_eq (box1373_6_gram2_run16_eq))

private def box1373_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram2_run16 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box1373_6_gram2_left : Option (Grid 12) := box1373_6_gram2_leftRows.map Grid.ofRows
private theorem box1373_6_gram2_left_eq : splitChild? row1373Orientation.signs box1373_6_gram2_run16 0 0 0 5 (66565018421401) false = box1373_6_gram2_left := by decide +kernel

private def box1373_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram2_run16 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box1373_6_gram2_right : Option (Grid 12) := box1373_6_gram2_rightRows.map Grid.ofRows
private theorem box1373_6_gram2_right_eq : splitChild? row1373Orientation.signs box1373_6_gram2_run16 0 0 0 5 (66565018421401) true = box1373_6_gram2_right := by decide +kernel

private def box1373_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram2_left.bind (run row1373Orientation.signs 8 0xa06565a1a561a0516531612061a5a165a174a163605365315021a4507150215071206120a065a063605350212150))).map Grid.toRows)
private def box1373_6_gram3_run0 : Option (Grid 12) := box1373_6_gram3_run0Rows.map Grid.ofRows
private theorem box1373_6_gram3_run0_eq : (box1373_6_gram2_left.bind (run row1373Orientation.signs 8 0xa06565a1a561a0516531612061a5a165a174a163605365315021a4507150215071206120a065a063605350212150)) = box1373_6_gram3_run0 := by decide +kernel

private def box1373_6_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram3_run0.bind (run row1373Orientation.signs 8 0xa06565a1a561a0516531612061a5a165a174a163605365315021a4507150))).map Grid.toRows)
private def box1373_6_gram3_run8 : Option (Grid 12) := box1373_6_gram3_run8Rows.map Grid.ofRows
private theorem box1373_6_gram3_run8_eq : (box1373_6_gram3_run0.bind (run row1373Orientation.signs 8 0xa06565a1a561a0516531612061a5a165a174a163605365315021a4507150)) = box1373_6_gram3_run8 := by decide +kernel

private def box1373_6_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram3_run8.bind (run row1373Orientation.signs 7 0xa06565a1a561a0516531612061a5))).map Grid.toRows)
private def box1373_6_gram3_run16 : Option (Grid 12) := box1373_6_gram3_run16Rows.map Grid.ofRows
private theorem box1373_6_gram3_run16_eq : (box1373_6_gram3_run8.bind (run row1373Orientation.signs 7 0xa06565a1a561a0516531612061a5)) = box1373_6_gram3_run16 := by decide +kernel

private theorem box1373_6_gram3_run : box1373_6_gram2_left.bind (run row1373Orientation.signs 23 0xa06565a1a561a0516531612061a5a165a174a163605365315021a4507150215071206120a065a063605350212150) = box1373_6_gram3_run16 :=
  run_from_eq row1373Orientation.signs 8 15 0xa06565a1a561a0516531612061a5a165a174a163605365315021a4507150215071206120a065a063605350212150 box1373_6_gram3_run0_eq (run_from_eq row1373Orientation.signs 8 7 0xa06565a1a561a0516531612061a5a165a174a163605365315021a4507150 box1373_6_gram3_run8_eq (box1373_6_gram3_run16_eq))

def box1373_6_gram3 : Tree 12 := .close 23 0xa06565a1a561a0516531612061a5a165a174a163605365315021a4507150215071206120a065a063605350212150
private theorem box1373_6_gram3_checked : box1373_6_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box1373_6_gram3_run (by decide +kernel)

private def box1373_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram2_right.bind (run row1373Orientation.signs 8 0xa6516531a174718371637643a451645154317685a1653165a194875353616531a4506120a0636053))).map Grid.toRows)
private def box1373_6_gram4_run0 : Option (Grid 12) := box1373_6_gram4_run0Rows.map Grid.ofRows
private theorem box1373_6_gram4_run0_eq : (box1373_6_gram2_right.bind (run row1373Orientation.signs 8 0xa6516531a174718371637643a451645154317685a1653165a194875353616531a4506120a0636053)) = box1373_6_gram4_run0 := by decide +kernel

private def box1373_6_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram4_run0.bind (run row1373Orientation.signs 8 0xa6516531a174718371637643a451645154317685a1653165))).map Grid.toRows)
private def box1373_6_gram4_run8 : Option (Grid 12) := box1373_6_gram4_run8Rows.map Grid.ofRows
private theorem box1373_6_gram4_run8_eq : (box1373_6_gram4_run0.bind (run row1373Orientation.signs 8 0xa6516531a174718371637643a451645154317685a1653165)) = box1373_6_gram4_run8 := by decide +kernel

private def box1373_6_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram4_run8.bind (run row1373Orientation.signs 4 0xa6516531a1747183))).map Grid.toRows)
private def box1373_6_gram4_run16 : Option (Grid 12) := box1373_6_gram4_run16Rows.map Grid.ofRows
private theorem box1373_6_gram4_run16_eq : (box1373_6_gram4_run8.bind (run row1373Orientation.signs 4 0xa6516531a1747183)) = box1373_6_gram4_run16 := by decide +kernel

private theorem box1373_6_gram4_run : box1373_6_gram2_right.bind (run row1373Orientation.signs 20 0xa6516531a174718371637643a451645154317685a1653165a194875353616531a4506120a0636053) = box1373_6_gram4_run16 :=
  run_from_eq row1373Orientation.signs 8 12 0xa6516531a174718371637643a451645154317685a1653165a194875353616531a4506120a0636053 box1373_6_gram4_run0_eq (run_from_eq row1373Orientation.signs 8 4 0xa6516531a174718371637643a451645154317685a1653165 box1373_6_gram4_run8_eq (box1373_6_gram4_run16_eq))

def box1373_6_gram4 : Tree 12 := .close 20 0xa6516531a174718371637643a451645154317685a1653165a194875353616531a4506120a0636053
private theorem box1373_6_gram4_checked : box1373_6_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box1373_6_gram4_run (by decide +kernel)

def box1373_6_gram2 : Tree 12 := .split 18 0xa3815486a186a8656531612060535361612060535361645164306120a365615360535431 0 5 (66565018421401) box1373_6_gram3 box1373_6_gram4
private theorem box1373_6_gram2_checked : box1373_6_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box1373_6_gram2_run box1373_6_gram2_left_eq box1373_6_gram2_right_eq box1373_6_gram3_checked box1373_6_gram4_checked

private def box1373_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram1_right.bind (run row1373Orientation.signs 2 0xa3855483))).map Grid.toRows)
private def box1373_6_gram5_run0 : Option (Grid 12) := box1373_6_gram5_run0Rows.map Grid.ofRows
private theorem box1373_6_gram5_run0_eq : (box1373_6_gram1_right.bind (run row1373Orientation.signs 2 0xa3855483)) = box1373_6_gram5_run0 := by decide +kernel

private theorem box1373_6_gram5_run : box1373_6_gram1_right.bind (run row1373Orientation.signs 2 0xa3855483) = box1373_6_gram5_run0 :=
  box1373_6_gram5_run0_eq

private def box1373_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram5_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box1373_6_gram5_left : Option (Grid 12) := box1373_6_gram5_leftRows.map Grid.ofRows
private theorem box1373_6_gram5_left_eq : splitChild? row1373Orientation.signs box1373_6_gram5_run0 0 0 0 5 (66565018421401) false = box1373_6_gram5_left := by decide +kernel

private def box1373_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram5_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box1373_6_gram5_right : Option (Grid 12) := box1373_6_gram5_rightRows.map Grid.ofRows
private theorem box1373_6_gram5_right_eq : splitChild? row1373Orientation.signs box1373_6_gram5_run0 0 0 0 5 (66565018421401) true = box1373_6_gram5_right := by decide +kernel

private def box1373_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram5_left.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a281715021506120321061a881755384a1748753a453603250215470715021503210a37553846152502154702150502121507120405150212150))).map Grid.toRows)
private def box1373_6_gram6_run0 : Option (Grid 12) := box1373_6_gram6_run0Rows.map Grid.ofRows
private theorem box1373_6_gram6_run0_eq : (box1373_6_gram5_left.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a281715021506120321061a881755384a1748753a453603250215470715021503210a37553846152502154702150502121507120405150212150)) = box1373_6_gram6_run0 := by decide +kernel

private def box1373_6_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram6_run0.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a281715021506120321061a881755384a1748753a453603250215470715021503210a375538461525021))).map Grid.toRows)
private def box1373_6_gram6_run8 : Option (Grid 12) := box1373_6_gram6_run8Rows.map Grid.ofRows
private theorem box1373_6_gram6_run8_eq : (box1373_6_gram6_run0.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a281715021506120321061a881755384a1748753a453603250215470715021503210a375538461525021)) = box1373_6_gram6_run8 := by decide +kernel

private def box1373_6_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram6_run8.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a281715021506120321061a881755384a1748753a45360325021))).map Grid.toRows)
private def box1373_6_gram6_run16 : Option (Grid 12) := box1373_6_gram6_run16Rows.map Grid.ofRows
private theorem box1373_6_gram6_run16_eq : (box1373_6_gram6_run8.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a281715021506120321061a881755384a1748753a45360325021)) = box1373_6_gram6_run16 := by decide +kernel

private def box1373_6_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram6_run16.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a2817150215061203210))).map Grid.toRows)
private def box1373_6_gram6_run24 : Option (Grid 12) := box1373_6_gram6_run24Rows.map Grid.ofRows
private theorem box1373_6_gram6_run24_eq : (box1373_6_gram6_run16.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a2817150215061203210)) = box1373_6_gram6_run24 := by decide +kernel

private def box1373_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram6_run24.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753))).map Grid.toRows)
private def box1373_6_gram6_run32 : Option (Grid 12) := box1373_6_gram6_run32Rows.map Grid.ofRows
private theorem box1373_6_gram6_run32_eq : (box1373_6_gram6_run24.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753)) = box1373_6_gram6_run32 := by decide +kernel

private def box1373_6_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram6_run32.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450))).map Grid.toRows)
private def box1373_6_gram6_run40 : Option (Grid 12) := box1373_6_gram6_run40Rows.map Grid.ofRows
private theorem box1373_6_gram6_run40_eq : (box1373_6_gram6_run32.bind (run row1373Orientation.signs 8 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450)) = box1373_6_gram6_run40 := by decide +kernel

private def box1373_6_gram6_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram6_run40.bind (run row1373Orientation.signs 6 0xa062605265a1a251a1506120))).map Grid.toRows)
private def box1373_6_gram6_run48 : Option (Grid 12) := box1373_6_gram6_run48Rows.map Grid.ofRows
private theorem box1373_6_gram6_run48_eq : (box1373_6_gram6_run40.bind (run row1373Orientation.signs 6 0xa062605265a1a251a1506120)) = box1373_6_gram6_run48 := by decide +kernel

private theorem box1373_6_gram6_run : box1373_6_gram5_left.bind (run row1373Orientation.signs 54 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a281715021506120321061a881755384a1748753a453603250215470715021503210a37553846152502154702150502121507120405150212150) = box1373_6_gram6_run48 :=
  run_from_eq row1373Orientation.signs 8 46 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a281715021506120321061a881755384a1748753a453603250215470715021503210a37553846152502154702150502121507120405150212150 box1373_6_gram6_run0_eq (run_from_eq row1373Orientation.signs 8 38 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a281715021506120321061a881755384a1748753a453603250215470715021503210a375538461525021 box1373_6_gram6_run8_eq (run_from_eq row1373Orientation.signs 8 30 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a281715021506120321061a881755384a1748753a45360325021 box1373_6_gram6_run16_eq (run_from_eq row1373Orientation.signs 8 22 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a2817150215061203210 box1373_6_gram6_run24_eq (run_from_eq row1373Orientation.signs 8 14 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753 box1373_6_gram6_run32_eq (run_from_eq row1373Orientation.signs 8 6 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450 box1373_6_gram6_run40_eq (box1373_6_gram6_run48_eq))))))

def box1373_6_gram6 : Tree 12 := .close 54 0xa062605265a1a251a150612060a7a174a0626032a281a0515021a450321076a840a7a18682a58175a1748753a062a0526032a281715021506120321061a881755384a1748753a453603250215470715021503210a37553846152502154702150502121507120405150212150
private theorem box1373_6_gram6_checked : box1373_6_gram6.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box1373_6_gram6_run (by decide +kernel)

private theorem box1373_6_gram7_run : box1373_6_gram5_right.bind (run row1373Orientation.signs 0 0x0) = box1373_6_gram5_right :=
  run_from_zero row1373Orientation.signs 0 box1373_6_gram5_right

private def box1373_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram5_right 0 0 3 5 (-77765401745609) false).map Grid.toRows)
private def box1373_6_gram7_left : Option (Grid 12) := box1373_6_gram7_leftRows.map Grid.ofRows
private theorem box1373_6_gram7_left_eq : splitChild? row1373Orientation.signs box1373_6_gram5_right 0 0 3 5 (-77765401745609) false = box1373_6_gram7_left := by decide +kernel

private def box1373_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram5_right 0 0 3 5 (-77765401745609) true).map Grid.toRows)
private def box1373_6_gram7_right : Option (Grid 12) := box1373_6_gram7_rightRows.map Grid.ofRows
private theorem box1373_6_gram7_right_eq : splitChild? row1373Orientation.signs box1373_6_gram5_right 0 0 3 5 (-77765401745609) true = box1373_6_gram7_right := by decide +kernel

private def box1373_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram7_left.bind (run row1373Orientation.signs 8 0x406364a764816430612076a8a487a1948753a45361536053))).map Grid.toRows)
private def box1373_6_gram8_run0 : Option (Grid 12) := box1373_6_gram8_run0Rows.map Grid.ofRows
private theorem box1373_6_gram8_run0_eq : (box1373_6_gram7_left.bind (run row1373Orientation.signs 8 0x406364a764816430612076a8a487a1948753a45361536053)) = box1373_6_gram8_run0 := by decide +kernel

private def box1373_6_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram8_run0.bind (run row1373Orientation.signs 4 0x406364a764816430))).map Grid.toRows)
private def box1373_6_gram8_run8 : Option (Grid 12) := box1373_6_gram8_run8Rows.map Grid.ofRows
private theorem box1373_6_gram8_run8_eq : (box1373_6_gram8_run0.bind (run row1373Orientation.signs 4 0x406364a764816430)) = box1373_6_gram8_run8 := by decide +kernel

private theorem box1373_6_gram8_run : box1373_6_gram7_left.bind (run row1373Orientation.signs 12 0x406364a764816430612076a8a487a1948753a45361536053) = box1373_6_gram8_run8 :=
  run_from_eq row1373Orientation.signs 8 4 0x406364a764816430612076a8a487a1948753a45361536053 box1373_6_gram8_run0_eq (box1373_6_gram8_run8_eq)

private def box1373_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram8_run8 0 0 0 5 (89815473589112) false).map Grid.toRows)
private def box1373_6_gram8_left : Option (Grid 12) := box1373_6_gram8_leftRows.map Grid.ofRows
private theorem box1373_6_gram8_left_eq : splitChild? row1373Orientation.signs box1373_6_gram8_run8 0 0 0 5 (89815473589112) false = box1373_6_gram8_left := by decide +kernel

private def box1373_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram8_run8 0 0 0 5 (89815473589112) true).map Grid.toRows)
private def box1373_6_gram8_right : Option (Grid 12) := box1373_6_gram8_rightRows.map Grid.ofRows
private theorem box1373_6_gram8_right_eq : splitChild? row1373Orientation.signs box1373_6_gram8_run8 0 0 0 5 (89815473589112) true = box1373_6_gram8_right := by decide +kernel

private def box1373_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram8_left.bind (run row1373Orientation.signs 3 0x715071202150))).map Grid.toRows)
private def box1373_6_gram9_run0 : Option (Grid 12) := box1373_6_gram9_run0Rows.map Grid.ofRows
private theorem box1373_6_gram9_run0_eq : (box1373_6_gram8_left.bind (run row1373Orientation.signs 3 0x715071202150)) = box1373_6_gram9_run0 := by decide +kernel

private theorem box1373_6_gram9_run : box1373_6_gram8_left.bind (run row1373Orientation.signs 3 0x715071202150) = box1373_6_gram9_run0 :=
  box1373_6_gram9_run0_eq

private def box1373_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram9_run0 0 0 3 5 (-98271048244370) false).map Grid.toRows)
private def box1373_6_gram9_left : Option (Grid 12) := box1373_6_gram9_leftRows.map Grid.ofRows
private theorem box1373_6_gram9_left_eq : splitChild? row1373Orientation.signs box1373_6_gram9_run0 0 0 3 5 (-98271048244370) false = box1373_6_gram9_left := by decide +kernel

private def box1373_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_6_gram9_run0 0 0 3 5 (-98271048244370) true).map Grid.toRows)
private def box1373_6_gram9_right : Option (Grid 12) := box1373_6_gram9_rightRows.map Grid.ofRows
private theorem box1373_6_gram9_right_eq : splitChild? row1373Orientation.signs box1373_6_gram9_run0 0 0 3 5 (-98271048244370) true = box1373_6_gram9_right := by decide +kernel

private def box1373_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram9_left.bind (run row1373Orientation.signs 8 0x605265a1612060a7a1747183a062a251a05161a8a1868175a17471838673612076a8a4878175875376536053))).map Grid.toRows)
private def box1373_6_gram10_run0 : Option (Grid 12) := box1373_6_gram10_run0Rows.map Grid.ofRows
private theorem box1373_6_gram10_run0_eq : (box1373_6_gram9_left.bind (run row1373Orientation.signs 8 0x605265a1612060a7a1747183a062a251a05161a8a1868175a17471838673612076a8a4878175875376536053)) = box1373_6_gram10_run0 := by decide +kernel

private def box1373_6_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram10_run0.bind (run row1373Orientation.signs 8 0x605265a1612060a7a1747183a062a251a05161a8a1868175a1747183))).map Grid.toRows)
private def box1373_6_gram10_run8 : Option (Grid 12) := box1373_6_gram10_run8Rows.map Grid.ofRows
private theorem box1373_6_gram10_run8_eq : (box1373_6_gram10_run0.bind (run row1373Orientation.signs 8 0x605265a1612060a7a1747183a062a251a05161a8a1868175a1747183)) = box1373_6_gram10_run8 := by decide +kernel

private def box1373_6_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram10_run8.bind (run row1373Orientation.signs 6 0x605265a1612060a7a1747183))).map Grid.toRows)
private def box1373_6_gram10_run16 : Option (Grid 12) := box1373_6_gram10_run16Rows.map Grid.ofRows
private theorem box1373_6_gram10_run16_eq : (box1373_6_gram10_run8.bind (run row1373Orientation.signs 6 0x605265a1612060a7a1747183)) = box1373_6_gram10_run16 := by decide +kernel

private theorem box1373_6_gram10_run : box1373_6_gram9_left.bind (run row1373Orientation.signs 22 0x605265a1612060a7a1747183a062a251a05161a8a1868175a17471838673612076a8a4878175875376536053) = box1373_6_gram10_run16 :=
  run_from_eq row1373Orientation.signs 8 14 0x605265a1612060a7a1747183a062a251a05161a8a1868175a17471838673612076a8a4878175875376536053 box1373_6_gram10_run0_eq (run_from_eq row1373Orientation.signs 8 6 0x605265a1612060a7a1747183a062a251a05161a8a1868175a1747183 box1373_6_gram10_run8_eq (box1373_6_gram10_run16_eq))

def box1373_6_gram10 : Tree 12 := .close 22 0x605265a1612060a7a1747183a062a251a05161a8a1868175a17471838673612076a8a4878175875376536053
private theorem box1373_6_gram10_checked : box1373_6_gram10.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box1373_6_gram10_run (by decide +kernel)

private def box1373_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753))).map Grid.toRows)
private def box1373_6_gram11_run0 : Option (Grid 12) := box1373_6_gram11_run0Rows.map Grid.ofRows
private theorem box1373_6_gram11_run0_eq : (box1373_6_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753)) = box1373_6_gram11_run0 := by decide +kernel

private theorem box1373_6_gram11_run : box1373_6_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753) = box1373_6_gram11_run0 :=
  box1373_6_gram11_run0_eq

def box1373_6_gram11 : Tree 12 := .close 2 0xa4878753
private theorem box1373_6_gram11_checked : box1373_6_gram11.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box1373_6_gram11_run (by decide +kernel)

def box1373_6_gram9 : Tree 12 := .split 3 0x715071202150 3 5 (-98271048244370) box1373_6_gram10 box1373_6_gram11
private theorem box1373_6_gram9_checked : box1373_6_gram9.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box1373_6_gram9_run box1373_6_gram9_left_eq box1373_6_gram9_right_eq box1373_6_gram10_checked box1373_6_gram11_checked

private def box1373_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram8_right.bind (run row1373Orientation.signs 8 0x605260424251405165a054704270541040a7a08680a5a074406380436043a05140515470643040a7a0848053a182a062a281405154702150))).map Grid.toRows)
private def box1373_6_gram12_run0 : Option (Grid 12) := box1373_6_gram12_run0Rows.map Grid.ofRows
private theorem box1373_6_gram12_run0_eq : (box1373_6_gram8_right.bind (run row1373Orientation.signs 8 0x605260424251405165a054704270541040a7a08680a5a074406380436043a05140515470643040a7a0848053a182a062a281405154702150)) = box1373_6_gram12_run0 := by decide +kernel

private def box1373_6_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram12_run0.bind (run row1373Orientation.signs 8 0x605260424251405165a054704270541040a7a08680a5a074406380436043a05140515470643040a7))).map Grid.toRows)
private def box1373_6_gram12_run8 : Option (Grid 12) := box1373_6_gram12_run8Rows.map Grid.ofRows
private theorem box1373_6_gram12_run8_eq : (box1373_6_gram12_run0.bind (run row1373Orientation.signs 8 0x605260424251405165a054704270541040a7a08680a5a074406380436043a05140515470643040a7)) = box1373_6_gram12_run8 := by decide +kernel

private def box1373_6_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram12_run8.bind (run row1373Orientation.signs 8 0x605260424251405165a054704270541040a7a08680a5a074))).map Grid.toRows)
private def box1373_6_gram12_run16 : Option (Grid 12) := box1373_6_gram12_run16Rows.map Grid.ofRows
private theorem box1373_6_gram12_run16_eq : (box1373_6_gram12_run8.bind (run row1373Orientation.signs 8 0x605260424251405165a054704270541040a7a08680a5a074)) = box1373_6_gram12_run16 := by decide +kernel

private def box1373_6_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram12_run16.bind (run row1373Orientation.signs 4 0x6052604242514051))).map Grid.toRows)
private def box1373_6_gram12_run24 : Option (Grid 12) := box1373_6_gram12_run24Rows.map Grid.ofRows
private theorem box1373_6_gram12_run24_eq : (box1373_6_gram12_run16.bind (run row1373Orientation.signs 4 0x6052604242514051)) = box1373_6_gram12_run24 := by decide +kernel

private theorem box1373_6_gram12_run : box1373_6_gram8_right.bind (run row1373Orientation.signs 28 0x605260424251405165a054704270541040a7a08680a5a074406380436043a05140515470643040a7a0848053a182a062a281405154702150) = box1373_6_gram12_run24 :=
  run_from_eq row1373Orientation.signs 8 20 0x605260424251405165a054704270541040a7a08680a5a074406380436043a05140515470643040a7a0848053a182a062a281405154702150 box1373_6_gram12_run0_eq (run_from_eq row1373Orientation.signs 8 12 0x605260424251405165a054704270541040a7a08680a5a074406380436043a05140515470643040a7 box1373_6_gram12_run8_eq (run_from_eq row1373Orientation.signs 8 4 0x605260424251405165a054704270541040a7a08680a5a074 box1373_6_gram12_run16_eq (box1373_6_gram12_run24_eq)))

def box1373_6_gram12 : Tree 12 := .close 28 0x605260424251405165a054704270541040a7a08680a5a074406380436043a05140515470643040a7a0848053a182a062a281405154702150
private theorem box1373_6_gram12_checked : box1373_6_gram12.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box1373_6_gram12_run (by decide +kernel)

def box1373_6_gram8 : Tree 12 := .split 12 0x406364a764816430612076a8a487a1948753a45361536053 0 5 (89815473589112) box1373_6_gram9 box1373_6_gram12
private theorem box1373_6_gram8_checked : box1373_6_gram8.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box1373_6_gram8_run box1373_6_gram8_left_eq box1373_6_gram8_right_eq box1373_6_gram9_checked box1373_6_gram12_checked

private def box1373_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram7_right.bind (run row1373Orientation.signs 2 0x80748753))).map Grid.toRows)
private def box1373_6_gram13_run0 : Option (Grid 12) := box1373_6_gram13_run0Rows.map Grid.ofRows
private theorem box1373_6_gram13_run0_eq : (box1373_6_gram7_right.bind (run row1373Orientation.signs 2 0x80748753)) = box1373_6_gram13_run0 := by decide +kernel

private theorem box1373_6_gram13_run : box1373_6_gram7_right.bind (run row1373Orientation.signs 2 0x80748753) = box1373_6_gram13_run0 :=
  box1373_6_gram13_run0_eq

def box1373_6_gram13 : Tree 12 := .close 2 0x80748753
private theorem box1373_6_gram13_checked : box1373_6_gram13.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box1373_6_gram13_run (by decide +kernel)

def box1373_6_gram7 : Tree 12 := .split 0 0x0 3 5 (-77765401745609) box1373_6_gram8 box1373_6_gram13
private theorem box1373_6_gram7_checked : box1373_6_gram7.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box1373_6_gram7_run box1373_6_gram7_left_eq box1373_6_gram7_right_eq box1373_6_gram8_checked box1373_6_gram13_checked

def box1373_6_gram5 : Tree 12 := .split 2 0xa3855483 0 5 (66565018421401) box1373_6_gram6 box1373_6_gram7
private theorem box1373_6_gram5_checked : box1373_6_gram5.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box1373_6_gram5_run box1373_6_gram5_left_eq box1373_6_gram5_right_eq box1373_6_gram6_checked box1373_6_gram7_checked

def box1373_6_gram1 : Tree 12 := .split 1 0x2150 3 5 (-118776694743130) box1373_6_gram2 box1373_6_gram5
private theorem box1373_6_gram1_checked : box1373_6_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_6_gram1_run box1373_6_gram1_left_eq box1373_6_gram1_right_eq box1373_6_gram2_checked box1373_6_gram5_checked

private def box1373_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram0_right.bind (run row1373Orientation.signs 8 0x80648673874380434081405176808460864050a864a760a780a5a0846083a06360537643405164805370643050a8a48780a5a385a3655384a0846083605280514051547053708750))).map Grid.toRows)
private def box1373_6_gram14_run0 : Option (Grid 12) := box1373_6_gram14_run0Rows.map Grid.ofRows
private theorem box1373_6_gram14_run0_eq : (box1373_6_gram0_right.bind (run row1373Orientation.signs 8 0x80648673874380434081405176808460864050a864a760a780a5a0846083a06360537643405164805370643050a8a48780a5a385a3655384a0846083605280514051547053708750)) = box1373_6_gram14_run0 := by decide +kernel

private def box1373_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram14_run0.bind (run row1373Orientation.signs 8 0x80648673874380434081405176808460864050a864a760a780a5a0846083a06360537643405164805370643050a8a48780a5a385a3655384))).map Grid.toRows)
private def box1373_6_gram14_run8 : Option (Grid 12) := box1373_6_gram14_run8Rows.map Grid.ofRows
private theorem box1373_6_gram14_run8_eq : (box1373_6_gram14_run0.bind (run row1373Orientation.signs 8 0x80648673874380434081405176808460864050a864a760a780a5a0846083a06360537643405164805370643050a8a48780a5a385a3655384)) = box1373_6_gram14_run8 := by decide +kernel

private def box1373_6_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram14_run8.bind (run row1373Orientation.signs 8 0x80648673874380434081405176808460864050a864a760a780a5a0846083a0636053764340516480))).map Grid.toRows)
private def box1373_6_gram14_run16 : Option (Grid 12) := box1373_6_gram14_run16Rows.map Grid.ofRows
private theorem box1373_6_gram14_run16_eq : (box1373_6_gram14_run8.bind (run row1373Orientation.signs 8 0x80648673874380434081405176808460864050a864a760a780a5a0846083a0636053764340516480)) = box1373_6_gram14_run16 := by decide +kernel

private def box1373_6_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram14_run16.bind (run row1373Orientation.signs 8 0x80648673874380434081405176808460864050a864a760a7))).map Grid.toRows)
private def box1373_6_gram14_run24 : Option (Grid 12) := box1373_6_gram14_run24Rows.map Grid.ofRows
private theorem box1373_6_gram14_run24_eq : (box1373_6_gram14_run16.bind (run row1373Orientation.signs 8 0x80648673874380434081405176808460864050a864a760a7)) = box1373_6_gram14_run24 := by decide +kernel

private def box1373_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_6_gram14_run24.bind (run row1373Orientation.signs 4 0x8064867387438043))).map Grid.toRows)
private def box1373_6_gram14_run32 : Option (Grid 12) := box1373_6_gram14_run32Rows.map Grid.ofRows
private theorem box1373_6_gram14_run32_eq : (box1373_6_gram14_run24.bind (run row1373Orientation.signs 4 0x8064867387438043)) = box1373_6_gram14_run32 := by decide +kernel

private theorem box1373_6_gram14_run : box1373_6_gram0_right.bind (run row1373Orientation.signs 36 0x80648673874380434081405176808460864050a864a760a780a5a0846083a06360537643405164805370643050a8a48780a5a385a3655384a0846083605280514051547053708750) = box1373_6_gram14_run32 :=
  run_from_eq row1373Orientation.signs 8 28 0x80648673874380434081405176808460864050a864a760a780a5a0846083a06360537643405164805370643050a8a48780a5a385a3655384a0846083605280514051547053708750 box1373_6_gram14_run0_eq (run_from_eq row1373Orientation.signs 8 20 0x80648673874380434081405176808460864050a864a760a780a5a0846083a06360537643405164805370643050a8a48780a5a385a3655384 box1373_6_gram14_run8_eq (run_from_eq row1373Orientation.signs 8 12 0x80648673874380434081405176808460864050a864a760a780a5a0846083a0636053764340516480 box1373_6_gram14_run16_eq (run_from_eq row1373Orientation.signs 8 4 0x80648673874380434081405176808460864050a864a760a7 box1373_6_gram14_run24_eq (box1373_6_gram14_run32_eq))))

def box1373_6_gram14 : Tree 12 := .close 36 0x80648673874380434081405176808460864050a864a760a780a5a0846083a06360537643405164805370643050a8a48780a5a385a3655384a0846083605280514051547053708750
private theorem box1373_6_gram14_checked : box1373_6_gram14.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box1373_6_gram14_run (by decide +kernel)

def box1373_6_gram0 : Tree 12 := .split 30 0xa195a865a2658265918431848431403195a865a8a8653184a49391439381843165a8a86531849143a0729381843165a8a286a8653184658284313180 0 5 (113065928756824) box1373_6_gram1 box1373_6_gram14
private theorem box1373_6_gram0_checked : box1373_6_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_6_start = true :=
  Tree.checkToFrom_split_eq box1373_6_gram0_run box1373_6_gram0_left_eq box1373_6_gram0_right_eq box1373_6_gram1_checked box1373_6_gram14_checked

def box1373_6 : CoherenceTree 12 := .box box1373_6_gram0

theorem box1373_6_checked : box1373_6.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box1373_6_gram0)
    box1373_6_start_eq box1373_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
