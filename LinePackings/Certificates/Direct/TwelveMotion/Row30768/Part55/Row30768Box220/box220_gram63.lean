module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.Bounds

/-! # Motion replay on coherence interval 220
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box220_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram49_right.bind (run (encodedSigns sides) 8 0x71546381753175908195918390838053819580959183a0535041403181957394918398534351))).map Grid.toRows)
private def box220_gram63_run0 : Option (Grid 12) := box220_gram63_run0Rows.map Grid.ofRows
private theorem box220_gram63_run0_eq : (box220_gram49_right.bind (run (encodedSigns sides) 8 0x71546381753175908195918390838053819580959183a0535041403181957394918398534351)) = box220_gram63_run0 := by decide +kernel

private def box220_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram63_run0.bind (run (encodedSigns sides) 8 0x71546381753175908195918390838053819580959183))).map Grid.toRows)
private def box220_gram63_run8 : Option (Grid 12) := box220_gram63_run8Rows.map Grid.ofRows
private theorem box220_gram63_run8_eq : (box220_gram63_run0.bind (run (encodedSigns sides) 8 0x71546381753175908195918390838053819580959183)) = box220_gram63_run8 := by decide +kernel

private def box220_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram63_run8.bind (run (encodedSigns sides) 3 0x715463817531))).map Grid.toRows)
private def box220_gram63_run16 : Option (Grid 12) := box220_gram63_run16Rows.map Grid.ofRows
private theorem box220_gram63_run16_eq : (box220_gram63_run8.bind (run (encodedSigns sides) 3 0x715463817531)) = box220_gram63_run16 := by decide +kernel

private theorem box220_gram63_run : box220_gram49_right.bind (run (encodedSigns sides) 19 0x71546381753175908195918390838053819580959183a0535041403181957394918398534351) = box220_gram63_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x71546381753175908195918390838053819580959183a0535041403181957394918398534351 box220_gram63_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x71546381753175908195918390838053819580959183 box220_gram63_run8_eq (box220_gram63_run16_eq))

private def box220_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram63_run16 0 0 1 3 (49391679708381) false).map Grid.toRows)
private def box220_gram63_left : Option (Grid 12) := box220_gram63_leftRows.map Grid.ofRows
private theorem box220_gram63_left_eq : splitChild? (encodedSigns sides) box220_gram63_run16 0 0 1 3 (49391679708381) false = box220_gram63_left := by decide +kernel

private def box220_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram63_run16 0 0 1 3 (49391679708381) true).map Grid.toRows)
private def box220_gram63_right : Option (Grid 12) := box220_gram63_rightRows.map Grid.ofRows
private theorem box220_gram63_right_eq : splitChild? (encodedSigns sides) box220_gram63_run16 0 0 1 3 (49391679708381) true = box220_gram63_right := by decide +kernel

private def box220_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram63_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box220_gram64_run0 : Option (Grid 12) := box220_gram64_run0Rows.map Grid.ofRows
private theorem box220_gram64_run0_eq : (box220_gram63_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a7318731753165318031a13073104310)) = box220_gram64_run0 := by decide +kernel

private def box220_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram64_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a7437082638173514351))).map Grid.toRows)
private def box220_gram64_run8 : Option (Grid 12) := box220_gram64_run8Rows.map Grid.ofRows
private theorem box220_gram64_run8_eq : (box220_gram64_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a7437082638173514351)) = box220_gram64_run8 := by decide +kernel

private def box220_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram64_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574))).map Grid.toRows)
private def box220_gram64_run16 : Option (Grid 12) := box220_gram64_run16Rows.map Grid.ofRows
private theorem box220_gram64_run16_eq : (box220_gram64_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574)) = box220_gram64_run16 := by decide +kernel

private def box220_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram64_run16.bind (run (encodedSigns sides) 1 0x8762))).map Grid.toRows)
private def box220_gram64_run24 : Option (Grid 12) := box220_gram64_run24Rows.map Grid.ofRows
private theorem box220_gram64_run24_eq : (box220_gram64_run16.bind (run (encodedSigns sides) 1 0x8762)) = box220_gram64_run24 := by decide +kernel

private theorem box220_gram64_run : box220_gram63_left.bind (run (encodedSigns sides) 25 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a7318731753165318031a13073104310) = box220_gram64_run24 :=
  run_from_eq (encodedSigns sides) 8 17 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a7318731753165318031a13073104310 box220_gram64_run0_eq (run_from_eq (encodedSigns sides) 8 9 0x8762863176313170731063a581957394a574715487939153a7437082638173514351 box220_gram64_run8_eq (run_from_eq (encodedSigns sides) 8 1 0x8762863176313170731063a581957394a574 box220_gram64_run16_eq (box220_gram64_run24_eq)))

def box220_gram64 : Tree 12 := .close 25 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a7318731753165318031a13073104310
private theorem box220_gram64_checked : box220_gram64.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram63_left = true :=
  Tree.checkToFrom_close_eq box220_gram64_run (by decide +kernel)

private def box220_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram63_right.bind (run (encodedSigns sides) 8 0xa7317154753173a4a153a14343a663106081a950805363815041a73140318195739491534351))).map Grid.toRows)
private def box220_gram65_run0 : Option (Grid 12) := box220_gram65_run0Rows.map Grid.ofRows
private theorem box220_gram65_run0_eq : (box220_gram63_right.bind (run (encodedSigns sides) 8 0xa7317154753173a4a153a14343a663106081a950805363815041a73140318195739491534351)) = box220_gram65_run0 := by decide +kernel

private def box220_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram65_run0.bind (run (encodedSigns sides) 8 0xa7317154753173a4a153a14343a663106081a9508053))).map Grid.toRows)
private def box220_gram65_run8 : Option (Grid 12) := box220_gram65_run8Rows.map Grid.ofRows
private theorem box220_gram65_run8_eq : (box220_gram65_run0.bind (run (encodedSigns sides) 8 0xa7317154753173a4a153a14343a663106081a9508053)) = box220_gram65_run8 := by decide +kernel

private def box220_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram65_run8.bind (run (encodedSigns sides) 3 0xa73171547531))).map Grid.toRows)
private def box220_gram65_run16 : Option (Grid 12) := box220_gram65_run16Rows.map Grid.ofRows
private theorem box220_gram65_run16_eq : (box220_gram65_run8.bind (run (encodedSigns sides) 3 0xa73171547531)) = box220_gram65_run16 := by decide +kernel

private theorem box220_gram65_run : box220_gram63_right.bind (run (encodedSigns sides) 19 0xa7317154753173a4a153a14343a663106081a950805363815041a73140318195739491534351) = box220_gram65_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0xa7317154753173a4a153a14343a663106081a950805363815041a73140318195739491534351 box220_gram65_run0_eq (run_from_eq (encodedSigns sides) 8 3 0xa7317154753173a4a153a14343a663106081a9508053 box220_gram65_run8_eq (box220_gram65_run16_eq))

private def box220_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram65_run16 0 0 3 5 (-81782143011535) false).map Grid.toRows)
private def box220_gram65_left : Option (Grid 12) := box220_gram65_leftRows.map Grid.ofRows
private theorem box220_gram65_left_eq : splitChild? (encodedSigns sides) box220_gram65_run16 0 0 3 5 (-81782143011535) false = box220_gram65_left := by decide +kernel

private def box220_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram65_run16 0 0 3 5 (-81782143011535) true).map Grid.toRows)
private def box220_gram65_right : Option (Grid 12) := box220_gram65_rightRows.map Grid.ofRows
private theorem box220_gram65_right_eq : splitChild? (encodedSigns sides) box220_gram65_run16 0 0 3 5 (-81782143011535) true = box220_gram65_right := by decide +kernel

private def box220_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram65_left.bind (run (encodedSigns sides) 8 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a95370829451a7318731753191707394a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351))).map Grid.toRows)
private def box220_gram66_run0 : Option (Grid 12) := box220_gram66_run0Rows.map Grid.ofRows
private theorem box220_gram66_run0_eq : (box220_gram65_left.bind (run (encodedSigns sides) 8 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a95370829451a7318731753191707394a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351)) = box220_gram66_run0 := by decide +kernel

private def box220_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram66_run0.bind (run (encodedSigns sides) 8 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a95370829451a7318731753191707394a574715470829451a731873175317590a1868195))).map Grid.toRows)
private def box220_gram66_run8 : Option (Grid 12) := box220_gram66_run8Rows.map Grid.ofRows
private theorem box220_gram66_run8_eq : (box220_gram66_run0.bind (run (encodedSigns sides) 8 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a95370829451a7318731753191707394a574715470829451a731873175317590a1868195)) = box220_gram66_run8 := by decide +kernel

private def box220_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram66_run8.bind (run (encodedSigns sides) 8 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a95370829451a7318731753191707394a5747154))).map Grid.toRows)
private def box220_gram66_run16 : Option (Grid 12) := box220_gram66_run16Rows.map Grid.ofRows
private theorem box220_gram66_run16_eq : (box220_gram66_run8.bind (run (encodedSigns sides) 8 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a95370829451a7318731753191707394a5747154)) = box220_gram66_run16 := by decide +kernel

private def box220_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram66_run16.bind (run (encodedSigns sides) 8 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a9537082))).map Grid.toRows)
private def box220_gram66_run24 : Option (Grid 12) := box220_gram66_run24Rows.map Grid.ofRows
private theorem box220_gram66_run24_eq : (box220_gram66_run16.bind (run (encodedSigns sides) 8 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a9537082)) = box220_gram66_run24 := by decide +kernel

private def box220_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram66_run24.bind (run (encodedSigns sides) 8 0x7394a574715487937082638160819451a7318731a1868195a153))).map Grid.toRows)
private def box220_gram66_run32 : Option (Grid 12) := box220_gram66_run32Rows.map Grid.ofRows
private theorem box220_gram66_run32_eq : (box220_gram66_run24.bind (run (encodedSigns sides) 8 0x7394a574715487937082638160819451a7318731a1868195a153)) = box220_gram66_run32 := by decide +kernel

private def box220_gram66_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram66_run32.bind (run (encodedSigns sides) 5 0x7394a574715487937082))).map Grid.toRows)
private def box220_gram66_run40 : Option (Grid 12) := box220_gram66_run40Rows.map Grid.ofRows
private theorem box220_gram66_run40_eq : (box220_gram66_run32.bind (run (encodedSigns sides) 5 0x7394a574715487937082)) = box220_gram66_run40 := by decide +kernel

private theorem box220_gram66_run : box220_gram65_left.bind (run (encodedSigns sides) 45 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a95370829451a7318731753191707394a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351) = box220_gram66_run40 :=
  run_from_eq (encodedSigns sides) 8 37 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a95370829451a7318731753191707394a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351 box220_gram66_run0_eq (run_from_eq (encodedSigns sides) 8 29 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a95370829451a7318731753191707394a574715470829451a731873175317590a1868195 box220_gram66_run8_eq (run_from_eq (encodedSigns sides) 8 21 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a95370829451a7318731753191707394a5747154 box220_gram66_run16_eq (run_from_eq (encodedSigns sides) 8 13 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a9537082 box220_gram66_run24_eq (run_from_eq (encodedSigns sides) 8 5 0x7394a574715487937082638160819451a7318731a1868195a153 box220_gram66_run32_eq (box220_gram66_run40_eq)))))

private def box220_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram66_run40 0 0 1 3 (60007405274790) false).map Grid.toRows)
private def box220_gram66_left : Option (Grid 12) := box220_gram66_leftRows.map Grid.ofRows
private theorem box220_gram66_left_eq : splitChild? (encodedSigns sides) box220_gram66_run40 0 0 1 3 (60007405274790) false = box220_gram66_left := by decide +kernel

private def box220_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram66_run40 0 0 1 3 (60007405274790) true).map Grid.toRows)
private def box220_gram66_right : Option (Grid 12) := box220_gram66_rightRows.map Grid.ofRows
private theorem box220_gram66_right_eq : splitChild? (encodedSigns sides) box220_gram66_run40 0 0 1 3 (60007405274790) true = box220_gram66_right := by decide +kernel

private def box220_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram66_left.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a953915386724351873176316431917073106310))).map Grid.toRows)
private def box220_gram67_run0 : Option (Grid 12) := box220_gram67_run0Rows.map Grid.ofRows
private theorem box220_gram67_run0_eq : (box220_gram66_left.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a953915386724351873176316431917073106310)) = box220_gram67_run0 := by decide +kernel

private def box220_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram67_run0.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a9539153))).map Grid.toRows)
private def box220_gram67_run8 : Option (Grid 12) := box220_gram67_run8Rows.map Grid.ofRows
private theorem box220_gram67_run8_eq : (box220_gram67_run0.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a9539153)) = box220_gram67_run8 := by decide +kernel

private def box220_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram67_run8.bind (run (encodedSigns sides) 3 0x51a4a563a143))).map Grid.toRows)
private def box220_gram67_run16 : Option (Grid 12) := box220_gram67_run16Rows.map Grid.ofRows
private theorem box220_gram67_run16_eq : (box220_gram67_run8.bind (run (encodedSigns sides) 3 0x51a4a563a143)) = box220_gram67_run16 := by decide +kernel

private theorem box220_gram67_run : box220_gram66_left.bind (run (encodedSigns sides) 19 0x51a4a563a14363816531a186819563a4a893a953915386724351873176316431917073106310) = box220_gram67_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x51a4a563a14363816531a186819563a4a893a953915386724351873176316431917073106310 box220_gram67_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x51a4a563a14363816531a186819563a4a893a9539153 box220_gram67_run8_eq (box220_gram67_run16_eq))

def box220_gram67 : Tree 12 := .close 19 0x51a4a563a14363816531a186819563a4a893a953915386724351873176316431917073106310
private theorem box220_gram67_checked : box220_gram67.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram66_left = true :=
  Tree.checkToFrom_close_eq box220_gram67_run (by decide +kernel)

private def box220_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram66_right.bind (run (encodedSigns sides) 8 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394a574715491534351a731753164316310))).map Grid.toRows)
private def box220_gram68_run0 : Option (Grid 12) := box220_gram68_run0Rows.map Grid.ofRows
private theorem box220_gram68_run0_eq : (box220_gram66_right.bind (run (encodedSigns sides) 8 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394a574715491534351a731753164316310)) = box220_gram68_run0 := by decide +kernel

private def box220_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram68_run0.bind (run (encodedSigns sides) 8 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394))).map Grid.toRows)
private def box220_gram68_run8 : Option (Grid 12) := box220_gram68_run8Rows.map Grid.ofRows
private theorem box220_gram68_run8_eq : (box220_gram68_run0.bind (run (encodedSigns sides) 8 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394)) = box220_gram68_run8 := by decide +kernel

private def box220_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram68_run8.bind (run (encodedSigns sides) 8 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a7318731))).map Grid.toRows)
private def box220_gram68_run16 : Option (Grid 12) := box220_gram68_run16Rows.map Grid.ofRows
private theorem box220_gram68_run16_eq : (box220_gram68_run8.bind (run (encodedSigns sides) 8 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a7318731)) = box220_gram68_run16 := by decide +kernel

private def box220_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram68_run16.bind (run (encodedSigns sides) 8 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154))).map Grid.toRows)
private def box220_gram68_run24 : Option (Grid 12) := box220_gram68_run24Rows.map Grid.ofRows
private theorem box220_gram68_run24_eq : (box220_gram68_run16.bind (run (encodedSigns sides) 8 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154)) = box220_gram68_run24 := by decide +kernel

private def box220_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram68_run24.bind (run (encodedSigns sides) 8 0xa86565a4a564a6546583a863a5638672a6816381645187317631))).map Grid.toRows)
private def box220_gram68_run32 : Option (Grid 12) := box220_gram68_run32Rows.map Grid.ofRows
private theorem box220_gram68_run32_eq : (box220_gram68_run24.bind (run (encodedSigns sides) 8 0xa86565a4a564a6546583a863a5638672a6816381645187317631)) = box220_gram68_run32 := by decide +kernel

private def box220_gram68_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram68_run32.bind (run (encodedSigns sides) 5 0xa86565a4a564a6546583))).map Grid.toRows)
private def box220_gram68_run40 : Option (Grid 12) := box220_gram68_run40Rows.map Grid.ofRows
private theorem box220_gram68_run40_eq : (box220_gram68_run32.bind (run (encodedSigns sides) 5 0xa86565a4a564a6546583)) = box220_gram68_run40 := by decide +kernel

private theorem box220_gram68_run : box220_gram66_right.bind (run (encodedSigns sides) 45 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394a574715491534351a731753164316310) = box220_gram68_run40 :=
  run_from_eq (encodedSigns sides) 8 37 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394a574715491534351a731753164316310 box220_gram68_run0_eq (run_from_eq (encodedSigns sides) 8 29 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394 box220_gram68_run8_eq (run_from_eq (encodedSigns sides) 8 21 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a7318731 box220_gram68_run16_eq (run_from_eq (encodedSigns sides) 8 13 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154 box220_gram68_run24_eq (run_from_eq (encodedSigns sides) 8 5 0xa86565a4a564a6546583a863a5638672a6816381645187317631 box220_gram68_run32_eq (box220_gram68_run40_eq)))))

def box220_gram68 : Tree 12 := .close 45 0xa86565a4a564a6546583a863a5638672a68163816451873176316531731065a8819573a463a4a5747154a8939173a953a14370828672a731873176317531643143a6819573a463a47394a574715491534351a731753164316310
private theorem box220_gram68_checked : box220_gram68.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram66_right = true :=
  Tree.checkToFrom_close_eq box220_gram68_run (by decide +kernel)

def box220_gram66 : Tree 12 := .split 45 0x7394a574715487937082638160819451a7318731a1868195a153753191707394a5747154a893a95370829451a7318731753191707394a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351 1 3 (60007405274790) box220_gram67 box220_gram68
private theorem box220_gram66_checked : box220_gram66.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram65_left = true :=
  Tree.checkToFrom_split_eq box220_gram66_run box220_gram66_left_eq box220_gram66_right_eq box220_gram67_checked box220_gram68_checked

private def box220_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram65_right.bind (run (encodedSigns sides) 8 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893a7938793a953a153867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531))).map Grid.toRows)
private def box220_gram69_run0 : Option (Grid 12) := box220_gram69_run0Rows.map Grid.ofRows
private theorem box220_gram69_run0_eq : (box220_gram65_right.bind (run (encodedSigns sides) 8 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893a7938793a953a153867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531)) = box220_gram69_run0 := by decide +kernel

private def box220_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram69_run0.bind (run (encodedSigns sides) 8 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893a7938793a953a153867287317631753165317590631063a560a5819573a47394))).map Grid.toRows)
private def box220_gram69_run8 : Option (Grid 12) := box220_gram69_run8Rows.map Grid.ofRows
private theorem box220_gram69_run8_eq : (box220_gram69_run0.bind (run (encodedSigns sides) 8 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893a7938793a953a153867287317631753165317590631063a560a5819573a47394)) = box220_gram69_run8 := by decide +kernel

private def box220_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram69_run8.bind (run (encodedSigns sides) 8 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893a7938793a953a1538672873176317531))).map Grid.toRows)
private def box220_gram69_run16 : Option (Grid 12) := box220_gram69_run16Rows.map Grid.ofRows
private theorem box220_gram69_run16_eq : (box220_gram69_run8.bind (run (encodedSigns sides) 8 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893a7938793a953a1538672873176317531)) = box220_gram69_run16 := by decide +kernel

private def box220_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram69_run16.bind (run (encodedSigns sides) 8 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893))).map Grid.toRows)
private def box220_gram69_run24 : Option (Grid 12) := box220_gram69_run24Rows.map Grid.ofRows
private theorem box220_gram69_run24_eq : (box220_gram69_run16.bind (run (encodedSigns sides) 8 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893)) = box220_gram69_run24 := by decide +kernel

private def box220_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram69_run24.bind (run (encodedSigns sides) 7 0xa6546583a563867287a164516351))).map Grid.toRows)
private def box220_gram69_run32 : Option (Grid 12) := box220_gram69_run32Rows.map Grid.ofRows
private theorem box220_gram69_run32_eq : (box220_gram69_run24.bind (run (encodedSigns sides) 7 0xa6546583a563867287a164516351)) = box220_gram69_run32 := by decide +kernel

private theorem box220_gram69_run : box220_gram65_right.bind (run (encodedSigns sides) 39 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893a7938793a953a153867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531) = box220_gram69_run32 :=
  run_from_eq (encodedSigns sides) 8 31 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893a7938793a953a153867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531 box220_gram69_run0_eq (run_from_eq (encodedSigns sides) 8 23 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893a7938793a953a153867287317631753165317590631063a560a5819573a47394 box220_gram69_run8_eq (run_from_eq (encodedSigns sides) 8 15 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893a7938793a953a1538672873176317531 box220_gram69_run16_eq (run_from_eq (encodedSigns sides) 8 7 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893 box220_gram69_run24_eq (box220_gram69_run32_eq))))

def box220_gram69 : Tree 12 := .close 39 0xa6546583a563867287a1645163517631653165a8a18663a5a5747154a893a7938793a953a153867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531
private theorem box220_gram69_checked : box220_gram69.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram65_right = true :=
  Tree.checkToFrom_close_eq box220_gram69_run (by decide +kernel)

def box220_gram65 : Tree 12 := .split 19 0xa7317154753173a4a153a14343a663106081a950805363815041a73140318195739491534351 3 5 (-81782143011535) box220_gram66 box220_gram69
private theorem box220_gram65_checked : box220_gram65.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram63_right = true :=
  Tree.checkToFrom_split_eq box220_gram65_run box220_gram65_left_eq box220_gram65_right_eq box220_gram66_checked box220_gram69_checked

def box220_gram63 : Tree 12 := .split 19 0x71546381753175908195918390838053819580959183a0535041403181957394918398534351 1 3 (49391679708381) box220_gram64 box220_gram65
theorem box220_gram63_checked : box220_gram63.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram49_right = true :=
  Tree.checkToFrom_split_eq box220_gram63_run box220_gram63_left_eq box220_gram63_right_eq box220_gram64_checked box220_gram65_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
