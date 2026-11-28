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

private def box223_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram49_right.bind (run (encodedSigns sides) 8 0x71546381753175908195918390838053819580959183a05350414031739498534351))).map Grid.toRows)
private def box223_gram65_run0 : Option (Grid 12) := box223_gram65_run0Rows.map Grid.ofRows
private theorem box223_gram65_run0_eq : (box223_gram49_right.bind (run (encodedSigns sides) 8 0x71546381753175908195918390838053819580959183a05350414031739498534351)) = box223_gram65_run0 := by decide +kernel

private def box223_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram65_run0.bind (run (encodedSigns sides) 8 0x715463817531759081959183908380538195))).map Grid.toRows)
private def box223_gram65_run8 : Option (Grid 12) := box223_gram65_run8Rows.map Grid.ofRows
private theorem box223_gram65_run8_eq : (box223_gram65_run0.bind (run (encodedSigns sides) 8 0x715463817531759081959183908380538195)) = box223_gram65_run8 := by decide +kernel

private def box223_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram65_run8.bind (run (encodedSigns sides) 1 0x7154))).map Grid.toRows)
private def box223_gram65_run16 : Option (Grid 12) := box223_gram65_run16Rows.map Grid.ofRows
private theorem box223_gram65_run16_eq : (box223_gram65_run8.bind (run (encodedSigns sides) 1 0x7154)) = box223_gram65_run16 := by decide +kernel

private theorem box223_gram65_run : box223_gram49_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351) = box223_gram65_run16 :=
  run_from_eq (encodedSigns sides) 8 9 0x71546381753175908195918390838053819580959183a05350414031739498534351 box223_gram65_run0_eq (run_from_eq (encodedSigns sides) 8 1 0x715463817531759081959183908380538195 box223_gram65_run8_eq (box223_gram65_run16_eq))

private def box223_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram65_run16 0 0 1 3 (49545983208654) false).map Grid.toRows)
private def box223_gram65_left : Option (Grid 12) := box223_gram65_leftRows.map Grid.ofRows
private theorem box223_gram65_left_eq : splitChild? (encodedSigns sides) box223_gram65_run16 0 0 1 3 (49545983208654) false = box223_gram65_left := by decide +kernel

private def box223_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram65_run16 0 0 1 3 (49545983208654) true).map Grid.toRows)
private def box223_gram65_right : Option (Grid 12) := box223_gram65_rightRows.map Grid.ofRows
private theorem box223_gram65_right_eq : splitChild? (encodedSigns sides) box223_gram65_run16 0 0 1 3 (49545983208654) true = box223_gram65_right := by decide +kernel

private def box223_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram65_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box223_gram66_run0 : Option (Grid 12) := box223_gram66_run0Rows.map Grid.ofRows
private theorem box223_gram66_run0_eq : (box223_gram65_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310)) = box223_gram66_run0 := by decide +kernel

private def box223_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram66_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a743708263817351))).map Grid.toRows)
private def box223_gram66_run8 : Option (Grid 12) := box223_gram66_run8Rows.map Grid.ofRows
private theorem box223_gram66_run8_eq : (box223_gram66_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a743708263817351)) = box223_gram66_run8 := by decide +kernel

private def box223_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram66_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394))).map Grid.toRows)
private def box223_gram66_run16 : Option (Grid 12) := box223_gram66_run16Rows.map Grid.ofRows
private theorem box223_gram66_run16_eq : (box223_gram66_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394)) = box223_gram66_run16 := by decide +kernel

private theorem box223_gram66_run : box223_gram65_left.bind (run (encodedSigns sides) 24 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310) = box223_gram66_run16 :=
  run_from_eq (encodedSigns sides) 8 16 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310 box223_gram66_run0_eq (run_from_eq (encodedSigns sides) 8 8 0x8762863176313170731063a581957394a574715487939153a743708263817351 box223_gram66_run8_eq (box223_gram66_run16_eq))

def box223_gram66 : Tree 12 := .close 24 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310
private theorem box223_gram66_checked : box223_gram66.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram65_left = true :=
  Tree.checkToFrom_close_eq box223_gram66_run (by decide +kernel)

private def box223_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram65_right.bind (run (encodedSigns sides) 8 0x7154753173a443a663106081a731a950a05380536381504140318195739491534351))).map Grid.toRows)
private def box223_gram67_run0 : Option (Grid 12) := box223_gram67_run0Rows.map Grid.ofRows
private theorem box223_gram67_run0_eq : (box223_gram65_right.bind (run (encodedSigns sides) 8 0x7154753173a443a663106081a731a950a05380536381504140318195739491534351)) = box223_gram67_run0 := by decide +kernel

private def box223_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram67_run0.bind (run (encodedSigns sides) 8 0x7154753173a443a663106081a731a950a053))).map Grid.toRows)
private def box223_gram67_run8 : Option (Grid 12) := box223_gram67_run8Rows.map Grid.ofRows
private theorem box223_gram67_run8_eq : (box223_gram67_run0.bind (run (encodedSigns sides) 8 0x7154753173a443a663106081a731a950a053)) = box223_gram67_run8 := by decide +kernel

private def box223_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram67_run8.bind (run (encodedSigns sides) 1 0x7154))).map Grid.toRows)
private def box223_gram67_run16 : Option (Grid 12) := box223_gram67_run16Rows.map Grid.ofRows
private theorem box223_gram67_run16_eq : (box223_gram67_run8.bind (run (encodedSigns sides) 1 0x7154)) = box223_gram67_run16 := by decide +kernel

private theorem box223_gram67_run : box223_gram65_right.bind (run (encodedSigns sides) 17 0x7154753173a443a663106081a731a950a05380536381504140318195739491534351) = box223_gram67_run16 :=
  run_from_eq (encodedSigns sides) 8 9 0x7154753173a443a663106081a731a950a05380536381504140318195739491534351 box223_gram67_run0_eq (run_from_eq (encodedSigns sides) 8 1 0x7154753173a443a663106081a731a950a053 box223_gram67_run8_eq (box223_gram67_run16_eq))

private def box223_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram67_run16 0 0 3 5 (-81810067690395) false).map Grid.toRows)
private def box223_gram67_left : Option (Grid 12) := box223_gram67_leftRows.map Grid.ofRows
private theorem box223_gram67_left_eq : splitChild? (encodedSigns sides) box223_gram67_run16 0 0 3 5 (-81810067690395) false = box223_gram67_left := by decide +kernel

private def box223_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram67_run16 0 0 3 5 (-81810067690395) true).map Grid.toRows)
private def box223_gram67_right : Option (Grid 12) := box223_gram67_rightRows.map Grid.ofRows
private theorem box223_gram67_right_eq : splitChild? (encodedSigns sides) box223_gram67_run16 0 0 3 5 (-81810067690395) true = box223_gram67_right := by decide +kernel

private def box223_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram67_left.bind (run (encodedSigns sides) 8 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195a5747154a731753191707394715470829451873175317590a186819573a4a8939083a9539853a15391538053a1434351))).map Grid.toRows)
private def box223_gram68_run0 : Option (Grid 12) := box223_gram68_run0Rows.map Grid.ofRows
private theorem box223_gram68_run0_eq : (box223_gram67_left.bind (run (encodedSigns sides) 8 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195a5747154a731753191707394715470829451873175317590a186819573a4a8939083a9539853a15391538053a1434351)) = box223_gram68_run0 := by decide +kernel

private def box223_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram68_run0.bind (run (encodedSigns sides) 8 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195a5747154a731753191707394715470829451873175317590a186819573a4a893))).map Grid.toRows)
private def box223_gram68_run8 : Option (Grid 12) := box223_gram68_run8Rows.map Grid.ofRows
private theorem box223_gram68_run8_eq : (box223_gram68_run0.bind (run (encodedSigns sides) 8 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195a5747154a731753191707394715470829451873175317590a186819573a4a893)) = box223_gram68_run8 := by decide +kernel

private def box223_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram68_run8.bind (run (encodedSigns sides) 8 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195a5747154a73175319170739471547082))).map Grid.toRows)
private def box223_gram68_run16 : Option (Grid 12) := box223_gram68_run16Rows.map Grid.ofRows
private theorem box223_gram68_run16_eq : (box223_gram68_run8.bind (run (encodedSigns sides) 8 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195a5747154a73175319170739471547082)) = box223_gram68_run16 := by decide +kernel

private def box223_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram68_run16.bind (run (encodedSigns sides) 8 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195))).map Grid.toRows)
private def box223_gram68_run24 : Option (Grid 12) := box223_gram68_run24Rows.map Grid.ofRows
private theorem box223_gram68_run24_eq : (box223_gram68_run16.bind (run (encodedSigns sides) 8 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195)) = box223_gram68_run24 := by decide +kernel

private def box223_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram68_run24.bind (run (encodedSigns sides) 8 0x8793a15381957394a57471549451a73175319170a1867394a893))).map Grid.toRows)
private def box223_gram68_run32 : Option (Grid 12) := box223_gram68_run32Rows.map Grid.ofRows
private theorem box223_gram68_run32_eq : (box223_gram68_run24.bind (run (encodedSigns sides) 8 0x8793a15381957394a57471549451a73175319170a1867394a893)) = box223_gram68_run32 := by decide +kernel

private def box223_gram68_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram68_run32.bind (run (encodedSigns sides) 5 0x8793a15381957394a574))).map Grid.toRows)
private def box223_gram68_run40 : Option (Grid 12) := box223_gram68_run40Rows.map Grid.ofRows
private theorem box223_gram68_run40_eq : (box223_gram68_run32.bind (run (encodedSigns sides) 5 0x8793a15381957394a574)) = box223_gram68_run40 := by decide +kernel

private theorem box223_gram68_run : box223_gram67_left.bind (run (encodedSigns sides) 45 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195a5747154a731753191707394715470829451873175317590a186819573a4a8939083a9539853a15391538053a1434351) = box223_gram68_run40 :=
  run_from_eq (encodedSigns sides) 8 37 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195a5747154a731753191707394715470829451873175317590a186819573a4a8939083a9539853a15391538053a1434351 box223_gram68_run0_eq (run_from_eq (encodedSigns sides) 8 29 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195a5747154a731753191707394715470829451873175317590a186819573a4a893 box223_gram68_run8_eq (run_from_eq (encodedSigns sides) 8 21 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195a5747154a73175319170739471547082 box223_gram68_run16_eq (run_from_eq (encodedSigns sides) 8 13 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195 box223_gram68_run24_eq (run_from_eq (encodedSigns sides) 8 5 0x8793a15381957394a57471549451a73175319170a1867394a893 box223_gram68_run32_eq (box223_gram68_run40_eq)))))

private def box223_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram68_run40 0 0 1 3 (60138443615589) false).map Grid.toRows)
private def box223_gram68_left : Option (Grid 12) := box223_gram68_leftRows.map Grid.ofRows
private theorem box223_gram68_left_eq : splitChild? (encodedSigns sides) box223_gram68_run40 0 0 1 3 (60138443615589) false = box223_gram68_left := by decide +kernel

private def box223_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box223_gram68_run40 0 0 1 3 (60138443615589) true).map Grid.toRows)
private def box223_gram68_right : Option (Grid 12) := box223_gram68_rightRows.map Grid.ofRows
private theorem box223_gram68_right_eq : splitChild? (encodedSigns sides) box223_gram68_run40 0 0 1 3 (60138443615589) true = box223_gram68_right := by decide +kernel

private def box223_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram68_left.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a95391538053a143867243515041a73187317631753164318031403173106310))).map Grid.toRows)
private def box223_gram69_run0 : Option (Grid 12) := box223_gram69_run0Rows.map Grid.ofRows
private theorem box223_gram69_run0_eq : (box223_gram68_left.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a95391538053a143867243515041a73187317631753164318031403173106310)) = box223_gram69_run0 := by decide +kernel

private def box223_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram69_run0.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a95391538053a143867243515041a731))).map Grid.toRows)
private def box223_gram69_run8 : Option (Grid 12) := box223_gram69_run8Rows.map Grid.ofRows
private theorem box223_gram69_run8_eq : (box223_gram69_run0.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a95391538053a143867243515041a731)) = box223_gram69_run8 := by decide +kernel

private def box223_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram69_run8.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083))).map Grid.toRows)
private def box223_gram69_run16 : Option (Grid 12) := box223_gram69_run16Rows.map Grid.ofRows
private theorem box223_gram69_run16_eq : (box223_gram69_run8.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083)) = box223_gram69_run16 := by decide +kernel

private def box223_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram69_run16.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186))).map Grid.toRows)
private def box223_gram69_run24 : Option (Grid 12) := box223_gram69_run24Rows.map Grid.ofRows
private theorem box223_gram69_run24_eq : (box223_gram69_run16.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186)) = box223_gram69_run24 := by decide +kernel

private def box223_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram69_run24.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a731))).map Grid.toRows)
private def box223_gram69_run32 : Option (Grid 12) := box223_gram69_run32Rows.map Grid.ofRows
private theorem box223_gram69_run32_eq : (box223_gram69_run24.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a731)) = box223_gram69_run32 := by decide +kernel

private def box223_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram69_run32.bind (run (encodedSigns sides) 4 0xa86565a4a574a893))).map Grid.toRows)
private def box223_gram69_run40 : Option (Grid 12) := box223_gram69_run40Rows.map Grid.ofRows
private theorem box223_gram69_run40_eq : (box223_gram69_run32.bind (run (encodedSigns sides) 4 0xa86565a4a574a893)) = box223_gram69_run40 := by decide +kernel

private theorem box223_gram69_run : box223_gram68_left.bind (run (encodedSigns sides) 44 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a95391538053a143867243515041a73187317631753164318031403173106310) = box223_gram69_run40 :=
  run_from_eq (encodedSigns sides) 8 36 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a95391538053a143867243515041a73187317631753164318031403173106310 box223_gram69_run0_eq (run_from_eq (encodedSigns sides) 8 28 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a95391538053a143867243515041a731 box223_gram69_run8_eq (run_from_eq (encodedSigns sides) 8 20 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083 box223_gram69_run16_eq (run_from_eq (encodedSigns sides) 8 12 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186 box223_gram69_run24_eq (run_from_eq (encodedSigns sides) 8 4 0xa86565a4a574a8936583a563a953a643867263816451a731 box223_gram69_run32_eq (box223_gram69_run40_eq)))))

def box223_gram69 : Tree 12 := .close 44 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a95391538053a143867243515041a73187317631753164318031403173106310
private theorem box223_gram69_checked : box223_gram69.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram68_left = true :=
  Tree.checkToFrom_close_eq box223_gram69_run (by decide +kernel)

private def box223_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram68_right.bind (run (encodedSigns sides) 8 0x4185846584638163867263818731763165316431731043a6819573a463a47154917370828672873176317531643143a673a463a473944351643180316310))).map Grid.toRows)
private def box223_gram70_run0 : Option (Grid 12) := box223_gram70_run0Rows.map Grid.ofRows
private theorem box223_gram70_run0_eq : (box223_gram68_right.bind (run (encodedSigns sides) 8 0x4185846584638163867263818731763165316431731043a6819573a463a47154917370828672873176317531643143a673a463a473944351643180316310)) = box223_gram70_run0 := by decide +kernel

private def box223_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram70_run0.bind (run (encodedSigns sides) 8 0x4185846584638163867263818731763165316431731043a6819573a463a471549173708286728731763175316431))).map Grid.toRows)
private def box223_gram70_run8 : Option (Grid 12) := box223_gram70_run8Rows.map Grid.ofRows
private theorem box223_gram70_run8_eq : (box223_gram70_run0.bind (run (encodedSigns sides) 8 0x4185846584638163867263818731763165316431731043a6819573a463a471549173708286728731763175316431)) = box223_gram70_run8 := by decide +kernel

private def box223_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram70_run8.bind (run (encodedSigns sides) 8 0x4185846584638163867263818731763165316431731043a6819573a463a4))).map Grid.toRows)
private def box223_gram70_run16 : Option (Grid 12) := box223_gram70_run16Rows.map Grid.ofRows
private theorem box223_gram70_run16_eq : (box223_gram70_run8.bind (run (encodedSigns sides) 8 0x4185846584638163867263818731763165316431731043a6819573a463a4)) = box223_gram70_run16 := by decide +kernel

private def box223_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram70_run16.bind (run (encodedSigns sides) 7 0x4185846584638163867263818731))).map Grid.toRows)
private def box223_gram70_run24 : Option (Grid 12) := box223_gram70_run24Rows.map Grid.ofRows
private theorem box223_gram70_run24_eq : (box223_gram70_run16.bind (run (encodedSigns sides) 7 0x4185846584638163867263818731)) = box223_gram70_run24 := by decide +kernel

private theorem box223_gram70_run : box223_gram68_right.bind (run (encodedSigns sides) 31 0x4185846584638163867263818731763165316431731043a6819573a463a47154917370828672873176317531643143a673a463a473944351643180316310) = box223_gram70_run24 :=
  run_from_eq (encodedSigns sides) 8 23 0x4185846584638163867263818731763165316431731043a6819573a463a47154917370828672873176317531643143a673a463a473944351643180316310 box223_gram70_run0_eq (run_from_eq (encodedSigns sides) 8 15 0x4185846584638163867263818731763165316431731043a6819573a463a471549173708286728731763175316431 box223_gram70_run8_eq (run_from_eq (encodedSigns sides) 8 7 0x4185846584638163867263818731763165316431731043a6819573a463a4 box223_gram70_run16_eq (box223_gram70_run24_eq)))

def box223_gram70 : Tree 12 := .close 31 0x4185846584638163867263818731763165316431731043a6819573a463a47154917370828672873176317531643143a673a463a473944351643180316310
private theorem box223_gram70_checked : box223_gram70.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram68_right = true :=
  Tree.checkToFrom_close_eq box223_gram70_run (by decide +kernel)

def box223_gram68 : Tree 12 := .split 45 0x8793a15381957394a57471549451a73175319170a1867394a893a953a153708263816081945187318195a5747154a731753191707394715470829451873175317590a186819573a4a8939083a9539853a15391538053a1434351 1 3 (60138443615589) box223_gram69 box223_gram70
private theorem box223_gram68_checked : box223_gram68.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram67_left = true :=
  Tree.checkToFrom_split_eq box223_gram68_run box223_gram68_left_eq box223_gram68_right_eq box223_gram69_checked box223_gram70_checked

private def box223_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram67_right.bind (run (encodedSigns sides) 8 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a95391538053a143435175316531))).map Grid.toRows)
private def box223_gram71_run0 : Option (Grid 12) := box223_gram71_run0Rows.map Grid.ofRows
private theorem box223_gram71_run0_eq : (box223_gram67_right.bind (run (encodedSigns sides) 8 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a95391538053a143435175316531)) = box223_gram71_run0 := by decide +kernel

private def box223_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram71_run0.bind (run (encodedSigns sides) 8 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a793))).map Grid.toRows)
private def box223_gram71_run8 : Option (Grid 12) := box223_gram71_run8Rows.map Grid.ofRows
private theorem box223_gram71_run8_eq : (box223_gram71_run0.bind (run (encodedSigns sides) 8 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a793)) = box223_gram71_run8 := by decide +kernel

private def box223_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram71_run8.bind (run (encodedSigns sides) 8 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a1538672a731873176317531653175906310))).map Grid.toRows)
private def box223_gram71_run16 : Option (Grid 12) := box223_gram71_run16Rows.map Grid.ofRows
private theorem box223_gram71_run16_eq : (box223_gram71_run8.bind (run (encodedSigns sides) 8 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a1538672a731873176317531653175906310)) = box223_gram71_run16 := by decide +kernel

private def box223_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram71_run16.bind (run (encodedSigns sides) 8 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a153))).map Grid.toRows)
private def box223_gram71_run24 : Option (Grid 12) := box223_gram71_run24Rows.map Grid.ofRows
private theorem box223_gram71_run24_eq : (box223_gram71_run16.bind (run (encodedSigns sides) 8 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a153)) = box223_gram71_run24 := by decide +kernel

private def box223_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram71_run24.bind (run (encodedSigns sides) 8 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a186))).map Grid.toRows)
private def box223_gram71_run32 : Option (Grid 12) := box223_gram71_run32Rows.map Grid.ofRows
private theorem box223_gram71_run32_eq : (box223_gram71_run24.bind (run (encodedSigns sides) 8 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a186)) = box223_gram71_run32 := by decide +kernel

private def box223_gram71_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box223_gram71_run32.bind (run (encodedSigns sides) 7 0x31a6318686a563a58195638591a3))).map Grid.toRows)
private def box223_gram71_run40 : Option (Grid 12) := box223_gram71_run40Rows.map Grid.ofRows
private theorem box223_gram71_run40_eq : (box223_gram71_run32.bind (run (encodedSigns sides) 7 0x31a6318686a563a58195638591a3)) = box223_gram71_run40 := by decide +kernel

private theorem box223_gram71_run : box223_gram67_right.bind (run (encodedSigns sides) 47 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a95391538053a143435175316531) = box223_gram71_run40 :=
  run_from_eq (encodedSigns sides) 8 39 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a95391538053a143435175316531 box223_gram71_run0_eq (run_from_eq (encodedSigns sides) 8 31 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a793 box223_gram71_run8_eq (run_from_eq (encodedSigns sides) 8 23 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a1538672a731873176317531653175906310 box223_gram71_run16_eq (run_from_eq (encodedSigns sides) 8 15 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a153 box223_gram71_run24_eq (run_from_eq (encodedSigns sides) 8 7 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a186 box223_gram71_run32_eq (box223_gram71_run40_eq)))))

def box223_gram71 : Tree 12 := .close 47 0x31a6318686a563a58195638591a3a953a153867287a17631653165a8a18663a58195a5747154a8939173a953a1538672a73187317631753165317590631063a560a5819573a47394a5747154a7939083a95391538053a143435175316531
private theorem box223_gram71_checked : box223_gram71.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram67_right = true :=
  Tree.checkToFrom_close_eq box223_gram71_run (by decide +kernel)

def box223_gram67 : Tree 12 := .split 17 0x7154753173a443a663106081a731a950a05380536381504140318195739491534351 3 5 (-81810067690395) box223_gram68 box223_gram71
private theorem box223_gram67_checked : box223_gram67.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram65_right = true :=
  Tree.checkToFrom_split_eq box223_gram67_run box223_gram67_left_eq box223_gram67_right_eq box223_gram68_checked box223_gram71_checked

def box223_gram65 : Tree 12 := .split 17 0x71546381753175908195918390838053819580959183a05350414031739498534351 1 3 (49545983208654) box223_gram66 box223_gram67
theorem box223_gram65_checked : box223_gram65.checkToFrom (encodedSigns sides) (finish box223Bounds) box223_gram49_right = true :=
  Tree.checkToFrom_split_eq box223_gram65_run box223_gram65_left_eq box223_gram65_right_eq box223_gram66_checked box223_gram67_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
