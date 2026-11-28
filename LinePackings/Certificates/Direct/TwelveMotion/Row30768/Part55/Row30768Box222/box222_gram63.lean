module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.Bounds

/-! # Motion replay on coherence interval 222
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box222_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram49_right.bind (run (encodedSigns sides) 8 0x6381759081957154918390838053819580959183a05350417531403181957394918398534351))).map Grid.toRows)
private def box222_gram63_run0 : Option (Grid 12) := box222_gram63_run0Rows.map Grid.ofRows
private theorem box222_gram63_run0_eq : (box222_gram49_right.bind (run (encodedSigns sides) 8 0x6381759081957154918390838053819580959183a05350417531403181957394918398534351)) = box222_gram63_run0 := by decide +kernel

private def box222_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram63_run0.bind (run (encodedSigns sides) 8 0x6381759081957154918390838053819580959183a053))).map Grid.toRows)
private def box222_gram63_run8 : Option (Grid 12) := box222_gram63_run8Rows.map Grid.ofRows
private theorem box222_gram63_run8_eq : (box222_gram63_run0.bind (run (encodedSigns sides) 8 0x6381759081957154918390838053819580959183a053)) = box222_gram63_run8 := by decide +kernel

private def box222_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram63_run8.bind (run (encodedSigns sides) 3 0x638175908195))).map Grid.toRows)
private def box222_gram63_run16 : Option (Grid 12) := box222_gram63_run16Rows.map Grid.ofRows
private theorem box222_gram63_run16_eq : (box222_gram63_run8.bind (run (encodedSigns sides) 3 0x638175908195)) = box222_gram63_run16 := by decide +kernel

private theorem box222_gram63_run : box222_gram49_right.bind (run (encodedSigns sides) 19 0x6381759081957154918390838053819580959183a05350417531403181957394918398534351) = box222_gram63_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x6381759081957154918390838053819580959183a05350417531403181957394918398534351 box222_gram63_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x6381759081957154918390838053819580959183a053 box222_gram63_run8_eq (box222_gram63_run16_eq))

private def box222_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram63_run16 0 0 1 3 (49494548956048) false).map Grid.toRows)
private def box222_gram63_left : Option (Grid 12) := box222_gram63_leftRows.map Grid.ofRows
private theorem box222_gram63_left_eq : splitChild? (encodedSigns sides) box222_gram63_run16 0 0 1 3 (49494548956048) false = box222_gram63_left := by decide +kernel

private def box222_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram63_run16 0 0 1 3 (49494548956048) true).map Grid.toRows)
private def box222_gram63_right : Option (Grid 12) := box222_gram63_rightRows.map Grid.ofRows
private theorem box222_gram63_right_eq : splitChild? (encodedSigns sides) box222_gram63_run16 0 0 1 3 (49494548956048) true = box222_gram63_right := by decide +kernel

private def box222_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram63_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box222_gram64_run0 : Option (Grid 12) := box222_gram64_run0Rows.map Grid.ofRows
private theorem box222_gram64_run0_eq : (box222_gram63_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a7318731753165318031a13073104310)) = box222_gram64_run0 := by decide +kernel

private def box222_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram64_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a7437082638173514351))).map Grid.toRows)
private def box222_gram64_run8 : Option (Grid 12) := box222_gram64_run8Rows.map Grid.ofRows
private theorem box222_gram64_run8_eq : (box222_gram64_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574715487939153a7437082638173514351)) = box222_gram64_run8 := by decide +kernel

private def box222_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram64_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574))).map Grid.toRows)
private def box222_gram64_run16 : Option (Grid 12) := box222_gram64_run16Rows.map Grid.ofRows
private theorem box222_gram64_run16_eq : (box222_gram64_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a574)) = box222_gram64_run16 := by decide +kernel

private def box222_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram64_run16.bind (run (encodedSigns sides) 1 0x8762))).map Grid.toRows)
private def box222_gram64_run24 : Option (Grid 12) := box222_gram64_run24Rows.map Grid.ofRows
private theorem box222_gram64_run24_eq : (box222_gram64_run16.bind (run (encodedSigns sides) 1 0x8762)) = box222_gram64_run24 := by decide +kernel

private theorem box222_gram64_run : box222_gram63_left.bind (run (encodedSigns sides) 25 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a7318731753165318031a13073104310) = box222_gram64_run24 :=
  run_from_eq (encodedSigns sides) 8 17 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a7318731753165318031a13073104310 box222_gram64_run0_eq (run_from_eq (encodedSigns sides) 8 9 0x8762863176313170731063a581957394a574715487939153a7437082638173514351 box222_gram64_run8_eq (run_from_eq (encodedSigns sides) 8 1 0x8762863176313170731063a581957394a574 box222_gram64_run16_eq (box222_gram64_run24_eq)))

def box222_gram64 : Tree 12 := .close 25 0x8762863176313170731063a581957394a574715487939153a7437082638173514351a7318731753165318031a13073104310
private theorem box222_gram64_checked : box222_gram64.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram63_left = true :=
  Tree.checkToFrom_close_eq box222_gram64_run (by decide +kernel)

private def box222_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram63_right.bind (run (encodedSigns sides) 8 0x73a47154753143a663106081a731a950a05380536381504140318195739491534351))).map Grid.toRows)
private def box222_gram65_run0 : Option (Grid 12) := box222_gram65_run0Rows.map Grid.ofRows
private theorem box222_gram65_run0_eq : (box222_gram63_right.bind (run (encodedSigns sides) 8 0x73a47154753143a663106081a731a950a05380536381504140318195739491534351)) = box222_gram65_run0 := by decide +kernel

private def box222_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram65_run0.bind (run (encodedSigns sides) 8 0x73a47154753143a663106081a731a950a053))).map Grid.toRows)
private def box222_gram65_run8 : Option (Grid 12) := box222_gram65_run8Rows.map Grid.ofRows
private theorem box222_gram65_run8_eq : (box222_gram65_run0.bind (run (encodedSigns sides) 8 0x73a47154753143a663106081a731a950a053)) = box222_gram65_run8 := by decide +kernel

private def box222_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram65_run8.bind (run (encodedSigns sides) 1 0x73a4))).map Grid.toRows)
private def box222_gram65_run16 : Option (Grid 12) := box222_gram65_run16Rows.map Grid.ofRows
private theorem box222_gram65_run16_eq : (box222_gram65_run8.bind (run (encodedSigns sides) 1 0x73a4)) = box222_gram65_run16 := by decide +kernel

private theorem box222_gram65_run : box222_gram63_right.bind (run (encodedSigns sides) 17 0x73a47154753143a663106081a731a950a05380536381504140318195739491534351) = box222_gram65_run16 :=
  run_from_eq (encodedSigns sides) 8 9 0x73a47154753143a663106081a731a950a05380536381504140318195739491534351 box222_gram65_run0_eq (run_from_eq (encodedSigns sides) 8 1 0x73a47154753143a663106081a731a950a053 box222_gram65_run8_eq (box222_gram65_run16_eq))

private def box222_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram65_run16 0 0 3 5 (-81800772851992) false).map Grid.toRows)
private def box222_gram65_left : Option (Grid 12) := box222_gram65_leftRows.map Grid.ofRows
private theorem box222_gram65_left_eq : splitChild? (encodedSigns sides) box222_gram65_run16 0 0 3 5 (-81800772851992) false = box222_gram65_left := by decide +kernel

private def box222_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram65_run16 0 0 3 5 (-81800772851992) true).map Grid.toRows)
private def box222_gram65_right : Option (Grid 12) := box222_gram65_rightRows.map Grid.ofRows
private theorem box222_gram65_right_eq : splitChild? (encodedSigns sides) box222_gram65_run16 0 0 3 5 (-81800772851992) true = box222_gram65_right := by decide +kernel

private def box222_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram65_left.bind (run (encodedSigns sides) 8 0x8793a153708263816081a18681957394a57471549451a73187317531917073947154a893a953a15370829451873175317590a186819573a49083985391538053a1434351))).map Grid.toRows)
private def box222_gram66_run0 : Option (Grid 12) := box222_gram66_run0Rows.map Grid.ofRows
private theorem box222_gram66_run0_eq : (box222_gram65_left.bind (run (encodedSigns sides) 8 0x8793a153708263816081a18681957394a57471549451a73187317531917073947154a893a953a15370829451873175317590a186819573a49083985391538053a1434351)) = box222_gram66_run0 := by decide +kernel

private def box222_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram66_run0.bind (run (encodedSigns sides) 8 0x8793a153708263816081a18681957394a57471549451a73187317531917073947154a893a953a15370829451873175317590a186))).map Grid.toRows)
private def box222_gram66_run8 : Option (Grid 12) := box222_gram66_run8Rows.map Grid.ofRows
private theorem box222_gram66_run8_eq : (box222_gram66_run0.bind (run (encodedSigns sides) 8 0x8793a153708263816081a18681957394a57471549451a73187317531917073947154a893a953a15370829451873175317590a186)) = box222_gram66_run8 := by decide +kernel

private def box222_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram66_run8.bind (run (encodedSigns sides) 8 0x8793a153708263816081a18681957394a57471549451a73187317531917073947154a893))).map Grid.toRows)
private def box222_gram66_run16 : Option (Grid 12) := box222_gram66_run16Rows.map Grid.ofRows
private theorem box222_gram66_run16_eq : (box222_gram66_run8.bind (run (encodedSigns sides) 8 0x8793a153708263816081a18681957394a57471549451a73187317531917073947154a893)) = box222_gram66_run16 := by decide +kernel

private def box222_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram66_run16.bind (run (encodedSigns sides) 8 0x8793a153708263816081a18681957394a5747154))).map Grid.toRows)
private def box222_gram66_run24 : Option (Grid 12) := box222_gram66_run24Rows.map Grid.ofRows
private theorem box222_gram66_run24_eq : (box222_gram66_run16.bind (run (encodedSigns sides) 8 0x8793a153708263816081a18681957394a5747154)) = box222_gram66_run24 := by decide +kernel

private def box222_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram66_run24.bind (run (encodedSigns sides) 2 0x8793a153))).map Grid.toRows)
private def box222_gram66_run32 : Option (Grid 12) := box222_gram66_run32Rows.map Grid.ofRows
private theorem box222_gram66_run32_eq : (box222_gram66_run24.bind (run (encodedSigns sides) 2 0x8793a153)) = box222_gram66_run32 := by decide +kernel

private theorem box222_gram66_run : box222_gram65_left.bind (run (encodedSigns sides) 34 0x8793a153708263816081a18681957394a57471549451a73187317531917073947154a893a953a15370829451873175317590a186819573a49083985391538053a1434351) = box222_gram66_run32 :=
  run_from_eq (encodedSigns sides) 8 26 0x8793a153708263816081a18681957394a57471549451a73187317531917073947154a893a953a15370829451873175317590a186819573a49083985391538053a1434351 box222_gram66_run0_eq (run_from_eq (encodedSigns sides) 8 18 0x8793a153708263816081a18681957394a57471549451a73187317531917073947154a893a953a15370829451873175317590a186 box222_gram66_run8_eq (run_from_eq (encodedSigns sides) 8 10 0x8793a153708263816081a18681957394a57471549451a73187317531917073947154a893 box222_gram66_run16_eq (run_from_eq (encodedSigns sides) 8 2 0x8793a153708263816081a18681957394a5747154 box222_gram66_run24_eq (box222_gram66_run32_eq))))

private def box222_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram66_run32 0 0 1 3 (60094768157146) false).map Grid.toRows)
private def box222_gram66_left : Option (Grid 12) := box222_gram66_leftRows.map Grid.ofRows
private theorem box222_gram66_left_eq : splitChild? (encodedSigns sides) box222_gram66_run32 0 0 1 3 (60094768157146) false = box222_gram66_left := by decide +kernel

private def box222_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box222_gram66_run32 0 0 1 3 (60094768157146) true).map Grid.toRows)
private def box222_gram66_right : Option (Grid 12) := box222_gram66_rightRows.map Grid.ofRows
private theorem box222_gram66_right_eq : splitChild? (encodedSigns sides) box222_gram66_run32 0 0 1 3 (60094768157146) true = box222_gram66_right := by decide +kernel

private def box222_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram66_left.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a5317531653165a8a186819573a463a47394a5747154a893a9539153a14386724351a7318731763175316431917073106310))).map Grid.toRows)
private def box222_gram67_run0 : Option (Grid 12) := box222_gram67_run0Rows.map Grid.ofRows
private theorem box222_gram67_run0_eq : (box222_gram66_left.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a5317531653165a8a186819573a463a47394a5747154a893a9539153a14386724351a7318731763175316431917073106310)) = box222_gram67_run0 := by decide +kernel

private def box222_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram67_run0.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a5317531653165a8a186819573a463a47394a5747154a893a9539153a14386724351))).map Grid.toRows)
private def box222_gram67_run8 : Option (Grid 12) := box222_gram67_run8Rows.map Grid.ofRows
private theorem box222_gram67_run8_eq : (box222_gram67_run0.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a5317531653165a8a186819573a463a47394a5747154a893a9539153a14386724351)) = box222_gram67_run8 := by decide +kernel

private def box222_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram67_run8.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a5317531653165a8a186819573a463a47394))).map Grid.toRows)
private def box222_gram67_run16 : Option (Grid 12) := box222_gram67_run16Rows.map Grid.ofRows
private theorem box222_gram67_run16_eq : (box222_gram67_run8.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a5317531653165a8a186819573a463a47394)) = box222_gram67_run16 := by decide +kernel

private def box222_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram67_run16.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a531))).map Grid.toRows)
private def box222_gram67_run24 : Option (Grid 12) := box222_gram67_run24Rows.map Grid.ofRows
private theorem box222_gram67_run24_eq : (box222_gram67_run16.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a531)) = box222_gram67_run24 := by decide +kernel

private def box222_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram67_run24.bind (run (encodedSigns sides) 7 0xa86565a4a574a8936583a563a953))).map Grid.toRows)
private def box222_gram67_run32 : Option (Grid 12) := box222_gram67_run32Rows.map Grid.ofRows
private theorem box222_gram67_run32_eq : (box222_gram67_run24.bind (run (encodedSigns sides) 7 0xa86565a4a574a8936583a563a953)) = box222_gram67_run32 := by decide +kernel

private theorem box222_gram67_run : box222_gram66_left.bind (run (encodedSigns sides) 39 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a5317531653165a8a186819573a463a47394a5747154a893a9539153a14386724351a7318731763175316431917073106310) = box222_gram67_run32 :=
  run_from_eq (encodedSigns sides) 8 31 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a5317531653165a8a186819573a463a47394a5747154a893a9539153a14386724351a7318731763175316431917073106310 box222_gram67_run0_eq (run_from_eq (encodedSigns sides) 8 23 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a5317531653165a8a186819573a463a47394a5747154a893a9539153a14386724351 box222_gram67_run8_eq (run_from_eq (encodedSigns sides) 8 15 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a5317531653165a8a186819573a463a47394 box222_gram67_run16_eq (run_from_eq (encodedSigns sides) 8 7 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a531 box222_gram67_run24_eq (box222_gram67_run32_eq))))

def box222_gram67 : Tree 12 := .close 39 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a5317531653165a8a186819573a463a47394a5747154a893a9539153a14386724351a7318731763175316431917073106310
private theorem box222_gram67_checked : box222_gram67.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram66_left = true :=
  Tree.checkToFrom_close_eq box222_gram67_run (by decide +kernel)

private def box222_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram66_right.bind (run (encodedSigns sides) 8 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a6819573a463a473949153435164316310))).map Grid.toRows)
private def box222_gram68_run0 : Option (Grid 12) := box222_gram68_run0Rows.map Grid.ofRows
private theorem box222_gram68_run0_eq : (box222_gram66_right.bind (run (encodedSigns sides) 8 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a6819573a463a473949153435164316310)) = box222_gram68_run0 := by decide +kernel

private def box222_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram68_run0.bind (run (encodedSigns sides) 8 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a6))).map Grid.toRows)
private def box222_gram68_run8 : Option (Grid 12) := box222_gram68_run8Rows.map Grid.ofRows
private theorem box222_gram68_run8_eq : (box222_gram68_run0.bind (run (encodedSigns sides) 8 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a6)) = box222_gram68_run8 := by decide +kernel

private def box222_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram68_run8.bind (run (encodedSigns sides) 8 0x3185816386726381873176317310819573a463a47154))).map Grid.toRows)
private def box222_gram68_run16 : Option (Grid 12) := box222_gram68_run16Rows.map Grid.ofRows
private theorem box222_gram68_run16_eq : (box222_gram68_run8.bind (run (encodedSigns sides) 8 0x3185816386726381873176317310819573a463a47154)) = box222_gram68_run16 := by decide +kernel

private def box222_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram68_run16.bind (run (encodedSigns sides) 3 0x318581638672))).map Grid.toRows)
private def box222_gram68_run24 : Option (Grid 12) := box222_gram68_run24Rows.map Grid.ofRows
private theorem box222_gram68_run24_eq : (box222_gram68_run16.bind (run (encodedSigns sides) 3 0x318581638672)) = box222_gram68_run24 := by decide +kernel

private theorem box222_gram68_run : box222_gram66_right.bind (run (encodedSigns sides) 27 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a6819573a463a473949153435164316310) = box222_gram68_run24 :=
  run_from_eq (encodedSigns sides) 8 19 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a6819573a463a473949153435164316310 box222_gram68_run0_eq (run_from_eq (encodedSigns sides) 8 11 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a6 box222_gram68_run8_eq (run_from_eq (encodedSigns sides) 8 3 0x3185816386726381873176317310819573a463a47154 box222_gram68_run16_eq (box222_gram68_run24_eq)))

def box222_gram68 : Tree 12 := .close 27 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a6819573a463a473949153435164316310
private theorem box222_gram68_checked : box222_gram68.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram66_right = true :=
  Tree.checkToFrom_close_eq box222_gram68_run (by decide +kernel)

def box222_gram66 : Tree 12 := .split 34 0x8793a153708263816081a18681957394a57471549451a73187317531917073947154a893a953a15370829451873175317590a186819573a49083985391538053a1434351 1 3 (60094768157146) box222_gram67 box222_gram68
private theorem box222_gram66_checked : box222_gram66.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram65_left = true :=
  Tree.checkToFrom_split_eq box222_gram66_run box222_gram66_left_eq box222_gram66_right_eq box222_gram67_checked box222_gram68_checked

private def box222_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram65_right.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173a953a1538672a7318731763175316531759063a5819573a47394a5747154a7939083a95391538053a143435175316531))).map Grid.toRows)
private def box222_gram69_run0 : Option (Grid 12) := box222_gram69_run0Rows.map Grid.ofRows
private theorem box222_gram69_run0_eq : (box222_gram65_right.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173a953a1538672a7318731763175316531759063a5819573a47394a5747154a7939083a95391538053a143435175316531)) = box222_gram69_run0 := by decide +kernel

private def box222_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram69_run0.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173a953a1538672a7318731763175316531759063a5819573a47394a5747154a793))).map Grid.toRows)
private def box222_gram69_run8 : Option (Grid 12) := box222_gram69_run8Rows.map Grid.ofRows
private theorem box222_gram69_run8_eq : (box222_gram69_run0.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173a953a1538672a7318731763175316531759063a5819573a47394a5747154a793)) = box222_gram69_run8 := by decide +kernel

private def box222_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram69_run8.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173a953a1538672a7318731763175316531))).map Grid.toRows)
private def box222_gram69_run16 : Option (Grid 12) := box222_gram69_run16Rows.map Grid.ofRows
private theorem box222_gram69_run16_eq : (box222_gram69_run8.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173a953a1538672a7318731763175316531)) = box222_gram69_run16 := by decide +kernel

private def box222_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram69_run16.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173))).map Grid.toRows)
private def box222_gram69_run24 : Option (Grid 12) := box222_gram69_run24Rows.map Grid.ofRows
private theorem box222_gram69_run24_eq : (box222_gram69_run16.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173)) = box222_gram69_run24 := by decide +kernel

private def box222_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram69_run24.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953a653a153867287a16451635176316531))).map Grid.toRows)
private def box222_gram69_run32 : Option (Grid 12) := box222_gram69_run32Rows.map Grid.ofRows
private theorem box222_gram69_run32_eq : (box222_gram69_run24.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953a653a153867287a16451635176316531)) = box222_gram69_run32 := by decide +kernel

private def box222_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram69_run32.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953))).map Grid.toRows)
private def box222_gram69_run40 : Option (Grid 12) := box222_gram69_run40Rows.map Grid.ofRows
private theorem box222_gram69_run40_eq : (box222_gram69_run32.bind (run (encodedSigns sides) 8 0x318686a563a581a5a865a564a893a563a953)) = box222_gram69_run40 := by decide +kernel

private def box222_gram69_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box222_gram69_run40.bind (run (encodedSigns sides) 1 0x3186))).map Grid.toRows)
private def box222_gram69_run48 : Option (Grid 12) := box222_gram69_run48Rows.map Grid.ofRows
private theorem box222_gram69_run48_eq : (box222_gram69_run40.bind (run (encodedSigns sides) 1 0x3186)) = box222_gram69_run48 := by decide +kernel

private theorem box222_gram69_run : box222_gram65_right.bind (run (encodedSigns sides) 49 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173a953a1538672a7318731763175316531759063a5819573a47394a5747154a7939083a95391538053a143435175316531) = box222_gram69_run48 :=
  run_from_eq (encodedSigns sides) 8 41 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173a953a1538672a7318731763175316531759063a5819573a47394a5747154a7939083a95391538053a143435175316531 box222_gram69_run0_eq (run_from_eq (encodedSigns sides) 8 33 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173a953a1538672a7318731763175316531759063a5819573a47394a5747154a793 box222_gram69_run8_eq (run_from_eq (encodedSigns sides) 8 25 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173a953a1538672a7318731763175316531 box222_gram69_run16_eq (run_from_eq (encodedSigns sides) 8 17 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173 box222_gram69_run24_eq (run_from_eq (encodedSigns sides) 8 9 0x318686a563a581a5a865a564a893a563a953a653a153867287a16451635176316531 box222_gram69_run32_eq (run_from_eq (encodedSigns sides) 8 1 0x318686a563a581a5a865a564a893a563a953 box222_gram69_run40_eq (box222_gram69_run48_eq))))))

def box222_gram69 : Tree 12 := .close 49 0x318686a563a581a5a865a564a893a563a953a653a153867287a1645163517631653165a8a18663a58195a5747154a8939173a953a1538672a7318731763175316531759063a5819573a47394a5747154a7939083a95391538053a143435175316531
private theorem box222_gram69_checked : box222_gram69.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram65_right = true :=
  Tree.checkToFrom_close_eq box222_gram69_run (by decide +kernel)

def box222_gram65 : Tree 12 := .split 17 0x73a47154753143a663106081a731a950a05380536381504140318195739491534351 3 5 (-81800772851992) box222_gram66 box222_gram69
private theorem box222_gram65_checked : box222_gram65.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram63_right = true :=
  Tree.checkToFrom_split_eq box222_gram65_run box222_gram65_left_eq box222_gram65_right_eq box222_gram66_checked box222_gram69_checked

def box222_gram63 : Tree 12 := .split 19 0x6381759081957154918390838053819580959183a05350417531403181957394918398534351 1 3 (49494548956048) box222_gram64 box222_gram65
theorem box222_gram63_checked : box222_gram63.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram49_right = true :=
  Tree.checkToFrom_split_eq box222_gram63_run box222_gram63_left_eq box222_gram63_right_eq box222_gram64_checked box222_gram65_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
