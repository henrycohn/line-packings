module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.Bounds

/-! # Motion replay on coherence interval 221
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box221_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram49_right.bind (run (encodedSigns sides) 8 0x6381759081957154918390838053819580959183a05350417531403181957394918398534351))).map Grid.toRows)
private def box221_gram63_run0 : Option (Grid 12) := box221_gram63_run0Rows.map Grid.ofRows
private theorem box221_gram63_run0_eq : (box221_gram49_right.bind (run (encodedSigns sides) 8 0x6381759081957154918390838053819580959183a05350417531403181957394918398534351)) = box221_gram63_run0 := by decide +kernel

private def box221_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram63_run0.bind (run (encodedSigns sides) 8 0x6381759081957154918390838053819580959183a053))).map Grid.toRows)
private def box221_gram63_run8 : Option (Grid 12) := box221_gram63_run8Rows.map Grid.ofRows
private theorem box221_gram63_run8_eq : (box221_gram63_run0.bind (run (encodedSigns sides) 8 0x6381759081957154918390838053819580959183a053)) = box221_gram63_run8 := by decide +kernel

private def box221_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram63_run8.bind (run (encodedSigns sides) 3 0x638175908195))).map Grid.toRows)
private def box221_gram63_run16 : Option (Grid 12) := box221_gram63_run16Rows.map Grid.ofRows
private theorem box221_gram63_run16_eq : (box221_gram63_run8.bind (run (encodedSigns sides) 3 0x638175908195)) = box221_gram63_run16 := by decide +kernel

private theorem box221_gram63_run : box221_gram49_right.bind (run (encodedSigns sides) 19 0x6381759081957154918390838053819580959183a05350417531403181957394918398534351) = box221_gram63_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x6381759081957154918390838053819580959183a05350417531403181957394918398534351 box221_gram63_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x6381759081957154918390838053819580959183a053 box221_gram63_run8_eq (box221_gram63_run16_eq))

private def box221_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram63_run16 0 0 1 3 (49443114452916) false).map Grid.toRows)
private def box221_gram63_left : Option (Grid 12) := box221_gram63_leftRows.map Grid.ofRows
private theorem box221_gram63_left_eq : splitChild? (encodedSigns sides) box221_gram63_run16 0 0 1 3 (49443114452916) false = box221_gram63_left := by decide +kernel

private def box221_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram63_run16 0 0 1 3 (49443114452916) true).map Grid.toRows)
private def box221_gram63_right : Option (Grid 12) := box221_gram63_rightRows.map Grid.ofRows
private theorem box221_gram63_right_eq : splitChild? (encodedSigns sides) box221_gram63_run16 0 0 1 3 (49443114452916) true = box221_gram63_right := by decide +kernel

private def box221_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram63_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box221_gram64_run0 : Option (Grid 12) := box221_gram64_run0Rows.map Grid.ofRows
private theorem box221_gram64_run0_eq : (box221_gram63_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310)) = box221_gram64_run0 := by decide +kernel

private def box221_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram64_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351))).map Grid.toRows)
private def box221_gram64_run8 : Option (Grid 12) := box221_gram64_run8Rows.map Grid.ofRows
private theorem box221_gram64_run8_eq : (box221_gram64_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351)) = box221_gram64_run8 := by decide +kernel

private def box221_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram64_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154))).map Grid.toRows)
private def box221_gram64_run16 : Option (Grid 12) := box221_gram64_run16Rows.map Grid.ofRows
private theorem box221_gram64_run16_eq : (box221_gram64_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154)) = box221_gram64_run16 := by decide +kernel

private def box221_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram64_run16.bind (run (encodedSigns sides) 2 0x87628631))).map Grid.toRows)
private def box221_gram64_run24 : Option (Grid 12) := box221_gram64_run24Rows.map Grid.ofRows
private theorem box221_gram64_run24_eq : (box221_gram64_run16.bind (run (encodedSigns sides) 2 0x87628631)) = box221_gram64_run24 := by decide +kernel

private theorem box221_gram64_run : box221_gram63_left.bind (run (encodedSigns sides) 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310) = box221_gram64_run24 :=
  run_from_eq (encodedSigns sides) 8 18 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310 box221_gram64_run0_eq (run_from_eq (encodedSigns sides) 8 10 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351 box221_gram64_run8_eq (run_from_eq (encodedSigns sides) 8 2 0x8762863176313170731063a581957394a5747154 box221_gram64_run16_eq (box221_gram64_run24_eq)))

def box221_gram64 : Tree 12 := .close 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310
private theorem box221_gram64_checked : box221_gram64.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram63_left = true :=
  Tree.checkToFrom_close_eq box221_gram64_run (by decide +kernel)

private def box221_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram63_right.bind (run (encodedSigns sides) 8 0xa7317154753173a4a153a14343a6631060817590a9509083805363815041a7314031a1868195739491534351))).map Grid.toRows)
private def box221_gram65_run0 : Option (Grid 12) := box221_gram65_run0Rows.map Grid.ofRows
private theorem box221_gram65_run0_eq : (box221_gram63_right.bind (run (encodedSigns sides) 8 0xa7317154753173a4a153a14343a6631060817590a9509083805363815041a7314031a1868195739491534351)) = box221_gram65_run0 := by decide +kernel

private def box221_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram65_run0.bind (run (encodedSigns sides) 8 0xa7317154753173a4a153a14343a6631060817590a950908380536381))).map Grid.toRows)
private def box221_gram65_run8 : Option (Grid 12) := box221_gram65_run8Rows.map Grid.ofRows
private theorem box221_gram65_run8_eq : (box221_gram65_run0.bind (run (encodedSigns sides) 8 0xa7317154753173a4a153a14343a6631060817590a950908380536381)) = box221_gram65_run8 := by decide +kernel

private def box221_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram65_run8.bind (run (encodedSigns sides) 6 0xa7317154753173a4a153a143))).map Grid.toRows)
private def box221_gram65_run16 : Option (Grid 12) := box221_gram65_run16Rows.map Grid.ofRows
private theorem box221_gram65_run16_eq : (box221_gram65_run8.bind (run (encodedSigns sides) 6 0xa7317154753173a4a153a143)) = box221_gram65_run16 := by decide +kernel

private theorem box221_gram65_run : box221_gram63_right.bind (run (encodedSigns sides) 22 0xa7317154753173a4a153a14343a6631060817590a9509083805363815041a7314031a1868195739491534351) = box221_gram65_run16 :=
  run_from_eq (encodedSigns sides) 8 14 0xa7317154753173a4a153a14343a6631060817590a9509083805363815041a7314031a1868195739491534351 box221_gram65_run0_eq (run_from_eq (encodedSigns sides) 8 6 0xa7317154753173a4a153a14343a6631060817590a950908380536381 box221_gram65_run8_eq (box221_gram65_run16_eq))

private def box221_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram65_run16 0 0 3 5 (-81791464622074) false).map Grid.toRows)
private def box221_gram65_left : Option (Grid 12) := box221_gram65_leftRows.map Grid.ofRows
private theorem box221_gram65_left_eq : splitChild? (encodedSigns sides) box221_gram65_run16 0 0 3 5 (-81791464622074) false = box221_gram65_left := by decide +kernel

private def box221_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram65_run16 0 0 3 5 (-81791464622074) true).map Grid.toRows)
private def box221_gram65_right : Option (Grid 12) := box221_gram65_rightRows.map Grid.ofRows
private theorem box221_gram65_right_eq : splitChild? (encodedSigns sides) box221_gram65_run16 0 0 3 5 (-81791464622074) true = box221_gram65_right := by decide +kernel

private def box221_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram65_left.bind (run (encodedSigns sides) 8 0x81957394a57471548793a1539451a73191707394a5747082638160819451873175317590a186819573a4a8939083a9539853915380534351))).map Grid.toRows)
private def box221_gram66_run0 : Option (Grid 12) := box221_gram66_run0Rows.map Grid.ofRows
private theorem box221_gram66_run0_eq : (box221_gram65_left.bind (run (encodedSigns sides) 8 0x81957394a57471548793a1539451a73191707394a5747082638160819451873175317590a186819573a4a8939083a9539853915380534351)) = box221_gram66_run0 := by decide +kernel

private def box221_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram66_run0.bind (run (encodedSigns sides) 8 0x81957394a57471548793a1539451a73191707394a5747082638160819451873175317590a1868195))).map Grid.toRows)
private def box221_gram66_run8 : Option (Grid 12) := box221_gram66_run8Rows.map Grid.ofRows
private theorem box221_gram66_run8_eq : (box221_gram66_run0.bind (run (encodedSigns sides) 8 0x81957394a57471548793a1539451a73191707394a5747082638160819451873175317590a1868195)) = box221_gram66_run8 := by decide +kernel

private def box221_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram66_run8.bind (run (encodedSigns sides) 8 0x81957394a57471548793a1539451a73191707394a5747082))).map Grid.toRows)
private def box221_gram66_run16 : Option (Grid 12) := box221_gram66_run16Rows.map Grid.ofRows
private theorem box221_gram66_run16_eq : (box221_gram66_run8.bind (run (encodedSigns sides) 8 0x81957394a57471548793a1539451a73191707394a5747082)) = box221_gram66_run16 := by decide +kernel

private def box221_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram66_run16.bind (run (encodedSigns sides) 4 0x81957394a5747154))).map Grid.toRows)
private def box221_gram66_run24 : Option (Grid 12) := box221_gram66_run24Rows.map Grid.ofRows
private theorem box221_gram66_run24_eq : (box221_gram66_run16.bind (run (encodedSigns sides) 4 0x81957394a5747154)) = box221_gram66_run24 := by decide +kernel

private theorem box221_gram66_run : box221_gram65_left.bind (run (encodedSigns sides) 28 0x81957394a57471548793a1539451a73191707394a5747082638160819451873175317590a186819573a4a8939083a9539853915380534351) = box221_gram66_run24 :=
  run_from_eq (encodedSigns sides) 8 20 0x81957394a57471548793a1539451a73191707394a5747082638160819451873175317590a186819573a4a8939083a9539853915380534351 box221_gram66_run0_eq (run_from_eq (encodedSigns sides) 8 12 0x81957394a57471548793a1539451a73191707394a5747082638160819451873175317590a1868195 box221_gram66_run8_eq (run_from_eq (encodedSigns sides) 8 4 0x81957394a57471548793a1539451a73191707394a5747082 box221_gram66_run16_eq (box221_gram66_run24_eq)))

private def box221_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram66_run24 0 0 1 3 (60051088705652) false).map Grid.toRows)
private def box221_gram66_left : Option (Grid 12) := box221_gram66_leftRows.map Grid.ofRows
private theorem box221_gram66_left_eq : splitChild? (encodedSigns sides) box221_gram66_run24 0 0 1 3 (60051088705652) false = box221_gram66_left := by decide +kernel

private def box221_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram66_run24 0 0 1 3 (60051088705652) true).map Grid.toRows)
private def box221_gram66_right : Option (Grid 12) := box221_gram66_rightRows.map Grid.ofRows
private theorem box221_gram66_right_eq : splitChild? (encodedSigns sides) box221_gram66_run24 0 0 1 3 (60051088705652) true = box221_gram66_right := by decide +kernel

private def box221_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram66_left.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a9539153a14386724351a7318731763175316431803173106310))).map Grid.toRows)
private def box221_gram67_run0 : Option (Grid 12) := box221_gram67_run0Rows.map Grid.ofRows
private theorem box221_gram67_run0_eq : (box221_gram66_left.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a9539153a14386724351a7318731763175316431803173106310)) = box221_gram67_run0 := by decide +kernel

private def box221_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram67_run0.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a9539153a14386724351))).map Grid.toRows)
private def box221_gram67_run8 : Option (Grid 12) := box221_gram67_run8Rows.map Grid.ofRows
private theorem box221_gram67_run8_eq : (box221_gram67_run0.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a9539153a14386724351)) = box221_gram67_run8 := by decide +kernel

private def box221_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram67_run8.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a574))).map Grid.toRows)
private def box221_gram67_run16 : Option (Grid 12) := box221_gram67_run16Rows.map Grid.ofRows
private theorem box221_gram67_run16_eq : (box221_gram67_run8.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a574)) = box221_gram67_run16 := by decide +kernel

private def box221_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram67_run16.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531))).map Grid.toRows)
private def box221_gram67_run24 : Option (Grid 12) := box221_gram67_run24Rows.map Grid.ofRows
private theorem box221_gram67_run24_eq : (box221_gram67_run16.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531)) = box221_gram67_run24 := by decide +kernel

private def box221_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram67_run24.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a6438672))).map Grid.toRows)
private def box221_gram67_run32 : Option (Grid 12) := box221_gram67_run32Rows.map Grid.ofRows
private theorem box221_gram67_run32_eq : (box221_gram67_run24.bind (run (encodedSigns sides) 8 0xa86565a4a574a8936583a563a953a6438672)) = box221_gram67_run32 := by decide +kernel

private def box221_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram67_run32.bind (run (encodedSigns sides) 1 0xa865))).map Grid.toRows)
private def box221_gram67_run40 : Option (Grid 12) := box221_gram67_run40Rows.map Grid.ofRows
private theorem box221_gram67_run40_eq : (box221_gram67_run32.bind (run (encodedSigns sides) 1 0xa865)) = box221_gram67_run40 := by decide +kernel

private theorem box221_gram67_run : box221_gram66_left.bind (run (encodedSigns sides) 41 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a9539153a14386724351a7318731763175316431803173106310) = box221_gram67_run40 :=
  run_from_eq (encodedSigns sides) 8 33 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a9539153a14386724351a7318731763175316431803173106310 box221_gram67_run0_eq (run_from_eq (encodedSigns sides) 8 25 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a9539153a14386724351 box221_gram67_run8_eq (run_from_eq (encodedSigns sides) 8 17 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a574 box221_gram67_run16_eq (run_from_eq (encodedSigns sides) 8 9 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531 box221_gram67_run24_eq (run_from_eq (encodedSigns sides) 8 1 0xa86565a4a574a8936583a563a953a6438672 box221_gram67_run32_eq (box221_gram67_run40_eq)))))

def box221_gram67 : Tree 12 := .close 41 0xa86565a4a574a8936583a563a953a643867263816451a73187317631a53175316531759065a8a186819573a463a47394a5747154a8939083a9539153a14386724351a7318731763175316431803173106310
private theorem box221_gram67_checked : box221_gram67.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram66_left = true :=
  Tree.checkToFrom_close_eq box221_gram67_run (by decide +kernel)

private def box221_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram66_right.bind (run (encodedSigns sides) 8 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a673a463a4435164316310))).map Grid.toRows)
private def box221_gram68_run0 : Option (Grid 12) := box221_gram68_run0Rows.map Grid.ofRows
private theorem box221_gram68_run0_eq : (box221_gram66_right.bind (run (encodedSigns sides) 8 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a673a463a4435164316310)) = box221_gram68_run0 := by decide +kernel

private def box221_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram68_run0.bind (run (encodedSigns sides) 8 0x3185816386726381873176317310819573a463a4715491737082867287317631))).map Grid.toRows)
private def box221_gram68_run8 : Option (Grid 12) := box221_gram68_run8Rows.map Grid.ofRows
private theorem box221_gram68_run8_eq : (box221_gram68_run0.bind (run (encodedSigns sides) 8 0x3185816386726381873176317310819573a463a4715491737082867287317631)) = box221_gram68_run8 := by decide +kernel

private def box221_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram68_run8.bind (run (encodedSigns sides) 8 0x31858163867263818731763173108195))).map Grid.toRows)
private def box221_gram68_run16 : Option (Grid 12) := box221_gram68_run16Rows.map Grid.ofRows
private theorem box221_gram68_run16_eq : (box221_gram68_run8.bind (run (encodedSigns sides) 8 0x31858163867263818731763173108195)) = box221_gram68_run16 := by decide +kernel

private theorem box221_gram68_run : box221_gram66_right.bind (run (encodedSigns sides) 24 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a673a463a4435164316310) = box221_gram68_run16 :=
  run_from_eq (encodedSigns sides) 8 16 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a673a463a4435164316310 box221_gram68_run0_eq (run_from_eq (encodedSigns sides) 8 8 0x3185816386726381873176317310819573a463a4715491737082867287317631 box221_gram68_run8_eq (box221_gram68_run16_eq))

def box221_gram68 : Tree 12 := .close 24 0x3185816386726381873176317310819573a463a47154917370828672873176317531643143a673a463a4435164316310
private theorem box221_gram68_checked : box221_gram68.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram66_right = true :=
  Tree.checkToFrom_close_eq box221_gram68_run (by decide +kernel)

def box221_gram66 : Tree 12 := .split 28 0x81957394a57471548793a1539451a73191707394a5747082638160819451873175317590a186819573a4a8939083a9539853915380534351 1 3 (60051088705652) box221_gram67 box221_gram68
private theorem box221_gram66_checked : box221_gram66.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram65_left = true :=
  Tree.checkToFrom_split_eq box221_gram66_run box221_gram66_left_eq box221_gram66_right_eq box221_gram67_checked box221_gram68_checked

private def box221_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram65_right.bind (run (encodedSigns sides) 8 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793a953a1538672a73187317631753165317590631063a5819573a47394a57471549083608391538053a143435175316531))).map Grid.toRows)
private def box221_gram69_run0 : Option (Grid 12) := box221_gram69_run0Rows.map Grid.ofRows
private theorem box221_gram69_run0_eq : (box221_gram65_right.bind (run (encodedSigns sides) 8 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793a953a1538672a73187317631753165317590631063a5819573a47394a57471549083608391538053a143435175316531)) = box221_gram69_run0 := by decide +kernel

private def box221_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram69_run0.bind (run (encodedSigns sides) 8 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793a953a1538672a73187317631753165317590631063a5819573a47394a5747154))).map Grid.toRows)
private def box221_gram69_run8 : Option (Grid 12) := box221_gram69_run8Rows.map Grid.ofRows
private theorem box221_gram69_run8_eq : (box221_gram69_run0.bind (run (encodedSigns sides) 8 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793a953a1538672a73187317631753165317590631063a5819573a47394a5747154)) = box221_gram69_run8 := by decide +kernel

private def box221_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram69_run8.bind (run (encodedSigns sides) 8 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793a953a1538672a7318731763175316531))).map Grid.toRows)
private def box221_gram69_run16 : Option (Grid 12) := box221_gram69_run16Rows.map Grid.ofRows
private theorem box221_gram69_run16_eq : (box221_gram69_run8.bind (run (encodedSigns sides) 8 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793a953a1538672a7318731763175316531)) = box221_gram69_run16 := by decide +kernel

private def box221_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram69_run16.bind (run (encodedSigns sides) 8 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793))).map Grid.toRows)
private def box221_gram69_run24 : Option (Grid 12) := box221_gram69_run24Rows.map Grid.ofRows
private theorem box221_gram69_run24_eq : (box221_gram69_run16.bind (run (encodedSigns sides) 8 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793)) = box221_gram69_run24 := by decide +kernel

private def box221_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram69_run24.bind (run (encodedSigns sides) 8 0x836565a463a46583a5638653867287a1645163517631))).map Grid.toRows)
private def box221_gram69_run32 : Option (Grid 12) := box221_gram69_run32Rows.map Grid.ofRows
private theorem box221_gram69_run32_eq : (box221_gram69_run24.bind (run (encodedSigns sides) 8 0x836565a463a46583a5638653867287a1645163517631)) = box221_gram69_run32 := by decide +kernel

private def box221_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram69_run32.bind (run (encodedSigns sides) 3 0x836565a463a4))).map Grid.toRows)
private def box221_gram69_run40 : Option (Grid 12) := box221_gram69_run40Rows.map Grid.ofRows
private theorem box221_gram69_run40_eq : (box221_gram69_run32.bind (run (encodedSigns sides) 3 0x836565a463a4)) = box221_gram69_run40 := by decide +kernel

private theorem box221_gram69_run : box221_gram65_right.bind (run (encodedSigns sides) 43 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793a953a1538672a73187317631753165317590631063a5819573a47394a57471549083608391538053a143435175316531) = box221_gram69_run40 :=
  run_from_eq (encodedSigns sides) 8 35 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793a953a1538672a73187317631753165317590631063a5819573a47394a57471549083608391538053a143435175316531 box221_gram69_run0_eq (run_from_eq (encodedSigns sides) 8 27 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793a953a1538672a73187317631753165317590631063a5819573a47394a5747154 box221_gram69_run8_eq (run_from_eq (encodedSigns sides) 8 19 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793a953a1538672a7318731763175316531 box221_gram69_run16_eq (run_from_eq (encodedSigns sides) 8 11 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793 box221_gram69_run24_eq (run_from_eq (encodedSigns sides) 8 3 0x836565a463a46583a5638653867287a1645163517631 box221_gram69_run32_eq (box221_gram69_run40_eq)))))

def box221_gram69 : Tree 12 := .close 43 0x836565a463a46583a5638653867287a1645163517631653165a8a18663a5a5747154a8938793a953a1538672a73187317631753165317590631063a5819573a47394a57471549083608391538053a143435175316531
private theorem box221_gram69_checked : box221_gram69.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram65_right = true :=
  Tree.checkToFrom_close_eq box221_gram69_run (by decide +kernel)

def box221_gram65 : Tree 12 := .split 22 0xa7317154753173a4a153a14343a6631060817590a9509083805363815041a7314031a1868195739491534351 3 5 (-81791464622074) box221_gram66 box221_gram69
private theorem box221_gram65_checked : box221_gram65.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram63_right = true :=
  Tree.checkToFrom_split_eq box221_gram65_run box221_gram65_left_eq box221_gram65_right_eq box221_gram66_checked box221_gram69_checked

def box221_gram63 : Tree 12 := .split 19 0x6381759081957154918390838053819580959183a05350417531403181957394918398534351 1 3 (49443114452916) box221_gram64 box221_gram65
theorem box221_gram63_checked : box221_gram63.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram49_right = true :=
  Tree.checkToFrom_split_eq box221_gram63_run box221_gram63_left_eq box221_gram63_right_eq box221_gram64_checked box221_gram65_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
