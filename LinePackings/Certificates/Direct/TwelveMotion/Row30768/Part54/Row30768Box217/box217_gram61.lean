module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box217.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box217.Bounds

/-! # Motion replay on coherence interval 217
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box217_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram49_right.bind (run (encodedSigns sides) 8 0x6381819571549183753175908195918390838053819580959183a0535041403181957394918398534351))).map Grid.toRows)
private def box217_gram61_run0 : Option (Grid 12) := box217_gram61_run0Rows.map Grid.ofRows
private theorem box217_gram61_run0_eq : (box217_gram49_right.bind (run (encodedSigns sides) 8 0x6381819571549183753175908195918390838053819580959183a0535041403181957394918398534351)) = box217_gram61_run0 := by decide +kernel

private def box217_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram61_run0.bind (run (encodedSigns sides) 8 0x6381819571549183753175908195918390838053819580959183))).map Grid.toRows)
private def box217_gram61_run8 : Option (Grid 12) := box217_gram61_run8Rows.map Grid.ofRows
private theorem box217_gram61_run8_eq : (box217_gram61_run0.bind (run (encodedSigns sides) 8 0x6381819571549183753175908195918390838053819580959183)) = box217_gram61_run8 := by decide +kernel

private def box217_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram61_run8.bind (run (encodedSigns sides) 5 0x63818195715491837531))).map Grid.toRows)
private def box217_gram61_run16 : Option (Grid 12) := box217_gram61_run16Rows.map Grid.ofRows
private theorem box217_gram61_run16_eq : (box217_gram61_run8.bind (run (encodedSigns sides) 5 0x63818195715491837531)) = box217_gram61_run16 := by decide +kernel

private theorem box217_gram61_run : box217_gram49_right.bind (run (encodedSigns sides) 21 0x6381819571549183753175908195918390838053819580959183a0535041403181957394918398534351) = box217_gram61_run16 :=
  run_from_eq (encodedSigns sides) 8 13 0x6381819571549183753175908195918390838053819580959183a0535041403181957394918398534351 box217_gram61_run0_eq (run_from_eq (encodedSigns sides) 8 5 0x6381819571549183753175908195918390838053819580959183 box217_gram61_run8_eq (box217_gram61_run16_eq))

private def box217_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram61_run16 0 0 1 3 (49237374117162) false).map Grid.toRows)
private def box217_gram61_left : Option (Grid 12) := box217_gram61_leftRows.map Grid.ofRows
private theorem box217_gram61_left_eq : splitChild? (encodedSigns sides) box217_gram61_run16 0 0 1 3 (49237374117162) false = box217_gram61_left := by decide +kernel

private def box217_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram61_run16 0 0 1 3 (49237374117162) true).map Grid.toRows)
private def box217_gram61_right : Option (Grid 12) := box217_gram61_rightRows.map Grid.ofRows
private theorem box217_gram61_right_eq : splitChild? (encodedSigns sides) box217_gram61_run16 0 0 1 3 (49237374117162) true = box217_gram61_right := by decide +kernel

private def box217_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram61_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box217_gram62_run0 : Option (Grid 12) := box217_gram62_run0Rows.map Grid.ofRows
private theorem box217_gram62_run0_eq : (box217_gram61_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310)) = box217_gram62_run0 := by decide +kernel

private def box217_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram62_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351))).map Grid.toRows)
private def box217_gram62_run8 : Option (Grid 12) := box217_gram62_run8Rows.map Grid.ofRows
private theorem box217_gram62_run8_eq : (box217_gram62_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351)) = box217_gram62_run8 := by decide +kernel

private def box217_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram62_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154))).map Grid.toRows)
private def box217_gram62_run16 : Option (Grid 12) := box217_gram62_run16Rows.map Grid.ofRows
private theorem box217_gram62_run16_eq : (box217_gram62_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154)) = box217_gram62_run16 := by decide +kernel

private def box217_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram62_run16.bind (run (encodedSigns sides) 2 0x87628631))).map Grid.toRows)
private def box217_gram62_run24 : Option (Grid 12) := box217_gram62_run24Rows.map Grid.ofRows
private theorem box217_gram62_run24_eq : (box217_gram62_run16.bind (run (encodedSigns sides) 2 0x87628631)) = box217_gram62_run24 := by decide +kernel

private theorem box217_gram62_run : box217_gram61_left.bind (run (encodedSigns sides) 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310) = box217_gram62_run24 :=
  run_from_eq (encodedSigns sides) 8 18 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310 box217_gram62_run0_eq (run_from_eq (encodedSigns sides) 8 10 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351 box217_gram62_run8_eq (run_from_eq (encodedSigns sides) 8 2 0x8762863176313170731063a581957394a5747154 box217_gram62_run16_eq (box217_gram62_run24_eq)))

def box217_gram62 : Tree 12 := .close 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310
private theorem box217_gram62_checked : box217_gram62.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram61_left = true :=
  Tree.checkToFrom_close_eq box217_gram62_run (by decide +kernel)

private def box217_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram61_right.bind (run (encodedSigns sides) 8 0x73a47154a731753143a673a47154a153a1437531631043a673a471546081a73175317590a950631043a673a4715490838053638160815041a731753140316310a18681957394915360814351))).map Grid.toRows)
private def box217_gram63_run0 : Option (Grid 12) := box217_gram63_run0Rows.map Grid.ofRows
private theorem box217_gram63_run0_eq : (box217_gram61_right.bind (run (encodedSigns sides) 8 0x73a47154a731753143a673a47154a153a1437531631043a673a471546081a73175317590a950631043a673a4715490838053638160815041a731753140316310a18681957394915360814351)) = box217_gram63_run0 := by decide +kernel

private def box217_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram63_run0.bind (run (encodedSigns sides) 8 0x73a47154a731753143a673a47154a153a1437531631043a673a471546081a73175317590a950631043a673a4715490838053638160815041a7317531))).map Grid.toRows)
private def box217_gram63_run8 : Option (Grid 12) := box217_gram63_run8Rows.map Grid.ofRows
private theorem box217_gram63_run8_eq : (box217_gram63_run0.bind (run (encodedSigns sides) 8 0x73a47154a731753143a673a47154a153a1437531631043a673a471546081a73175317590a950631043a673a4715490838053638160815041a7317531)) = box217_gram63_run8 := by decide +kernel

private def box217_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram63_run8.bind (run (encodedSigns sides) 8 0x73a47154a731753143a673a47154a153a1437531631043a673a471546081a73175317590a950631043a673a4))).map Grid.toRows)
private def box217_gram63_run16 : Option (Grid 12) := box217_gram63_run16Rows.map Grid.ofRows
private theorem box217_gram63_run16_eq : (box217_gram63_run8.bind (run (encodedSigns sides) 8 0x73a47154a731753143a673a47154a153a1437531631043a673a471546081a73175317590a950631043a673a4)) = box217_gram63_run16 := by decide +kernel

private def box217_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram63_run16.bind (run (encodedSigns sides) 8 0x73a47154a731753143a673a47154a153a1437531631043a673a47154))).map Grid.toRows)
private def box217_gram63_run24 : Option (Grid 12) := box217_gram63_run24Rows.map Grid.ofRows
private theorem box217_gram63_run24_eq : (box217_gram63_run16.bind (run (encodedSigns sides) 8 0x73a47154a731753143a673a47154a153a1437531631043a673a47154)) = box217_gram63_run24 := by decide +kernel

private def box217_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram63_run24.bind (run (encodedSigns sides) 6 0x73a47154a731753143a673a4))).map Grid.toRows)
private def box217_gram63_run32 : Option (Grid 12) := box217_gram63_run32Rows.map Grid.ofRows
private theorem box217_gram63_run32_eq : (box217_gram63_run24.bind (run (encodedSigns sides) 6 0x73a47154a731753143a673a4)) = box217_gram63_run32 := by decide +kernel

private theorem box217_gram63_run : box217_gram61_right.bind (run (encodedSigns sides) 38 0x73a47154a731753143a673a47154a153a1437531631043a673a471546081a73175317590a950631043a673a4715490838053638160815041a731753140316310a18681957394915360814351) = box217_gram63_run32 :=
  run_from_eq (encodedSigns sides) 8 30 0x73a47154a731753143a673a47154a153a1437531631043a673a471546081a73175317590a950631043a673a4715490838053638160815041a731753140316310a18681957394915360814351 box217_gram63_run0_eq (run_from_eq (encodedSigns sides) 8 22 0x73a47154a731753143a673a47154a153a1437531631043a673a471546081a73175317590a950631043a673a4715490838053638160815041a7317531 box217_gram63_run8_eq (run_from_eq (encodedSigns sides) 8 14 0x73a47154a731753143a673a47154a153a1437531631043a673a471546081a73175317590a950631043a673a4 box217_gram63_run16_eq (run_from_eq (encodedSigns sides) 8 6 0x73a47154a731753143a673a47154a153a1437531631043a673a47154 box217_gram63_run24_eq (box217_gram63_run32_eq))))

private def box217_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram63_run32 0 0 3 5 (-81754098004814) false).map Grid.toRows)
private def box217_gram63_left : Option (Grid 12) := box217_gram63_leftRows.map Grid.ofRows
private theorem box217_gram63_left_eq : splitChild? (encodedSigns sides) box217_gram63_run32 0 0 3 5 (-81754098004814) false = box217_gram63_left := by decide +kernel

private def box217_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram63_run32 0 0 3 5 (-81754098004814) true).map Grid.toRows)
private def box217_gram63_right : Option (Grid 12) := box217_gram63_rightRows.map Grid.ofRows
private theorem box217_gram63_right_eq : splitChild? (encodedSigns sides) box217_gram63_run32 0 0 3 5 (-81754098004814) true = box217_gram63_right := by decide +kernel

private def box217_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram63_left.bind (run (encodedSigns sides) 8 0x81957394a5747154917087937082638160819451873175317590819573a490839853915380534351))).map Grid.toRows)
private def box217_gram64_run0 : Option (Grid 12) := box217_gram64_run0Rows.map Grid.ofRows
private theorem box217_gram64_run0_eq : (box217_gram63_left.bind (run (encodedSigns sides) 8 0x81957394a5747154917087937082638160819451873175317590819573a490839853915380534351)) = box217_gram64_run0 := by decide +kernel

private def box217_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram64_run0.bind (run (encodedSigns sides) 8 0x81957394a574715491708793708263816081945187317531))).map Grid.toRows)
private def box217_gram64_run8 : Option (Grid 12) := box217_gram64_run8Rows.map Grid.ofRows
private theorem box217_gram64_run8_eq : (box217_gram64_run0.bind (run (encodedSigns sides) 8 0x81957394a574715491708793708263816081945187317531)) = box217_gram64_run8 := by decide +kernel

private def box217_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram64_run8.bind (run (encodedSigns sides) 4 0x81957394a5747154))).map Grid.toRows)
private def box217_gram64_run16 : Option (Grid 12) := box217_gram64_run16Rows.map Grid.ofRows
private theorem box217_gram64_run16_eq : (box217_gram64_run8.bind (run (encodedSigns sides) 4 0x81957394a5747154)) = box217_gram64_run16 := by decide +kernel

private theorem box217_gram64_run : box217_gram63_left.bind (run (encodedSigns sides) 20 0x81957394a5747154917087937082638160819451873175317590819573a490839853915380534351) = box217_gram64_run16 :=
  run_from_eq (encodedSigns sides) 8 12 0x81957394a5747154917087937082638160819451873175317590819573a490839853915380534351 box217_gram64_run0_eq (run_from_eq (encodedSigns sides) 8 4 0x81957394a574715491708793708263816081945187317531 box217_gram64_run8_eq (box217_gram64_run16_eq))

private def box217_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram64_run16 0 0 1 3 (59876331242206) false).map Grid.toRows)
private def box217_gram64_left : Option (Grid 12) := box217_gram64_leftRows.map Grid.ofRows
private theorem box217_gram64_left_eq : splitChild? (encodedSigns sides) box217_gram64_run16 0 0 1 3 (59876331242206) false = box217_gram64_left := by decide +kernel

private def box217_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box217_gram64_run16 0 0 1 3 (59876331242206) true).map Grid.toRows)
private def box217_gram64_right : Option (Grid 12) := box217_gram64_rightRows.map Grid.ofRows
private theorem box217_gram64_right_eq : splitChild? (encodedSigns sides) box217_gram64_run16 0 0 1 3 (59876331242206) true = box217_gram64_right := by decide +kernel

private def box217_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram64_left.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a95391538672435187317631643173106310))).map Grid.toRows)
private def box217_gram65_run0 : Option (Grid 12) := box217_gram65_run0Rows.map Grid.ofRows
private theorem box217_gram65_run0_eq : (box217_gram64_left.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a95391538672435187317631643173106310)) = box217_gram65_run0 := by decide +kernel

private def box217_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram65_run0.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a953))).map Grid.toRows)
private def box217_gram65_run8 : Option (Grid 12) := box217_gram65_run8Rows.map Grid.ofRows
private theorem box217_gram65_run8_eq : (box217_gram65_run0.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a953)) = box217_gram65_run8 := by decide +kernel

private def box217_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram65_run8.bind (run (encodedSigns sides) 2 0x51a4a563))).map Grid.toRows)
private def box217_gram65_run16 : Option (Grid 12) := box217_gram65_run16Rows.map Grid.ofRows
private theorem box217_gram65_run16_eq : (box217_gram65_run8.bind (run (encodedSigns sides) 2 0x51a4a563)) = box217_gram65_run16 := by decide +kernel

private theorem box217_gram65_run : box217_gram64_left.bind (run (encodedSigns sides) 18 0x51a4a563a14363816531a186819563a4a893a95391538672435187317631643173106310) = box217_gram65_run16 :=
  run_from_eq (encodedSigns sides) 8 10 0x51a4a563a14363816531a186819563a4a893a95391538672435187317631643173106310 box217_gram65_run0_eq (run_from_eq (encodedSigns sides) 8 2 0x51a4a563a14363816531a186819563a4a893a953 box217_gram65_run8_eq (box217_gram65_run16_eq))

def box217_gram65 : Tree 12 := .close 18 0x51a4a563a14363816531a186819563a4a893a95391538672435187317631643173106310
private theorem box217_gram65_checked : box217_gram65.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram64_left = true :=
  Tree.checkToFrom_close_eq box217_gram65_run (by decide +kernel)

private def box217_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram64_right.bind (run (encodedSigns sides) 8 0xa154a5636381a5416531a186819563a4a8939173a953a143867287317631643143a6819573a463a47394a574715491534351a731753164316310))).map Grid.toRows)
private def box217_gram66_run0 : Option (Grid 12) := box217_gram66_run0Rows.map Grid.ofRows
private theorem box217_gram66_run0_eq : (box217_gram64_right.bind (run (encodedSigns sides) 8 0xa154a5636381a5416531a186819563a4a8939173a953a143867287317631643143a6819573a463a47394a574715491534351a731753164316310)) = box217_gram66_run0 := by decide +kernel

private def box217_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram66_run0.bind (run (encodedSigns sides) 8 0xa154a5636381a5416531a186819563a4a8939173a953a143867287317631643143a6819573a463a47394))).map Grid.toRows)
private def box217_gram66_run8 : Option (Grid 12) := box217_gram66_run8Rows.map Grid.ofRows
private theorem box217_gram66_run8_eq : (box217_gram66_run0.bind (run (encodedSigns sides) 8 0xa154a5636381a5416531a186819563a4a8939173a953a143867287317631643143a6819573a463a47394)) = box217_gram66_run8 := by decide +kernel

private def box217_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram66_run8.bind (run (encodedSigns sides) 8 0xa154a5636381a5416531a186819563a4a8939173a953a1438672))).map Grid.toRows)
private def box217_gram66_run16 : Option (Grid 12) := box217_gram66_run16Rows.map Grid.ofRows
private theorem box217_gram66_run16_eq : (box217_gram66_run8.bind (run (encodedSigns sides) 8 0xa154a5636381a5416531a186819563a4a8939173a953a1438672)) = box217_gram66_run16 := by decide +kernel

private def box217_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram66_run16.bind (run (encodedSigns sides) 5 0xa154a5636381a5416531))).map Grid.toRows)
private def box217_gram66_run24 : Option (Grid 12) := box217_gram66_run24Rows.map Grid.ofRows
private theorem box217_gram66_run24_eq : (box217_gram66_run16.bind (run (encodedSigns sides) 5 0xa154a5636381a5416531)) = box217_gram66_run24 := by decide +kernel

private theorem box217_gram66_run : box217_gram64_right.bind (run (encodedSigns sides) 29 0xa154a5636381a5416531a186819563a4a8939173a953a143867287317631643143a6819573a463a47394a574715491534351a731753164316310) = box217_gram66_run24 :=
  run_from_eq (encodedSigns sides) 8 21 0xa154a5636381a5416531a186819563a4a8939173a953a143867287317631643143a6819573a463a47394a574715491534351a731753164316310 box217_gram66_run0_eq (run_from_eq (encodedSigns sides) 8 13 0xa154a5636381a5416531a186819563a4a8939173a953a143867287317631643143a6819573a463a47394 box217_gram66_run8_eq (run_from_eq (encodedSigns sides) 8 5 0xa154a5636381a5416531a186819563a4a8939173a953a1438672 box217_gram66_run16_eq (box217_gram66_run24_eq)))

def box217_gram66 : Tree 12 := .close 29 0xa154a5636381a5416531a186819563a4a8939173a953a143867287317631643143a6819573a463a47394a574715491534351a731753164316310
private theorem box217_gram66_checked : box217_gram66.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram64_right = true :=
  Tree.checkToFrom_close_eq box217_gram66_run (by decide +kernel)

def box217_gram64 : Tree 12 := .split 20 0x81957394a5747154917087937082638160819451873175317590819573a490839853915380534351 1 3 (59876331242206) box217_gram65 box217_gram66
private theorem box217_gram64_checked : box217_gram64.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram63_left = true :=
  Tree.checkToFrom_split_eq box217_gram64_run box217_gram64_left_eq box217_gram64_right_eq box217_gram65_checked box217_gram66_checked

private def box217_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram63_right.bind (run (encodedSigns sides) 8 0x615465a364a364516351653165a863a5a574a893a793a953867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531))).map Grid.toRows)
private def box217_gram67_run0 : Option (Grid 12) := box217_gram67_run0Rows.map Grid.ofRows
private theorem box217_gram67_run0_eq : (box217_gram63_right.bind (run (encodedSigns sides) 8 0x615465a364a364516351653165a863a5a574a893a793a953867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531)) = box217_gram67_run0 := by decide +kernel

private def box217_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram67_run0.bind (run (encodedSigns sides) 8 0x615465a364a364516351653165a863a5a574a893a793a953867287317631753165317590631063a560a5819573a47394))).map Grid.toRows)
private def box217_gram67_run8 : Option (Grid 12) := box217_gram67_run8Rows.map Grid.ofRows
private theorem box217_gram67_run8_eq : (box217_gram67_run0.bind (run (encodedSigns sides) 8 0x615465a364a364516351653165a863a5a574a893a793a953867287317631753165317590631063a560a5819573a47394)) = box217_gram67_run8 := by decide +kernel

private def box217_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram67_run8.bind (run (encodedSigns sides) 8 0x615465a364a364516351653165a863a5a574a893a793a9538672873176317531))).map Grid.toRows)
private def box217_gram67_run16 : Option (Grid 12) := box217_gram67_run16Rows.map Grid.ofRows
private theorem box217_gram67_run16_eq : (box217_gram67_run8.bind (run (encodedSigns sides) 8 0x615465a364a364516351653165a863a5a574a893a793a9538672873176317531)) = box217_gram67_run16 := by decide +kernel

private def box217_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram67_run16.bind (run (encodedSigns sides) 8 0x615465a364a364516351653165a863a5))).map Grid.toRows)
private def box217_gram67_run24 : Option (Grid 12) := box217_gram67_run24Rows.map Grid.ofRows
private theorem box217_gram67_run24_eq : (box217_gram67_run16.bind (run (encodedSigns sides) 8 0x615465a364a364516351653165a863a5)) = box217_gram67_run24 := by decide +kernel

private theorem box217_gram67_run : box217_gram63_right.bind (run (encodedSigns sides) 32 0x615465a364a364516351653165a863a5a574a893a793a953867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531) = box217_gram67_run24 :=
  run_from_eq (encodedSigns sides) 8 24 0x615465a364a364516351653165a863a5a574a893a793a953867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531 box217_gram67_run0_eq (run_from_eq (encodedSigns sides) 8 16 0x615465a364a364516351653165a863a5a574a893a793a953867287317631753165317590631063a560a5819573a47394 box217_gram67_run8_eq (run_from_eq (encodedSigns sides) 8 8 0x615465a364a364516351653165a863a5a574a893a793a9538672873176317531 box217_gram67_run16_eq (box217_gram67_run24_eq)))

def box217_gram67 : Tree 12 := .close 32 0x615465a364a364516351653165a863a5a574a893a793a953867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531
private theorem box217_gram67_checked : box217_gram67.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram63_right = true :=
  Tree.checkToFrom_close_eq box217_gram67_run (by decide +kernel)

def box217_gram63 : Tree 12 := .split 38 0x73a47154a731753143a673a47154a153a1437531631043a673a471546081a73175317590a950631043a673a4715490838053638160815041a731753140316310a18681957394915360814351 3 5 (-81754098004814) box217_gram64 box217_gram67
private theorem box217_gram63_checked : box217_gram63.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram61_right = true :=
  Tree.checkToFrom_split_eq box217_gram63_run box217_gram63_left_eq box217_gram63_right_eq box217_gram64_checked box217_gram67_checked

def box217_gram61 : Tree 12 := .split 21 0x6381819571549183753175908195918390838053819580959183a0535041403181957394918398534351 1 3 (49237374117162) box217_gram62 box217_gram63
theorem box217_gram61_checked : box217_gram61.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram49_right = true :=
  Tree.checkToFrom_split_eq box217_gram61_run box217_gram61_left_eq box217_gram61_right_eq box217_gram62_checked box217_gram63_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
