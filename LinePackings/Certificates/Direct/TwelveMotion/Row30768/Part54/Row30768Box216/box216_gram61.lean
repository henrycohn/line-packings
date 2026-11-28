module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box216.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box216.Bounds

/-! # Motion replay on coherence interval 216
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box216_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram49_right.bind (run (encodedSigns sides) 8 0x63816081819591838195715491837531759081957154918390838053819580959183a05350417531403181957394918398534351))).map Grid.toRows)
private def box216_gram61_run0 : Option (Grid 12) := box216_gram61_run0Rows.map Grid.ofRows
private theorem box216_gram61_run0_eq : (box216_gram49_right.bind (run (encodedSigns sides) 8 0x63816081819591838195715491837531759081957154918390838053819580959183a05350417531403181957394918398534351)) = box216_gram61_run0 := by decide +kernel

private def box216_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram61_run0.bind (run (encodedSigns sides) 8 0x63816081819591838195715491837531759081957154918390838053819580959183a053))).map Grid.toRows)
private def box216_gram61_run8 : Option (Grid 12) := box216_gram61_run8Rows.map Grid.ofRows
private theorem box216_gram61_run8_eq : (box216_gram61_run0.bind (run (encodedSigns sides) 8 0x63816081819591838195715491837531759081957154918390838053819580959183a053)) = box216_gram61_run8 := by decide +kernel

private def box216_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram61_run8.bind (run (encodedSigns sides) 8 0x6381608181959183819571549183753175908195))).map Grid.toRows)
private def box216_gram61_run16 : Option (Grid 12) := box216_gram61_run16Rows.map Grid.ofRows
private theorem box216_gram61_run16_eq : (box216_gram61_run8.bind (run (encodedSigns sides) 8 0x6381608181959183819571549183753175908195)) = box216_gram61_run16 := by decide +kernel

private def box216_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram61_run16.bind (run (encodedSigns sides) 2 0x63816081))).map Grid.toRows)
private def box216_gram61_run24 : Option (Grid 12) := box216_gram61_run24Rows.map Grid.ofRows
private theorem box216_gram61_run24_eq : (box216_gram61_run16.bind (run (encodedSigns sides) 2 0x63816081)) = box216_gram61_run24 := by decide +kernel

private theorem box216_gram61_run : box216_gram49_right.bind (run (encodedSigns sides) 26 0x63816081819591838195715491837531759081957154918390838053819580959183a05350417531403181957394918398534351) = box216_gram61_run24 :=
  run_from_eq (encodedSigns sides) 8 18 0x63816081819591838195715491837531759081957154918390838053819580959183a05350417531403181957394918398534351 box216_gram61_run0_eq (run_from_eq (encodedSigns sides) 8 10 0x63816081819591838195715491837531759081957154918390838053819580959183a053 box216_gram61_run8_eq (run_from_eq (encodedSigns sides) 8 2 0x6381608181959183819571549183753175908195 box216_gram61_run16_eq (box216_gram61_run24_eq)))

private def box216_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram61_run24 0 0 1 3 (49185938497699) false).map Grid.toRows)
private def box216_gram61_left : Option (Grid 12) := box216_gram61_leftRows.map Grid.ofRows
private theorem box216_gram61_left_eq : splitChild? (encodedSigns sides) box216_gram61_run24 0 0 1 3 (49185938497699) false = box216_gram61_left := by decide +kernel

private def box216_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram61_run24 0 0 1 3 (49185938497699) true).map Grid.toRows)
private def box216_gram61_right : Option (Grid 12) := box216_gram61_rightRows.map Grid.ofRows
private theorem box216_gram61_right_eq : splitChild? (encodedSigns sides) box216_gram61_run24 0 0 1 3 (49185938497699) true = box216_gram61_right := by decide +kernel

private def box216_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram61_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box216_gram62_run0 : Option (Grid 12) := box216_gram62_run0Rows.map Grid.ofRows
private theorem box216_gram62_run0_eq : (box216_gram61_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310)) = box216_gram62_run0 := by decide +kernel

private def box216_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram62_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351))).map Grid.toRows)
private def box216_gram62_run8 : Option (Grid 12) := box216_gram62_run8Rows.map Grid.ofRows
private theorem box216_gram62_run8_eq : (box216_gram62_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351)) = box216_gram62_run8 := by decide +kernel

private def box216_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram62_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154))).map Grid.toRows)
private def box216_gram62_run16 : Option (Grid 12) := box216_gram62_run16Rows.map Grid.ofRows
private theorem box216_gram62_run16_eq : (box216_gram62_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154)) = box216_gram62_run16 := by decide +kernel

private def box216_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram62_run16.bind (run (encodedSigns sides) 2 0x87628631))).map Grid.toRows)
private def box216_gram62_run24 : Option (Grid 12) := box216_gram62_run24Rows.map Grid.ofRows
private theorem box216_gram62_run24_eq : (box216_gram62_run16.bind (run (encodedSigns sides) 2 0x87628631)) = box216_gram62_run24 := by decide +kernel

private theorem box216_gram62_run : box216_gram61_left.bind (run (encodedSigns sides) 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310) = box216_gram62_run24 :=
  run_from_eq (encodedSigns sides) 8 18 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310 box216_gram62_run0_eq (run_from_eq (encodedSigns sides) 8 10 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351 box216_gram62_run8_eq (run_from_eq (encodedSigns sides) 8 2 0x8762863176313170731063a581957394a5747154 box216_gram62_run16_eq (box216_gram62_run24_eq)))

def box216_gram62 : Tree 12 := .close 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310
private theorem box216_gram62_checked : box216_gram62.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram61_left = true :=
  Tree.checkToFrom_close_eq box216_gram62_run (by decide +kernel)

private def box216_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram61_right.bind (run (encodedSigns sides) 8 0xa15373a47154a731753143a673a4631060818053a14363815041a731403143a681957394915343516310))).map Grid.toRows)
private def box216_gram63_run0 : Option (Grid 12) := box216_gram63_run0Rows.map Grid.ofRows
private theorem box216_gram63_run0_eq : (box216_gram61_right.bind (run (encodedSigns sides) 8 0xa15373a47154a731753143a673a4631060818053a14363815041a731403143a681957394915343516310)) = box216_gram63_run0 := by decide +kernel

private def box216_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram63_run0.bind (run (encodedSigns sides) 8 0xa15373a47154a731753143a673a4631060818053a14363815041))).map Grid.toRows)
private def box216_gram63_run8 : Option (Grid 12) := box216_gram63_run8Rows.map Grid.ofRows
private theorem box216_gram63_run8_eq : (box216_gram63_run0.bind (run (encodedSigns sides) 8 0xa15373a47154a731753143a673a4631060818053a14363815041)) = box216_gram63_run8 := by decide +kernel

private def box216_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram63_run8.bind (run (encodedSigns sides) 5 0xa15373a47154a7317531))).map Grid.toRows)
private def box216_gram63_run16 : Option (Grid 12) := box216_gram63_run16Rows.map Grid.ofRows
private theorem box216_gram63_run16_eq : (box216_gram63_run8.bind (run (encodedSigns sides) 5 0xa15373a47154a7317531)) = box216_gram63_run16 := by decide +kernel

private theorem box216_gram63_run : box216_gram61_right.bind (run (encodedSigns sides) 21 0xa15373a47154a731753143a673a4631060818053a14363815041a731403143a681957394915343516310) = box216_gram63_run16 :=
  run_from_eq (encodedSigns sides) 8 13 0xa15373a47154a731753143a673a4631060818053a14363815041a731403143a681957394915343516310 box216_gram63_run0_eq (run_from_eq (encodedSigns sides) 8 5 0xa15373a47154a731753143a673a4631060818053a14363815041 box216_gram63_run8_eq (box216_gram63_run16_eq))

private def box216_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram63_run16 0 0 3 5 (-81744722980277) false).map Grid.toRows)
private def box216_gram63_left : Option (Grid 12) := box216_gram63_leftRows.map Grid.ofRows
private theorem box216_gram63_left_eq : splitChild? (encodedSigns sides) box216_gram63_run16 0 0 3 5 (-81744722980277) false = box216_gram63_left := by decide +kernel

private def box216_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram63_run16 0 0 3 5 (-81744722980277) true).map Grid.toRows)
private def box216_gram63_right : Option (Grid 12) := box216_gram63_rightRows.map Grid.ofRows
private theorem box216_gram63_right_eq : splitChild? (encodedSigns sides) box216_gram63_run16 0 0 3 5 (-81744722980277) true = box216_gram63_right := by decide +kernel

private def box216_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram63_left.bind (run (encodedSigns sides) 8 0xa1537394a57471547082638160819451a73187317531a1868195a8938793a953a15391707394a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351a950))).map Grid.toRows)
private def box216_gram64_run0 : Option (Grid 12) := box216_gram64_run0Rows.map Grid.ofRows
private theorem box216_gram64_run0_eq : (box216_gram63_left.bind (run (encodedSigns sides) 8 0xa1537394a57471547082638160819451a73187317531a1868195a8938793a953a15391707394a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351a950)) = box216_gram64_run0 := by decide +kernel

private def box216_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram64_run0.bind (run (encodedSigns sides) 8 0xa1537394a57471547082638160819451a73187317531a1868195a8938793a953a15391707394a574715470829451a731873175317590a186819573a4))).map Grid.toRows)
private def box216_gram64_run8 : Option (Grid 12) := box216_gram64_run8Rows.map Grid.ofRows
private theorem box216_gram64_run8_eq : (box216_gram64_run0.bind (run (encodedSigns sides) 8 0xa1537394a57471547082638160819451a73187317531a1868195a8938793a953a15391707394a574715470829451a731873175317590a186819573a4)) = box216_gram64_run8 := by decide +kernel

private def box216_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram64_run8.bind (run (encodedSigns sides) 8 0xa1537394a57471547082638160819451a73187317531a1868195a8938793a953a15391707394a57471547082))).map Grid.toRows)
private def box216_gram64_run16 : Option (Grid 12) := box216_gram64_run16Rows.map Grid.ofRows
private theorem box216_gram64_run16_eq : (box216_gram64_run8.bind (run (encodedSigns sides) 8 0xa1537394a57471547082638160819451a73187317531a1868195a8938793a953a15391707394a57471547082)) = box216_gram64_run16 := by decide +kernel

private def box216_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram64_run16.bind (run (encodedSigns sides) 8 0xa1537394a57471547082638160819451a73187317531a1868195a893))).map Grid.toRows)
private def box216_gram64_run24 : Option (Grid 12) := box216_gram64_run24Rows.map Grid.ofRows
private theorem box216_gram64_run24_eq : (box216_gram64_run16.bind (run (encodedSigns sides) 8 0xa1537394a57471547082638160819451a73187317531a1868195a893)) = box216_gram64_run24 := by decide +kernel

private def box216_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram64_run24.bind (run (encodedSigns sides) 6 0xa1537394a574715470826381))).map Grid.toRows)
private def box216_gram64_run32 : Option (Grid 12) := box216_gram64_run32Rows.map Grid.ofRows
private theorem box216_gram64_run32_eq : (box216_gram64_run24.bind (run (encodedSigns sides) 6 0xa1537394a574715470826381)) = box216_gram64_run32 := by decide +kernel

private theorem box216_gram64_run : box216_gram63_left.bind (run (encodedSigns sides) 38 0xa1537394a57471547082638160819451a73187317531a1868195a8938793a953a15391707394a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351a950) = box216_gram64_run32 :=
  run_from_eq (encodedSigns sides) 8 30 0xa1537394a57471547082638160819451a73187317531a1868195a8938793a953a15391707394a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351a950 box216_gram64_run0_eq (run_from_eq (encodedSigns sides) 8 22 0xa1537394a57471547082638160819451a73187317531a1868195a8938793a953a15391707394a574715470829451a731873175317590a186819573a4 box216_gram64_run8_eq (run_from_eq (encodedSigns sides) 8 14 0xa1537394a57471547082638160819451a73187317531a1868195a8938793a953a15391707394a57471547082 box216_gram64_run16_eq (run_from_eq (encodedSigns sides) 8 6 0xa1537394a57471547082638160819451a73187317531a1868195a893 box216_gram64_run24_eq (box216_gram64_run32_eq))))

private def box216_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram64_run32 0 0 1 3 (59832632029901) false).map Grid.toRows)
private def box216_gram64_left : Option (Grid 12) := box216_gram64_leftRows.map Grid.ofRows
private theorem box216_gram64_left_eq : splitChild? (encodedSigns sides) box216_gram64_run32 0 0 1 3 (59832632029901) false = box216_gram64_left := by decide +kernel

private def box216_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box216_gram64_run32 0 0 1 3 (59832632029901) true).map Grid.toRows)
private def box216_gram64_right : Option (Grid 12) := box216_gram64_rightRows.map Grid.ofRows
private theorem box216_gram64_right_eq : splitChild? (encodedSigns sides) box216_gram64_run32 0 0 1 3 (59832632029901) true = box216_gram64_right := by decide +kernel

private def box216_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram64_left.bind (run (encodedSigns sides) 8 0x816464a384638163867263a143a163816451873186317631653165a8a186819573a463a47394a5747154a893a9539153a14386724351a7318731763175316431917073106310))).map Grid.toRows)
private def box216_gram65_run0 : Option (Grid 12) := box216_gram65_run0Rows.map Grid.ofRows
private theorem box216_gram65_run0_eq : (box216_gram64_left.bind (run (encodedSigns sides) 8 0x816464a384638163867263a143a163816451873186317631653165a8a186819573a463a47394a5747154a893a9539153a14386724351a7318731763175316431917073106310)) = box216_gram65_run0 := by decide +kernel

private def box216_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram65_run0.bind (run (encodedSigns sides) 8 0x816464a384638163867263a143a163816451873186317631653165a8a186819573a463a47394a5747154a893a9539153a14386724351))).map Grid.toRows)
private def box216_gram65_run8 : Option (Grid 12) := box216_gram65_run8Rows.map Grid.ofRows
private theorem box216_gram65_run8_eq : (box216_gram65_run0.bind (run (encodedSigns sides) 8 0x816464a384638163867263a143a163816451873186317631653165a8a186819573a463a47394a5747154a893a9539153a14386724351)) = box216_gram65_run8 := by decide +kernel

private def box216_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram65_run8.bind (run (encodedSigns sides) 8 0x816464a384638163867263a143a163816451873186317631653165a8a186819573a463a47394))).map Grid.toRows)
private def box216_gram65_run16 : Option (Grid 12) := box216_gram65_run16Rows.map Grid.ofRows
private theorem box216_gram65_run16_eq : (box216_gram65_run8.bind (run (encodedSigns sides) 8 0x816464a384638163867263a143a163816451873186317631653165a8a186819573a463a47394)) = box216_gram65_run16 := by decide +kernel

private def box216_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram65_run16.bind (run (encodedSigns sides) 8 0x816464a384638163867263a143a16381645187318631))).map Grid.toRows)
private def box216_gram65_run24 : Option (Grid 12) := box216_gram65_run24Rows.map Grid.ofRows
private theorem box216_gram65_run24_eq : (box216_gram65_run16.bind (run (encodedSigns sides) 8 0x816464a384638163867263a143a16381645187318631)) = box216_gram65_run24 := by decide +kernel

private def box216_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram65_run24.bind (run (encodedSigns sides) 3 0x816464a38463))).map Grid.toRows)
private def box216_gram65_run32 : Option (Grid 12) := box216_gram65_run32Rows.map Grid.ofRows
private theorem box216_gram65_run32_eq : (box216_gram65_run24.bind (run (encodedSigns sides) 3 0x816464a38463)) = box216_gram65_run32 := by decide +kernel

private theorem box216_gram65_run : box216_gram64_left.bind (run (encodedSigns sides) 35 0x816464a384638163867263a143a163816451873186317631653165a8a186819573a463a47394a5747154a893a9539153a14386724351a7318731763175316431917073106310) = box216_gram65_run32 :=
  run_from_eq (encodedSigns sides) 8 27 0x816464a384638163867263a143a163816451873186317631653165a8a186819573a463a47394a5747154a893a9539153a14386724351a7318731763175316431917073106310 box216_gram65_run0_eq (run_from_eq (encodedSigns sides) 8 19 0x816464a384638163867263a143a163816451873186317631653165a8a186819573a463a47394a5747154a893a9539153a14386724351 box216_gram65_run8_eq (run_from_eq (encodedSigns sides) 8 11 0x816464a384638163867263a143a163816451873186317631653165a8a186819573a463a47394 box216_gram65_run16_eq (run_from_eq (encodedSigns sides) 8 3 0x816464a384638163867263a143a16381645187318631 box216_gram65_run24_eq (box216_gram65_run32_eq))))

def box216_gram65 : Tree 12 := .close 35 0x816464a384638163867263a143a163816451873186317631653165a8a186819573a463a47394a5747154a893a9539153a14386724351a7318731763175316431917073106310
private theorem box216_gram65_checked : box216_gram65.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram64_left = true :=
  Tree.checkToFrom_close_eq box216_gram65_run (by decide +kernel)

private def box216_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram64_right.bind (run (encodedSigns sides) 8 0xa154a56363816531a186819563a4a57491738672a731873176317531643143a6819573a463a473949153435164316310))).map Grid.toRows)
private def box216_gram66_run0 : Option (Grid 12) := box216_gram66_run0Rows.map Grid.ofRows
private theorem box216_gram66_run0_eq : (box216_gram64_right.bind (run (encodedSigns sides) 8 0xa154a56363816531a186819563a4a57491738672a731873176317531643143a6819573a463a473949153435164316310)) = box216_gram66_run0 := by decide +kernel

private def box216_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram66_run0.bind (run (encodedSigns sides) 8 0xa154a56363816531a186819563a4a57491738672a731873176317531643143a6))).map Grid.toRows)
private def box216_gram66_run8 : Option (Grid 12) := box216_gram66_run8Rows.map Grid.ofRows
private theorem box216_gram66_run8_eq : (box216_gram66_run0.bind (run (encodedSigns sides) 8 0xa154a56363816531a186819563a4a57491738672a731873176317531643143a6)) = box216_gram66_run8 := by decide +kernel

private def box216_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram66_run8.bind (run (encodedSigns sides) 8 0xa154a56363816531a186819563a4a574))).map Grid.toRows)
private def box216_gram66_run16 : Option (Grid 12) := box216_gram66_run16Rows.map Grid.ofRows
private theorem box216_gram66_run16_eq : (box216_gram66_run8.bind (run (encodedSigns sides) 8 0xa154a56363816531a186819563a4a574)) = box216_gram66_run16 := by decide +kernel

private theorem box216_gram66_run : box216_gram64_right.bind (run (encodedSigns sides) 24 0xa154a56363816531a186819563a4a57491738672a731873176317531643143a6819573a463a473949153435164316310) = box216_gram66_run16 :=
  run_from_eq (encodedSigns sides) 8 16 0xa154a56363816531a186819563a4a57491738672a731873176317531643143a6819573a463a473949153435164316310 box216_gram66_run0_eq (run_from_eq (encodedSigns sides) 8 8 0xa154a56363816531a186819563a4a57491738672a731873176317531643143a6 box216_gram66_run8_eq (box216_gram66_run16_eq))

def box216_gram66 : Tree 12 := .close 24 0xa154a56363816531a186819563a4a57491738672a731873176317531643143a6819573a463a473949153435164316310
private theorem box216_gram66_checked : box216_gram66.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram64_right = true :=
  Tree.checkToFrom_close_eq box216_gram66_run (by decide +kernel)

def box216_gram64 : Tree 12 := .split 38 0xa1537394a57471547082638160819451a73187317531a1868195a8938793a953a15391707394a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351a950 1 3 (59832632029901) box216_gram65 box216_gram66
private theorem box216_gram64_checked : box216_gram64.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram63_left = true :=
  Tree.checkToFrom_split_eq box216_gram64_run box216_gram64_left_eq box216_gram64_right_eq box216_gram65_checked box216_gram66_checked

private def box216_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram63_right.bind (run (encodedSigns sides) 8 0x64a364516351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a5747154908391538053a1434351a73175316531a950))).map Grid.toRows)
private def box216_gram67_run0 : Option (Grid 12) := box216_gram67_run0Rows.map Grid.ofRows
private theorem box216_gram67_run0_eq : (box216_gram63_right.bind (run (encodedSigns sides) 8 0x64a364516351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a5747154908391538053a1434351a73175316531a950)) = box216_gram67_run0 := by decide +kernel

private def box216_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram67_run0.bind (run (encodedSigns sides) 8 0x64a364516351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a57471549083))).map Grid.toRows)
private def box216_gram67_run8 : Option (Grid 12) := box216_gram67_run8Rows.map Grid.ofRows
private theorem box216_gram67_run8_eq : (box216_gram67_run0.bind (run (encodedSigns sides) 8 0x64a364516351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a57471549083)) = box216_gram67_run8 := by decide +kernel

private def box216_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram67_run8.bind (run (encodedSigns sides) 8 0x64a364516351653165a863a5a574a893a9538672a731873176317531653175906310))).map Grid.toRows)
private def box216_gram67_run16 : Option (Grid 12) := box216_gram67_run16Rows.map Grid.ofRows
private theorem box216_gram67_run16_eq : (box216_gram67_run8.bind (run (encodedSigns sides) 8 0x64a364516351653165a863a5a574a893a9538672a731873176317531653175906310)) = box216_gram67_run16 := by decide +kernel

private def box216_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram67_run16.bind (run (encodedSigns sides) 8 0x64a364516351653165a863a5a574a893a953))).map Grid.toRows)
private def box216_gram67_run24 : Option (Grid 12) := box216_gram67_run24Rows.map Grid.ofRows
private theorem box216_gram67_run24_eq : (box216_gram67_run16.bind (run (encodedSigns sides) 8 0x64a364516351653165a863a5a574a893a953)) = box216_gram67_run24 := by decide +kernel

private def box216_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box216_gram67_run24.bind (run (encodedSigns sides) 1 0x64a3))).map Grid.toRows)
private def box216_gram67_run32 : Option (Grid 12) := box216_gram67_run32Rows.map Grid.ofRows
private theorem box216_gram67_run32_eq : (box216_gram67_run24.bind (run (encodedSigns sides) 1 0x64a3)) = box216_gram67_run32 := by decide +kernel

private theorem box216_gram67_run : box216_gram63_right.bind (run (encodedSigns sides) 33 0x64a364516351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a5747154908391538053a1434351a73175316531a950) = box216_gram67_run32 :=
  run_from_eq (encodedSigns sides) 8 25 0x64a364516351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a5747154908391538053a1434351a73175316531a950 box216_gram67_run0_eq (run_from_eq (encodedSigns sides) 8 17 0x64a364516351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a57471549083 box216_gram67_run8_eq (run_from_eq (encodedSigns sides) 8 9 0x64a364516351653165a863a5a574a893a9538672a731873176317531653175906310 box216_gram67_run16_eq (run_from_eq (encodedSigns sides) 8 1 0x64a364516351653165a863a5a574a893a953 box216_gram67_run24_eq (box216_gram67_run32_eq))))

def box216_gram67 : Tree 12 := .close 33 0x64a364516351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a5747154908391538053a1434351a73175316531a950
private theorem box216_gram67_checked : box216_gram67.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram63_right = true :=
  Tree.checkToFrom_close_eq box216_gram67_run (by decide +kernel)

def box216_gram63 : Tree 12 := .split 21 0xa15373a47154a731753143a673a4631060818053a14363815041a731403143a681957394915343516310 3 5 (-81744722980277) box216_gram64 box216_gram67
private theorem box216_gram63_checked : box216_gram63.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram61_right = true :=
  Tree.checkToFrom_split_eq box216_gram63_run box216_gram63_left_eq box216_gram63_right_eq box216_gram64_checked box216_gram67_checked

def box216_gram61 : Tree 12 := .split 26 0x63816081819591838195715491837531759081957154918390838053819580959183a05350417531403181957394918398534351 1 3 (49185938497699) box216_gram62 box216_gram63
theorem box216_gram61_checked : box216_gram61.checkToFrom (encodedSigns sides) (finish box216Bounds) box216_gram49_right = true :=
  Tree.checkToFrom_split_eq box216_gram61_run box216_gram61_left_eq box216_gram61_right_eq box216_gram62_checked box216_gram63_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
