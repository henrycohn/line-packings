module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box215.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box215.Bounds

/-! # Motion replay on coherence interval 215
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box215_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram49_right.bind (run (encodedSigns sides) 8 0x638160817590819571549183908380538095504175314031739498534351))).map Grid.toRows)
private def box215_gram61_run0 : Option (Grid 12) := box215_gram61_run0Rows.map Grid.ofRows
private theorem box215_gram61_run0_eq : (box215_gram49_right.bind (run (encodedSigns sides) 8 0x638160817590819571549183908380538095504175314031739498534351)) = box215_gram61_run0 := by decide +kernel

private def box215_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram61_run0.bind (run (encodedSigns sides) 7 0x6381608175908195715491839083))).map Grid.toRows)
private def box215_gram61_run8 : Option (Grid 12) := box215_gram61_run8Rows.map Grid.ofRows
private theorem box215_gram61_run8_eq : (box215_gram61_run0.bind (run (encodedSigns sides) 7 0x6381608175908195715491839083)) = box215_gram61_run8 := by decide +kernel

private theorem box215_gram61_run : box215_gram49_right.bind (run (encodedSigns sides) 15 0x638160817590819571549183908380538095504175314031739498534351) = box215_gram61_run8 :=
  run_from_eq (encodedSigns sides) 8 7 0x638160817590819571549183908380538095504175314031739498534351 box215_gram61_run0_eq (box215_gram61_run8_eq)

private def box215_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram61_run8 0 0 1 3 (49134502682051) false).map Grid.toRows)
private def box215_gram61_left : Option (Grid 12) := box215_gram61_leftRows.map Grid.ofRows
private theorem box215_gram61_left_eq : splitChild? (encodedSigns sides) box215_gram61_run8 0 0 1 3 (49134502682051) false = box215_gram61_left := by decide +kernel

private def box215_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram61_run8 0 0 1 3 (49134502682051) true).map Grid.toRows)
private def box215_gram61_right : Option (Grid 12) := box215_gram61_rightRows.map Grid.ofRows
private theorem box215_gram61_right_eq : splitChild? (encodedSigns sides) box215_gram61_run8 0 0 1 3 (49134502682051) true = box215_gram61_right := by decide +kernel

private def box215_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram61_left.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a753975391537082638173514351a73187317531653180317310))).map Grid.toRows)
private def box215_gram62_run0 : Option (Grid 12) := box215_gram62_run0Rows.map Grid.ofRows
private theorem box215_gram62_run0_eq : (box215_gram61_left.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a753975391537082638173514351a73187317531653180317310)) = box215_gram62_run0 := by decide +kernel

private def box215_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram62_run0.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a7539753915370826381))).map Grid.toRows)
private def box215_gram62_run8 : Option (Grid 12) := box215_gram62_run8Rows.map Grid.ofRows
private theorem box215_gram62_run8_eq : (box215_gram62_run0.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a7539753915370826381)) = box215_gram62_run8 := by decide +kernel

private def box215_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram62_run8.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154))).map Grid.toRows)
private def box215_gram62_run16 : Option (Grid 12) := box215_gram62_run16Rows.map Grid.ofRows
private theorem box215_gram62_run16_eq : (box215_gram62_run8.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154)) = box215_gram62_run16 := by decide +kernel

private def box215_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram62_run16.bind (run (encodedSigns sides) 8 0x86737682867287627351873186317631))).map Grid.toRows)
private def box215_gram62_run24 : Option (Grid 12) := box215_gram62_run24Rows.map Grid.ofRows
private theorem box215_gram62_run24_eq : (box215_gram62_run16.bind (run (encodedSigns sides) 8 0x86737682867287627351873186317631)) = box215_gram62_run24 := by decide +kernel

private theorem box215_gram62_run : box215_gram61_left.bind (run (encodedSigns sides) 32 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a753975391537082638173514351a73187317531653180317310) = box215_gram62_run24 :=
  run_from_eq (encodedSigns sides) 8 24 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a753975391537082638173514351a73187317531653180317310 box215_gram62_run0_eq (run_from_eq (encodedSigns sides) 8 16 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a7539753915370826381 box215_gram62_run8_eq (run_from_eq (encodedSigns sides) 8 8 0x8673768286728762735187318631763175903170731063a581957394a5747154 box215_gram62_run16_eq (box215_gram62_run24_eq)))

def box215_gram62 : Tree 12 := .close 32 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a753975391537082638173514351a73187317531653180317310
private theorem box215_gram62_checked : box215_gram62.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram61_left = true :=
  Tree.checkToFrom_close_eq box215_gram62_run (by decide +kernel)

private def box215_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram61_right.bind (run (encodedSigns sides) 8 0x7154753173a47154a731753143a663106081a153a0538053a14363815041403143a6a18681957394915343516310))).map Grid.toRows)
private def box215_gram63_run0 : Option (Grid 12) := box215_gram63_run0Rows.map Grid.ofRows
private theorem box215_gram63_run0_eq : (box215_gram61_right.bind (run (encodedSigns sides) 8 0x7154753173a47154a731753143a663106081a153a0538053a14363815041403143a6a18681957394915343516310)) = box215_gram63_run0 := by decide +kernel

private def box215_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram63_run0.bind (run (encodedSigns sides) 8 0x7154753173a47154a731753143a663106081a153a0538053a14363815041))).map Grid.toRows)
private def box215_gram63_run8 : Option (Grid 12) := box215_gram63_run8Rows.map Grid.ofRows
private theorem box215_gram63_run8_eq : (box215_gram63_run0.bind (run (encodedSigns sides) 8 0x7154753173a47154a731753143a663106081a153a0538053a14363815041)) = box215_gram63_run8 := by decide +kernel

private def box215_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram63_run8.bind (run (encodedSigns sides) 7 0x7154753173a47154a731753143a6))).map Grid.toRows)
private def box215_gram63_run16 : Option (Grid 12) := box215_gram63_run16Rows.map Grid.ofRows
private theorem box215_gram63_run16_eq : (box215_gram63_run8.bind (run (encodedSigns sides) 7 0x7154753173a47154a731753143a6)) = box215_gram63_run16 := by decide +kernel

private theorem box215_gram63_run : box215_gram61_right.bind (run (encodedSigns sides) 23 0x7154753173a47154a731753143a663106081a153a0538053a14363815041403143a6a18681957394915343516310) = box215_gram63_run16 :=
  run_from_eq (encodedSigns sides) 8 15 0x7154753173a47154a731753143a663106081a153a0538053a14363815041403143a6a18681957394915343516310 box215_gram63_run0_eq (run_from_eq (encodedSigns sides) 8 7 0x7154753173a47154a731753143a663106081a153a0538053a14363815041 box215_gram63_run8_eq (box215_gram63_run16_eq))

private def box215_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram63_run16 0 0 3 5 (-81735334629239) false).map Grid.toRows)
private def box215_gram63_left : Option (Grid 12) := box215_gram63_leftRows.map Grid.ofRows
private theorem box215_gram63_left_eq : splitChild? (encodedSigns sides) box215_gram63_run16 0 0 3 5 (-81735334629239) false = box215_gram63_left := by decide +kernel

private def box215_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram63_run16 0 0 3 5 (-81735334629239) true).map Grid.toRows)
private def box215_gram63_right : Option (Grid 12) := box215_gram63_rightRows.map Grid.ofRows
private theorem box215_gram63_right_eq : splitChild? (encodedSigns sides) box215_gram63_run16 0 0 3 5 (-81735334629239) true = box215_gram63_right := by decide +kernel

private def box215_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram63_left.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731753181957394a1539170a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351a950))).map Grid.toRows)
private def box215_gram64_run0 : Option (Grid 12) := box215_gram64_run0Rows.map Grid.ofRows
private theorem box215_gram64_run0_eq : (box215_gram63_left.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731753181957394a1539170a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351a950)) = box215_gram64_run0 := by decide +kernel

private def box215_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram64_run0.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731753181957394a1539170a574715470829451a731873175317590a186819573a4))).map Grid.toRows)
private def box215_gram64_run8 : Option (Grid 12) := box215_gram64_run8Rows.map Grid.ofRows
private theorem box215_gram64_run8_eq : (box215_gram64_run0.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731753181957394a1539170a574715470829451a731873175317590a186819573a4)) = box215_gram64_run8 := by decide +kernel

private def box215_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram64_run8.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731753181957394a1539170a57471547082))).map Grid.toRows)
private def box215_gram64_run16 : Option (Grid 12) := box215_gram64_run16Rows.map Grid.ofRows
private theorem box215_gram64_run16_eq : (box215_gram64_run8.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731753181957394a1539170a57471547082)) = box215_gram64_run16 := by decide +kernel

private def box215_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram64_run16.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731))).map Grid.toRows)
private def box215_gram64_run24 : Option (Grid 12) := box215_gram64_run24Rows.map Grid.ofRows
private theorem box215_gram64_run24_eq : (box215_gram64_run16.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731)) = box215_gram64_run24 := by decide +kernel

private def box215_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram64_run24.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394))).map Grid.toRows)
private def box215_gram64_run32 : Option (Grid 12) := box215_gram64_run32Rows.map Grid.ofRows
private theorem box215_gram64_run32_eq : (box215_gram64_run24.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394)) = box215_gram64_run32 := by decide +kernel

private def box215_gram64_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram64_run32.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a153))).map Grid.toRows)
private def box215_gram64_run40 : Option (Grid 12) := box215_gram64_run40Rows.map Grid.ofRows
private theorem box215_gram64_run40_eq : (box215_gram64_run32.bind (run (encodedSigns sides) 8 0xa18660a5819563a47394a5747154a8938793a953a153)) = box215_gram64_run40 := by decide +kernel

private def box215_gram64_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram64_run40.bind (run (encodedSigns sides) 3 0xa18660a58195))).map Grid.toRows)
private def box215_gram64_run48 : Option (Grid 12) := box215_gram64_run48Rows.map Grid.ofRows
private theorem box215_gram64_run48_eq : (box215_gram64_run40.bind (run (encodedSigns sides) 3 0xa18660a58195)) = box215_gram64_run48 := by decide +kernel

private theorem box215_gram64_run : box215_gram63_left.bind (run (encodedSigns sides) 51 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731753181957394a1539170a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351a950) = box215_gram64_run48 :=
  run_from_eq (encodedSigns sides) 8 43 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731753181957394a1539170a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351a950 box215_gram64_run0_eq (run_from_eq (encodedSigns sides) 8 35 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731753181957394a1539170a574715470829451a731873175317590a186819573a4 box215_gram64_run8_eq (run_from_eq (encodedSigns sides) 8 27 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731753181957394a1539170a57471547082 box215_gram64_run16_eq (run_from_eq (encodedSigns sides) 8 19 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731 box215_gram64_run24_eq (run_from_eq (encodedSigns sides) 8 11 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394 box215_gram64_run32_eq (run_from_eq (encodedSigns sides) 8 3 0xa18660a5819563a47394a5747154a8938793a953a153 box215_gram64_run40_eq (box215_gram64_run48_eq))))))

private def box215_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram64_run48 0 0 1 3 (59788928906057) false).map Grid.toRows)
private def box215_gram64_left : Option (Grid 12) := box215_gram64_leftRows.map Grid.ofRows
private theorem box215_gram64_left_eq : splitChild? (encodedSigns sides) box215_gram64_run48 0 0 1 3 (59788928906057) false = box215_gram64_left := by decide +kernel

private def box215_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box215_gram64_run48 0 0 1 3 (59788928906057) true).map Grid.toRows)
private def box215_gram64_right : Option (Grid 12) := box215_gram64_rightRows.map Grid.ofRows
private theorem box215_gram64_right_eq : splitChild? (encodedSigns sides) box215_gram64_run48 0 0 1 3 (59788928906057) true = box215_gram64_right := by decide +kernel

private def box215_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram64_left.bind (run (encodedSigns sides) 8 0xa154a56363816531a186819563a4a574a893a953915386724351a731873176317531643173106310))).map Grid.toRows)
private def box215_gram65_run0 : Option (Grid 12) := box215_gram65_run0Rows.map Grid.ofRows
private theorem box215_gram65_run0_eq : (box215_gram64_left.bind (run (encodedSigns sides) 8 0xa154a56363816531a186819563a4a574a893a953915386724351a731873176317531643173106310)) = box215_gram65_run0 := by decide +kernel

private def box215_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram65_run0.bind (run (encodedSigns sides) 8 0xa154a56363816531a186819563a4a574a893a95391538672))).map Grid.toRows)
private def box215_gram65_run8 : Option (Grid 12) := box215_gram65_run8Rows.map Grid.ofRows
private theorem box215_gram65_run8_eq : (box215_gram65_run0.bind (run (encodedSigns sides) 8 0xa154a56363816531a186819563a4a574a893a95391538672)) = box215_gram65_run8 := by decide +kernel

private def box215_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram65_run8.bind (run (encodedSigns sides) 4 0xa154a56363816531))).map Grid.toRows)
private def box215_gram65_run16 : Option (Grid 12) := box215_gram65_run16Rows.map Grid.ofRows
private theorem box215_gram65_run16_eq : (box215_gram65_run8.bind (run (encodedSigns sides) 4 0xa154a56363816531)) = box215_gram65_run16 := by decide +kernel

private theorem box215_gram65_run : box215_gram64_left.bind (run (encodedSigns sides) 20 0xa154a56363816531a186819563a4a574a893a953915386724351a731873176317531643173106310) = box215_gram65_run16 :=
  run_from_eq (encodedSigns sides) 8 12 0xa154a56363816531a186819563a4a574a893a953915386724351a731873176317531643173106310 box215_gram65_run0_eq (run_from_eq (encodedSigns sides) 8 4 0xa154a56363816531a186819563a4a574a893a95391538672 box215_gram65_run8_eq (box215_gram65_run16_eq))

def box215_gram65 : Tree 12 := .close 20 0xa154a56363816531a186819563a4a574a893a953915386724351a731873176317531643173106310
private theorem box215_gram65_checked : box215_gram65.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram64_left = true :=
  Tree.checkToFrom_close_eq box215_gram65_run (by decide +kernel)

private def box215_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram64_right.bind (run (encodedSigns sides) 8 0x615464a36583867263816451873176316531731065a8819573a463a4a5747154917370828672a731873176317531643143a6819573a463a47394715491534351753164316310))).map Grid.toRows)
private def box215_gram66_run0 : Option (Grid 12) := box215_gram66_run0Rows.map Grid.ofRows
private theorem box215_gram66_run0_eq : (box215_gram64_right.bind (run (encodedSigns sides) 8 0x615464a36583867263816451873176316531731065a8819573a463a4a5747154917370828672a731873176317531643143a6819573a463a47394715491534351753164316310)) = box215_gram66_run0 := by decide +kernel

private def box215_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram66_run0.bind (run (encodedSigns sides) 8 0x615464a36583867263816451873176316531731065a8819573a463a4a5747154917370828672a731873176317531643143a6819573a4))).map Grid.toRows)
private def box215_gram66_run8 : Option (Grid 12) := box215_gram66_run8Rows.map Grid.ofRows
private theorem box215_gram66_run8_eq : (box215_gram66_run0.bind (run (encodedSigns sides) 8 0x615464a36583867263816451873176316531731065a8819573a463a4a5747154917370828672a731873176317531643143a6819573a4)) = box215_gram66_run8 := by decide +kernel

private def box215_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram66_run8.bind (run (encodedSigns sides) 8 0x615464a36583867263816451873176316531731065a8819573a463a4a5747154917370828672))).map Grid.toRows)
private def box215_gram66_run16 : Option (Grid 12) := box215_gram66_run16Rows.map Grid.ofRows
private theorem box215_gram66_run16_eq : (box215_gram66_run8.bind (run (encodedSigns sides) 8 0x615464a36583867263816451873176316531731065a8819573a463a4a5747154917370828672)) = box215_gram66_run16 := by decide +kernel

private def box215_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram66_run16.bind (run (encodedSigns sides) 8 0x615464a36583867263816451873176316531731065a8))).map Grid.toRows)
private def box215_gram66_run24 : Option (Grid 12) := box215_gram66_run24Rows.map Grid.ofRows
private theorem box215_gram66_run24_eq : (box215_gram66_run16.bind (run (encodedSigns sides) 8 0x615464a36583867263816451873176316531731065a8)) = box215_gram66_run24 := by decide +kernel

private def box215_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram66_run24.bind (run (encodedSigns sides) 3 0x615464a36583))).map Grid.toRows)
private def box215_gram66_run32 : Option (Grid 12) := box215_gram66_run32Rows.map Grid.ofRows
private theorem box215_gram66_run32_eq : (box215_gram66_run24.bind (run (encodedSigns sides) 3 0x615464a36583)) = box215_gram66_run32 := by decide +kernel

private theorem box215_gram66_run : box215_gram64_right.bind (run (encodedSigns sides) 35 0x615464a36583867263816451873176316531731065a8819573a463a4a5747154917370828672a731873176317531643143a6819573a463a47394715491534351753164316310) = box215_gram66_run32 :=
  run_from_eq (encodedSigns sides) 8 27 0x615464a36583867263816451873176316531731065a8819573a463a4a5747154917370828672a731873176317531643143a6819573a463a47394715491534351753164316310 box215_gram66_run0_eq (run_from_eq (encodedSigns sides) 8 19 0x615464a36583867263816451873176316531731065a8819573a463a4a5747154917370828672a731873176317531643143a6819573a4 box215_gram66_run8_eq (run_from_eq (encodedSigns sides) 8 11 0x615464a36583867263816451873176316531731065a8819573a463a4a5747154917370828672 box215_gram66_run16_eq (run_from_eq (encodedSigns sides) 8 3 0x615464a36583867263816451873176316531731065a8 box215_gram66_run24_eq (box215_gram66_run32_eq))))

def box215_gram66 : Tree 12 := .close 35 0x615464a36583867263816451873176316531731065a8819573a463a4a5747154917370828672a731873176317531643143a6819573a463a47394715491534351753164316310
private theorem box215_gram66_checked : box215_gram66.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram64_right = true :=
  Tree.checkToFrom_close_eq box215_gram66_run (by decide +kernel)

def box215_gram64 : Tree 12 := .split 51 0xa18660a5819563a47394a5747154a8938793a953a1539451a7317531653164319170a1867394a5747154a053708263819451a7318731753181957394a1539170a574715470829451a731873175317590a186819573a4a8939083a9539853915380534351a950 1 3 (59788928906057) box215_gram65 box215_gram66
private theorem box215_gram64_checked : box215_gram64.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram63_left = true :=
  Tree.checkToFrom_split_eq box215_gram64_run box215_gram64_left_eq box215_gram64_right_eq box215_gram65_checked box215_gram66_checked

private def box215_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram63_right.bind (run (encodedSigns sides) 8 0xa5636351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a57471549083a153915380534351a73175316531a950))).map Grid.toRows)
private def box215_gram67_run0 : Option (Grid 12) := box215_gram67_run0Rows.map Grid.ofRows
private theorem box215_gram67_run0_eq : (box215_gram63_right.bind (run (encodedSigns sides) 8 0xa5636351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a57471549083a153915380534351a73175316531a950)) = box215_gram67_run0 := by decide +kernel

private def box215_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram67_run0.bind (run (encodedSigns sides) 8 0xa5636351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a57471549083))).map Grid.toRows)
private def box215_gram67_run8 : Option (Grid 12) := box215_gram67_run8Rows.map Grid.ofRows
private theorem box215_gram67_run8_eq : (box215_gram67_run0.bind (run (encodedSigns sides) 8 0xa5636351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a57471549083)) = box215_gram67_run8 := by decide +kernel

private def box215_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram67_run8.bind (run (encodedSigns sides) 8 0xa5636351653165a863a5a574a893a9538672a731873176317531653175906310))).map Grid.toRows)
private def box215_gram67_run16 : Option (Grid 12) := box215_gram67_run16Rows.map Grid.ofRows
private theorem box215_gram67_run16_eq : (box215_gram67_run8.bind (run (encodedSigns sides) 8 0xa5636351653165a863a5a574a893a9538672a731873176317531653175906310)) = box215_gram67_run16 := by decide +kernel

private def box215_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram67_run16.bind (run (encodedSigns sides) 8 0xa5636351653165a863a5a574a893a953))).map Grid.toRows)
private def box215_gram67_run24 : Option (Grid 12) := box215_gram67_run24Rows.map Grid.ofRows
private theorem box215_gram67_run24_eq : (box215_gram67_run16.bind (run (encodedSigns sides) 8 0xa5636351653165a863a5a574a893a953)) = box215_gram67_run24 := by decide +kernel

private theorem box215_gram67_run : box215_gram63_right.bind (run (encodedSigns sides) 32 0xa5636351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a57471549083a153915380534351a73175316531a950) = box215_gram67_run24 :=
  run_from_eq (encodedSigns sides) 8 24 0xa5636351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a57471549083a153915380534351a73175316531a950 box215_gram67_run0_eq (run_from_eq (encodedSigns sides) 8 16 0xa5636351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a57471549083 box215_gram67_run8_eq (run_from_eq (encodedSigns sides) 8 8 0xa5636351653165a863a5a574a893a9538672a731873176317531653175906310 box215_gram67_run16_eq (box215_gram67_run24_eq)))

def box215_gram67 : Tree 12 := .close 32 0xa5636351653165a863a5a574a893a9538672a73187317631753165317590631063a560a5819573a47394a57471549083a153915380534351a73175316531a950
private theorem box215_gram67_checked : box215_gram67.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram63_right = true :=
  Tree.checkToFrom_close_eq box215_gram67_run (by decide +kernel)

def box215_gram63 : Tree 12 := .split 23 0x7154753173a47154a731753143a663106081a153a0538053a14363815041403143a6a18681957394915343516310 3 5 (-81735334629239) box215_gram64 box215_gram67
private theorem box215_gram63_checked : box215_gram63.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram61_right = true :=
  Tree.checkToFrom_split_eq box215_gram63_run box215_gram63_left_eq box215_gram63_right_eq box215_gram64_checked box215_gram67_checked

def box215_gram61 : Tree 12 := .split 15 0x638160817590819571549183908380538095504175314031739498534351 1 3 (49134502682051) box215_gram62 box215_gram63
theorem box215_gram61_checked : box215_gram61.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram49_right = true :=
  Tree.checkToFrom_split_eq box215_gram61_run box215_gram61_left_eq box215_gram61_right_eq box215_gram62_checked box215_gram63_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
