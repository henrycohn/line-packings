module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box213.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box213.Bounds

/-! # Motion replay on coherence interval 213
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box213_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram49_right.bind (run (encodedSigns sides) 8 0x608175909083805363818195809571549183504175314031739498534351))).map Grid.toRows)
private def box213_gram59_run0 : Option (Grid 12) := box213_gram59_run0Rows.map Grid.ofRows
private theorem box213_gram59_run0_eq : (box213_gram49_right.bind (run (encodedSigns sides) 8 0x608175909083805363818195809571549183504175314031739498534351)) = box213_gram59_run0 := by decide +kernel

private def box213_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram59_run0.bind (run (encodedSigns sides) 7 0x6081759090838053638181958095))).map Grid.toRows)
private def box213_gram59_run8 : Option (Grid 12) := box213_gram59_run8Rows.map Grid.ofRows
private theorem box213_gram59_run8_eq : (box213_gram59_run0.bind (run (encodedSigns sides) 7 0x6081759090838053638181958095)) = box213_gram59_run8 := by decide +kernel

private theorem box213_gram59_run : box213_gram49_right.bind (run (encodedSigns sides) 15 0x608175909083805363818195809571549183504175314031739498534351) = box213_gram59_run8 :=
  run_from_eq (encodedSigns sides) 8 7 0x608175909083805363818195809571549183504175314031739498534351 box213_gram59_run0_eq (box213_gram59_run8_eq)

private def box213_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box213_gram59_run8 0 0 1 3 (49031630498059) false).map Grid.toRows)
private def box213_gram59_left : Option (Grid 12) := box213_gram59_leftRows.map Grid.ofRows
private theorem box213_gram59_left_eq : splitChild? (encodedSigns sides) box213_gram59_run8 0 0 1 3 (49031630498059) false = box213_gram59_left := by decide +kernel

private def box213_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box213_gram59_run8 0 0 1 3 (49031630498059) true).map Grid.toRows)
private def box213_gram59_right : Option (Grid 12) := box213_gram59_rightRows.map Grid.ofRows
private theorem box213_gram59_right_eq : splitChild? (encodedSigns sides) box213_gram59_run8 0 0 1 3 (49031630498059) true = box213_gram59_right := by decide +kernel

private def box213_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram59_left.bind (run (encodedSigns sides) 8 0x86737682867287628731863176313170731063a581957394a574715487939473a75391537082638173514351a7318731753165317310))).map Grid.toRows)
private def box213_gram60_run0 : Option (Grid 12) := box213_gram60_run0Rows.map Grid.ofRows
private theorem box213_gram60_run0_eq : (box213_gram59_left.bind (run (encodedSigns sides) 8 0x86737682867287628731863176313170731063a581957394a574715487939473a75391537082638173514351a7318731753165317310)) = box213_gram60_run0 := by decide +kernel

private def box213_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram60_run0.bind (run (encodedSigns sides) 8 0x86737682867287628731863176313170731063a581957394a574715487939473a75391537082))).map Grid.toRows)
private def box213_gram60_run8 : Option (Grid 12) := box213_gram60_run8Rows.map Grid.ofRows
private theorem box213_gram60_run8_eq : (box213_gram60_run0.bind (run (encodedSigns sides) 8 0x86737682867287628731863176313170731063a581957394a574715487939473a75391537082)) = box213_gram60_run8 := by decide +kernel

private def box213_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram60_run8.bind (run (encodedSigns sides) 8 0x86737682867287628731863176313170731063a58195))).map Grid.toRows)
private def box213_gram60_run16 : Option (Grid 12) := box213_gram60_run16Rows.map Grid.ofRows
private theorem box213_gram60_run16_eq : (box213_gram60_run8.bind (run (encodedSigns sides) 8 0x86737682867287628731863176313170731063a58195)) = box213_gram60_run16 := by decide +kernel

private def box213_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram60_run16.bind (run (encodedSigns sides) 3 0x867376828672))).map Grid.toRows)
private def box213_gram60_run24 : Option (Grid 12) := box213_gram60_run24Rows.map Grid.ofRows
private theorem box213_gram60_run24_eq : (box213_gram60_run16.bind (run (encodedSigns sides) 3 0x867376828672)) = box213_gram60_run24 := by decide +kernel

private theorem box213_gram60_run : box213_gram59_left.bind (run (encodedSigns sides) 27 0x86737682867287628731863176313170731063a581957394a574715487939473a75391537082638173514351a7318731753165317310) = box213_gram60_run24 :=
  run_from_eq (encodedSigns sides) 8 19 0x86737682867287628731863176313170731063a581957394a574715487939473a75391537082638173514351a7318731753165317310 box213_gram60_run0_eq (run_from_eq (encodedSigns sides) 8 11 0x86737682867287628731863176313170731063a581957394a574715487939473a75391537082 box213_gram60_run8_eq (run_from_eq (encodedSigns sides) 8 3 0x86737682867287628731863176313170731063a58195 box213_gram60_run16_eq (box213_gram60_run24_eq)))

def box213_gram60 : Tree 12 := .close 27 0x86737682867287628731863176313170731063a581957394a574715487939473a75391537082638173514351a7318731753165317310
private theorem box213_gram60_checked : box213_gram60.checkToFrom (encodedSigns sides) (finish box213Bounds) box213_gram59_left = true :=
  Tree.checkToFrom_close_eq box213_gram60_run (by decide +kernel)

private def box213_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram59_right.bind (run (encodedSigns sides) 8 0xa15343a673a4631043a671546081a7317531a950631073a4a0538053a143638160815041a731403143a6a18681957394915343516310))).map Grid.toRows)
private def box213_gram61_run0 : Option (Grid 12) := box213_gram61_run0Rows.map Grid.ofRows
private theorem box213_gram61_run0_eq : (box213_gram59_right.bind (run (encodedSigns sides) 8 0xa15343a673a4631043a671546081a7317531a950631073a4a0538053a143638160815041a731403143a6a18681957394915343516310)) = box213_gram61_run0 := by decide +kernel

private def box213_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram61_run0.bind (run (encodedSigns sides) 8 0xa15343a673a4631043a671546081a7317531a950631073a4a0538053a143638160815041a731))).map Grid.toRows)
private def box213_gram61_run8 : Option (Grid 12) := box213_gram61_run8Rows.map Grid.ofRows
private theorem box213_gram61_run8_eq : (box213_gram61_run0.bind (run (encodedSigns sides) 8 0xa15343a673a4631043a671546081a7317531a950631073a4a0538053a143638160815041a731)) = box213_gram61_run8 := by decide +kernel

private def box213_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram61_run8.bind (run (encodedSigns sides) 8 0xa15343a673a4631043a671546081a7317531a9506310))).map Grid.toRows)
private def box213_gram61_run16 : Option (Grid 12) := box213_gram61_run16Rows.map Grid.ofRows
private theorem box213_gram61_run16_eq : (box213_gram61_run8.bind (run (encodedSigns sides) 8 0xa15343a673a4631043a671546081a7317531a9506310)) = box213_gram61_run16 := by decide +kernel

private def box213_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram61_run16.bind (run (encodedSigns sides) 3 0xa15343a673a4))).map Grid.toRows)
private def box213_gram61_run24 : Option (Grid 12) := box213_gram61_run24Rows.map Grid.ofRows
private theorem box213_gram61_run24_eq : (box213_gram61_run16.bind (run (encodedSigns sides) 3 0xa15343a673a4)) = box213_gram61_run24 := by decide +kernel

private theorem box213_gram61_run : box213_gram59_right.bind (run (encodedSigns sides) 27 0xa15343a673a4631043a671546081a7317531a950631073a4a0538053a143638160815041a731403143a6a18681957394915343516310) = box213_gram61_run24 :=
  run_from_eq (encodedSigns sides) 8 19 0xa15343a673a4631043a671546081a7317531a950631073a4a0538053a143638160815041a731403143a6a18681957394915343516310 box213_gram61_run0_eq (run_from_eq (encodedSigns sides) 8 11 0xa15343a673a4631043a671546081a7317531a950631073a4a0538053a143638160815041a731 box213_gram61_run8_eq (run_from_eq (encodedSigns sides) 8 3 0xa15343a673a4631043a671546081a7317531a9506310 box213_gram61_run16_eq (box213_gram61_run24_eq)))

private def box213_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box213_gram61_run24 0 0 3 5 (-81716517990621) false).map Grid.toRows)
private def box213_gram61_left : Option (Grid 12) := box213_gram61_leftRows.map Grid.ofRows
private theorem box213_gram61_left_eq : splitChild? (encodedSigns sides) box213_gram61_run24 0 0 3 5 (-81716517990621) false = box213_gram61_left := by decide +kernel

private def box213_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box213_gram61_run24 0 0 3 5 (-81716517990621) true).map Grid.toRows)
private def box213_gram61_right : Option (Grid 12) := box213_gram61_rightRows.map Grid.ofRows
private theorem box213_gram61_right_eq : splitChild? (encodedSigns sides) box213_gram61_run24 0 0 3 5 (-81716517990621) true = box213_gram61_right := by decide +kernel

private def box213_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram61_left.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a95370826381873175316431819563a46431917070826381873175906310819573a471549083608398539153805343517531))).map Grid.toRows)
private def box213_gram62_run0 : Option (Grid 12) := box213_gram62_run0Rows.map Grid.ofRows
private theorem box213_gram62_run0_eq : (box213_gram61_left.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a95370826381873175316431819563a46431917070826381873175906310819573a471549083608398539153805343517531)) = box213_gram62_run0 := by decide +kernel

private def box213_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_run0.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a95370826381873175316431819563a46431917070826381873175906310819573a4))).map Grid.toRows)
private def box213_gram62_run8 : Option (Grid 12) := box213_gram62_run8Rows.map Grid.ofRows
private theorem box213_gram62_run8_eq : (box213_gram62_run0.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a95370826381873175316431819563a46431917070826381873175906310819573a4)) = box213_gram62_run8 := by decide +kernel

private def box213_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_run8.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a95370826381873175316431819563a46431))).map Grid.toRows)
private def box213_gram62_run16 : Option (Grid 12) := box213_gram62_run16Rows.map Grid.ofRows
private theorem box213_gram62_run16_eq : (box213_gram62_run8.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a95370826381873175316431819563a46431)) = box213_gram62_run16 := by decide +kernel

private def box213_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_run16.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a953))).map Grid.toRows)
private def box213_gram62_run24 : Option (Grid 12) := box213_gram62_run24Rows.map Grid.ofRows
private theorem box213_gram62_run24_eq : (box213_gram62_run16.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a953)) = box213_gram62_run24 := by decide +kernel

private def box213_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_run24.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082))).map Grid.toRows)
private def box213_gram62_run32 : Option (Grid 12) := box213_gram62_run32Rows.map Grid.ofRows
private theorem box213_gram62_run32_eq : (box213_gram62_run24.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082)) = box213_gram62_run32 := by decide +kernel

private def box213_gram62_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_run32.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731))).map Grid.toRows)
private def box213_gram62_run40 : Option (Grid 12) := box213_gram62_run40Rows.map Grid.ofRows
private theorem box213_gram62_run40_eq : (box213_gram62_run32.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731)) = box213_gram62_run40 := by decide +kernel

private def box213_gram62_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_run40.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6))).map Grid.toRows)
private def box213_gram62_run48 : Option (Grid 12) := box213_gram62_run48Rows.map Grid.ofRows
private theorem box213_gram62_run48_eq : (box213_gram62_run40.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6)) = box213_gram62_run48 := by decide +kernel

private def box213_gram62_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_run48.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a731873175316431))).map Grid.toRows)
private def box213_gram62_run56 : Option (Grid 12) := box213_gram62_run56Rows.map Grid.ofRows
private theorem box213_gram62_run56_eq : (box213_gram62_run48.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a731873175316431)) = box213_gram62_run56 := by decide +kernel

private def box213_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_run56.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a5747154))).map Grid.toRows)
private def box213_gram62_run64 : Option (Grid 12) := box213_gram62_run64Rows.map Grid.ofRows
private theorem box213_gram62_run64_eq : (box213_gram62_run56.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a5747154)) = box213_gram62_run64 := by decide +kernel

private def box213_gram62_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_run64.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a47154753165316431))).map Grid.toRows)
private def box213_gram62_run72 : Option (Grid 12) := box213_gram62_run72Rows.map Grid.ofRows
private theorem box213_gram62_run72_eq : (box213_gram62_run64.bind (run (encodedSigns sides) 8 0x43a660a5819573a463a47154753165316431)) = box213_gram62_run72 := by decide +kernel

private def box213_gram62_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_run72.bind (run (encodedSigns sides) 1 0x43a6))).map Grid.toRows)
private def box213_gram62_run80 : Option (Grid 12) := box213_gram62_run80Rows.map Grid.ofRows
private theorem box213_gram62_run80_eq : (box213_gram62_run72.bind (run (encodedSigns sides) 1 0x43a6)) = box213_gram62_run80 := by decide +kernel

private theorem box213_gram62_run : box213_gram61_left.bind (run (encodedSigns sides) 81 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a95370826381873175316431819563a46431917070826381873175906310819573a471549083608398539153805343517531) = box213_gram62_run80 :=
  run_from_eq (encodedSigns sides) 8 73 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a95370826381873175316431819563a46431917070826381873175906310819573a471549083608398539153805343517531 box213_gram62_run0_eq (run_from_eq (encodedSigns sides) 8 65 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a95370826381873175316431819563a46431917070826381873175906310819573a4 box213_gram62_run8_eq (run_from_eq (encodedSigns sides) 8 57 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a95370826381873175316431819563a46431 box213_gram62_run16_eq (run_from_eq (encodedSigns sides) 8 49 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a953 box213_gram62_run24_eq (run_from_eq (encodedSigns sides) 8 41 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082 box213_gram62_run32_eq (run_from_eq (encodedSigns sides) 8 33 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731 box213_gram62_run40_eq (run_from_eq (encodedSigns sides) 8 25 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6 box213_gram62_run48_eq (run_from_eq (encodedSigns sides) 8 17 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a731873175316431 box213_gram62_run56_eq (run_from_eq (encodedSigns sides) 8 9 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a5747154 box213_gram62_run64_eq (run_from_eq (encodedSigns sides) 8 1 0x43a660a5819573a463a47154753165316431 box213_gram62_run72_eq (box213_gram62_run80_eq))))))))))

private def box213_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box213_gram62_run80 0 0 1 3 (59701510977536) false).map Grid.toRows)
private def box213_gram62_left : Option (Grid 12) := box213_gram62_leftRows.map Grid.ofRows
private theorem box213_gram62_left_eq : splitChild? (encodedSigns sides) box213_gram62_run80 0 0 1 3 (59701510977536) false = box213_gram62_left := by decide +kernel

private def box213_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box213_gram62_run80 0 0 1 3 (59701510977536) true).map Grid.toRows)
private def box213_gram62_right : Option (Grid 12) := box213_gram62_rightRows.map Grid.ofRows
private theorem box213_gram62_right_eq : splitChild? (encodedSigns sides) box213_gram62_run80 0 0 1 3 (59701510977536) true = box213_gram62_right := by decide +kernel

private def box213_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_left.bind (run (encodedSigns sides) 8 0x64a343a163816451653165a8a186819563a4a574a893a9539153a14386724351a731873176317531643173106310))).map Grid.toRows)
private def box213_gram63_run0 : Option (Grid 12) := box213_gram63_run0Rows.map Grid.ofRows
private theorem box213_gram63_run0_eq : (box213_gram62_left.bind (run (encodedSigns sides) 8 0x64a343a163816451653165a8a186819563a4a574a893a9539153a14386724351a731873176317531643173106310)) = box213_gram63_run0 := by decide +kernel

private def box213_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram63_run0.bind (run (encodedSigns sides) 8 0x64a343a163816451653165a8a186819563a4a574a893a9539153a1438672))).map Grid.toRows)
private def box213_gram63_run8 : Option (Grid 12) := box213_gram63_run8Rows.map Grid.ofRows
private theorem box213_gram63_run8_eq : (box213_gram63_run0.bind (run (encodedSigns sides) 8 0x64a343a163816451653165a8a186819563a4a574a893a9539153a1438672)) = box213_gram63_run8 := by decide +kernel

private def box213_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram63_run8.bind (run (encodedSigns sides) 7 0x64a343a163816451653165a8a186))).map Grid.toRows)
private def box213_gram63_run16 : Option (Grid 12) := box213_gram63_run16Rows.map Grid.ofRows
private theorem box213_gram63_run16_eq : (box213_gram63_run8.bind (run (encodedSigns sides) 7 0x64a343a163816451653165a8a186)) = box213_gram63_run16 := by decide +kernel

private theorem box213_gram63_run : box213_gram62_left.bind (run (encodedSigns sides) 23 0x64a343a163816451653165a8a186819563a4a574a893a9539153a14386724351a731873176317531643173106310) = box213_gram63_run16 :=
  run_from_eq (encodedSigns sides) 8 15 0x64a343a163816451653165a8a186819563a4a574a893a9539153a14386724351a731873176317531643173106310 box213_gram63_run0_eq (run_from_eq (encodedSigns sides) 8 7 0x64a343a163816451653165a8a186819563a4a574a893a9539153a1438672 box213_gram63_run8_eq (box213_gram63_run16_eq))

def box213_gram63 : Tree 12 := .close 23 0x64a343a163816451653165a8a186819563a4a574a893a9539153a14386724351a731873176317531643173106310
private theorem box213_gram63_checked : box213_gram63.checkToFrom (encodedSigns sides) (finish box213Bounds) box213_gram62_left = true :=
  Tree.checkToFrom_close_eq box213_gram63_run (by decide +kernel)

private def box213_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram62_right.bind (run (encodedSigns sides) 8 0x8762873186317631731063103186819573a463a4715491737082867287317631753164317590731043a6819573a463a47154908391537082435187317531643180316310))).map Grid.toRows)
private def box213_gram64_run0 : Option (Grid 12) := box213_gram64_run0Rows.map Grid.ofRows
private theorem box213_gram64_run0_eq : (box213_gram62_right.bind (run (encodedSigns sides) 8 0x8762873186317631731063103186819573a463a4715491737082867287317631753164317590731043a6819573a463a47154908391537082435187317531643180316310)) = box213_gram64_run0 := by decide +kernel

private def box213_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram64_run0.bind (run (encodedSigns sides) 8 0x8762873186317631731063103186819573a463a4715491737082867287317631753164317590731043a6819573a463a471549083))).map Grid.toRows)
private def box213_gram64_run8 : Option (Grid 12) := box213_gram64_run8Rows.map Grid.ofRows
private theorem box213_gram64_run8_eq : (box213_gram64_run0.bind (run (encodedSigns sides) 8 0x8762873186317631731063103186819573a463a4715491737082867287317631753164317590731043a6819573a463a471549083)) = box213_gram64_run8 := by decide +kernel

private def box213_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram64_run8.bind (run (encodedSigns sides) 8 0x8762873186317631731063103186819573a463a471549173708286728731763175316431))).map Grid.toRows)
private def box213_gram64_run16 : Option (Grid 12) := box213_gram64_run16Rows.map Grid.ofRows
private theorem box213_gram64_run16_eq : (box213_gram64_run8.bind (run (encodedSigns sides) 8 0x8762873186317631731063103186819573a463a471549173708286728731763175316431)) = box213_gram64_run16 := by decide +kernel

private def box213_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram64_run16.bind (run (encodedSigns sides) 8 0x8762873186317631731063103186819573a463a4))).map Grid.toRows)
private def box213_gram64_run24 : Option (Grid 12) := box213_gram64_run24Rows.map Grid.ofRows
private theorem box213_gram64_run24_eq : (box213_gram64_run16.bind (run (encodedSigns sides) 8 0x8762873186317631731063103186819573a463a4)) = box213_gram64_run24 := by decide +kernel

private def box213_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram64_run24.bind (run (encodedSigns sides) 2 0x87628731))).map Grid.toRows)
private def box213_gram64_run32 : Option (Grid 12) := box213_gram64_run32Rows.map Grid.ofRows
private theorem box213_gram64_run32_eq : (box213_gram64_run24.bind (run (encodedSigns sides) 2 0x87628731)) = box213_gram64_run32 := by decide +kernel

private theorem box213_gram64_run : box213_gram62_right.bind (run (encodedSigns sides) 34 0x8762873186317631731063103186819573a463a4715491737082867287317631753164317590731043a6819573a463a47154908391537082435187317531643180316310) = box213_gram64_run32 :=
  run_from_eq (encodedSigns sides) 8 26 0x8762873186317631731063103186819573a463a4715491737082867287317631753164317590731043a6819573a463a47154908391537082435187317531643180316310 box213_gram64_run0_eq (run_from_eq (encodedSigns sides) 8 18 0x8762873186317631731063103186819573a463a4715491737082867287317631753164317590731043a6819573a463a471549083 box213_gram64_run8_eq (run_from_eq (encodedSigns sides) 8 10 0x8762873186317631731063103186819573a463a471549173708286728731763175316431 box213_gram64_run16_eq (run_from_eq (encodedSigns sides) 8 2 0x8762873186317631731063103186819573a463a4 box213_gram64_run24_eq (box213_gram64_run32_eq))))

def box213_gram64 : Tree 12 := .close 34 0x8762873186317631731063103186819573a463a4715491737082867287317631753164317590731043a6819573a463a47154908391537082435187317531643180316310
private theorem box213_gram64_checked : box213_gram64.checkToFrom (encodedSigns sides) (finish box213Bounds) box213_gram62_right = true :=
  Tree.checkToFrom_close_eq box213_gram64_run (by decide +kernel)

def box213_gram62 : Tree 12 := .split 81 0x43a660a5819573a463a4715475316531643143a66431917043a673a463a4a57471548793a15370826381a73187317531643143a6819573a463a463816431917043a6819563a47394a574708263819451a731873164319170a186819563a471547082873175316431917063a47154a893a95370826381873175316431819563a46431917070826381873175906310819573a471549083608398539153805343517531 1 3 (59701510977536) box213_gram63 box213_gram64
private theorem box213_gram62_checked : box213_gram62.checkToFrom (encodedSigns sides) (finish box213Bounds) box213_gram61_left = true :=
  Tree.checkToFrom_split_eq box213_gram62_run box213_gram62_left_eq box213_gram62_right_eq box213_gram63_checked box213_gram64_checked

private def box213_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram61_right.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173a953a153867287317631753165317590631063a560a5819573a47394a574715490839853915380534351a73175316531))).map Grid.toRows)
private def box213_gram65_run0 : Option (Grid 12) := box213_gram65_run0Rows.map Grid.ofRows
private theorem box213_gram65_run0_eq : (box213_gram61_right.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173a953a153867287317631753165317590631063a560a5819573a47394a574715490839853915380534351a73175316531)) = box213_gram65_run0 := by decide +kernel

private def box213_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram65_run0.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173a953a153867287317631753165317590631063a560a5819573a47394a5747154))).map Grid.toRows)
private def box213_gram65_run8 : Option (Grid 12) := box213_gram65_run8Rows.map Grid.ofRows
private theorem box213_gram65_run8_eq : (box213_gram65_run0.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173a953a153867287317631753165317590631063a560a5819573a47394a5747154)) = box213_gram65_run8 := by decide +kernel

private def box213_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram65_run8.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173a953a153867287317631753165317590))).map Grid.toRows)
private def box213_gram65_run16 : Option (Grid 12) := box213_gram65_run16Rows.map Grid.ofRows
private theorem box213_gram65_run16_eq : (box213_gram65_run8.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173a953a153867287317631753165317590)) = box213_gram65_run16 := by decide +kernel

private def box213_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram65_run16.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173))).map Grid.toRows)
private def box213_gram65_run24 : Option (Grid 12) := box213_gram65_run24Rows.map Grid.ofRows
private theorem box213_gram65_run24_eq : (box213_gram65_run16.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173)) = box213_gram65_run24 := by decide +kernel

private def box213_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram65_run24.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a186))).map Grid.toRows)
private def box213_gram65_run32 : Option (Grid 12) := box213_gram65_run32Rows.map Grid.ofRows
private theorem box213_gram65_run32_eq : (box213_gram65_run24.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a186)) = box213_gram65_run32 := by decide +kernel

private def box213_gram65_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box213_gram65_run32.bind (run (encodedSigns sides) 1 0x8653))).map Grid.toRows)
private def box213_gram65_run40 : Option (Grid 12) := box213_gram65_run40Rows.map Grid.ofRows
private theorem box213_gram65_run40_eq : (box213_gram65_run32.bind (run (encodedSigns sides) 1 0x8653)) = box213_gram65_run40 := by decide +kernel

private theorem box213_gram65_run : box213_gram61_right.bind (run (encodedSigns sides) 41 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173a953a153867287317631753165317590631063a560a5819573a47394a574715490839853915380534351a73175316531) = box213_gram65_run40 :=
  run_from_eq (encodedSigns sides) 8 33 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173a953a153867287317631753165317590631063a560a5819573a47394a574715490839853915380534351a73175316531 box213_gram65_run0_eq (run_from_eq (encodedSigns sides) 8 25 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173a953a153867287317631753165317590631063a560a5819573a47394a5747154 box213_gram65_run8_eq (run_from_eq (encodedSigns sides) 8 17 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173a953a153867287317631753165317590 box213_gram65_run16_eq (run_from_eq (encodedSigns sides) 8 9 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173 box213_gram65_run24_eq (run_from_eq (encodedSigns sides) 8 1 0x8653867287a1536163517631653165a8a186 box213_gram65_run32_eq (box213_gram65_run40_eq)))))

def box213_gram65 : Tree 12 := .close 41 0x8653867287a1536163517631653165a8a18663a58195a5747154a893a79387939173a953a153867287317631753165317590631063a560a5819573a47394a574715490839853915380534351a73175316531
private theorem box213_gram65_checked : box213_gram65.checkToFrom (encodedSigns sides) (finish box213Bounds) box213_gram61_right = true :=
  Tree.checkToFrom_close_eq box213_gram65_run (by decide +kernel)

def box213_gram61 : Tree 12 := .split 27 0xa15343a673a4631043a671546081a7317531a950631073a4a0538053a143638160815041a731403143a6a18681957394915343516310 3 5 (-81716517990621) box213_gram62 box213_gram65
private theorem box213_gram61_checked : box213_gram61.checkToFrom (encodedSigns sides) (finish box213Bounds) box213_gram59_right = true :=
  Tree.checkToFrom_split_eq box213_gram61_run box213_gram61_left_eq box213_gram61_right_eq box213_gram62_checked box213_gram65_checked

def box213_gram59 : Tree 12 := .split 15 0x608175909083805363818195809571549183504175314031739498534351 1 3 (49031630498059) box213_gram60 box213_gram61
theorem box213_gram59_checked : box213_gram59.checkToFrom (encodedSigns sides) (finish box213Bounds) box213_gram49_right = true :=
  Tree.checkToFrom_split_eq box213_gram59_run box213_gram59_left_eq box213_gram59_right_eq box213_gram60_checked box213_gram61_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
