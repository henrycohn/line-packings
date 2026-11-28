module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box214.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box214.Bounds

/-! # Motion replay on coherence interval 214
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box214_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram49_right.bind (run (encodedSigns sides) 8 0x608175909083805363818195809571549183504175314031739498534351))).map Grid.toRows)
private def box214_gram59_run0 : Option (Grid 12) := box214_gram59_run0Rows.map Grid.ofRows
private theorem box214_gram59_run0_eq : (box214_gram49_right.bind (run (encodedSigns sides) 8 0x608175909083805363818195809571549183504175314031739498534351)) = box214_gram59_run0 := by decide +kernel

private def box214_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram59_run0.bind (run (encodedSigns sides) 7 0x6081759090838053638181958095))).map Grid.toRows)
private def box214_gram59_run8 : Option (Grid 12) := box214_gram59_run8Rows.map Grid.ofRows
private theorem box214_gram59_run8_eq : (box214_gram59_run0.bind (run (encodedSigns sides) 7 0x6081759090838053638181958095)) = box214_gram59_run8 := by decide +kernel

private theorem box214_gram59_run : box214_gram49_right.bind (run (encodedSigns sides) 15 0x608175909083805363818195809571549183504175314031739498534351) = box214_gram59_run8 :=
  run_from_eq (encodedSigns sides) 8 7 0x608175909083805363818195809571549183504175314031739498534351 box214_gram59_run0_eq (box214_gram59_run8_eq)

private def box214_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box214_gram59_run8 0 0 1 3 (49083066679189) false).map Grid.toRows)
private def box214_gram59_left : Option (Grid 12) := box214_gram59_leftRows.map Grid.ofRows
private theorem box214_gram59_left_eq : splitChild? (encodedSigns sides) box214_gram59_run8 0 0 1 3 (49083066679189) false = box214_gram59_left := by decide +kernel

private def box214_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box214_gram59_run8 0 0 1 3 (49083066679189) true).map Grid.toRows)
private def box214_gram59_right : Option (Grid 12) := box214_gram59_rightRows.map Grid.ofRows
private theorem box214_gram59_right_eq : splitChild? (encodedSigns sides) box214_gram59_run8 0 0 1 3 (49083066679189) true = box214_gram59_right := by decide +kernel

private def box214_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram59_left.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a753975391537082638173514351a73187317531653180317310))).map Grid.toRows)
private def box214_gram60_run0 : Option (Grid 12) := box214_gram60_run0Rows.map Grid.ofRows
private theorem box214_gram60_run0_eq : (box214_gram59_left.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a753975391537082638173514351a73187317531653180317310)) = box214_gram60_run0 := by decide +kernel

private def box214_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram60_run0.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a7539753915370826381))).map Grid.toRows)
private def box214_gram60_run8 : Option (Grid 12) := box214_gram60_run8Rows.map Grid.ofRows
private theorem box214_gram60_run8_eq : (box214_gram60_run0.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a7539753915370826381)) = box214_gram60_run8 := by decide +kernel

private def box214_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram60_run8.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154))).map Grid.toRows)
private def box214_gram60_run16 : Option (Grid 12) := box214_gram60_run16Rows.map Grid.ofRows
private theorem box214_gram60_run16_eq : (box214_gram60_run8.bind (run (encodedSigns sides) 8 0x8673768286728762735187318631763175903170731063a581957394a5747154)) = box214_gram60_run16 := by decide +kernel

private def box214_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram60_run16.bind (run (encodedSigns sides) 8 0x86737682867287627351873186317631))).map Grid.toRows)
private def box214_gram60_run24 : Option (Grid 12) := box214_gram60_run24Rows.map Grid.ofRows
private theorem box214_gram60_run24_eq : (box214_gram60_run16.bind (run (encodedSigns sides) 8 0x86737682867287627351873186317631)) = box214_gram60_run24 := by decide +kernel

private theorem box214_gram60_run : box214_gram59_left.bind (run (encodedSigns sides) 32 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a753975391537082638173514351a73187317531653180317310) = box214_gram60_run24 :=
  run_from_eq (encodedSigns sides) 8 24 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a753975391537082638173514351a73187317531653180317310 box214_gram60_run0_eq (run_from_eq (encodedSigns sides) 8 16 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a7539753915370826381 box214_gram60_run8_eq (run_from_eq (encodedSigns sides) 8 8 0x8673768286728762735187318631763175903170731063a581957394a5747154 box214_gram60_run16_eq (box214_gram60_run24_eq)))

def box214_gram60 : Tree 12 := .close 32 0x8673768286728762735187318631763175903170731063a581957394a5747154879394739073a753975391537082638173514351a73187317531653180317310
private theorem box214_gram60_checked : box214_gram60.checkToFrom (encodedSigns sides) (finish box214Bounds) box214_gram59_left = true :=
  Tree.checkToFrom_close_eq box214_gram60_run (by decide +kernel)

private def box214_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram59_right.bind (run (encodedSigns sides) 8 0xa153a05370828731a5747154a731753173a47154753143a673a4631071546081a7317531a1538053a14363815041403143a6a18681957394915343516310))).map Grid.toRows)
private def box214_gram61_run0 : Option (Grid 12) := box214_gram61_run0Rows.map Grid.ofRows
private theorem box214_gram61_run0_eq : (box214_gram59_right.bind (run (encodedSigns sides) 8 0xa153a05370828731a5747154a731753173a47154753143a673a4631071546081a7317531a1538053a14363815041403143a6a18681957394915343516310)) = box214_gram61_run0 := by decide +kernel

private def box214_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram61_run0.bind (run (encodedSigns sides) 8 0xa153a05370828731a5747154a731753173a47154753143a673a4631071546081a7317531a1538053a14363815041))).map Grid.toRows)
private def box214_gram61_run8 : Option (Grid 12) := box214_gram61_run8Rows.map Grid.ofRows
private theorem box214_gram61_run8_eq : (box214_gram61_run0.bind (run (encodedSigns sides) 8 0xa153a05370828731a5747154a731753173a47154753143a673a4631071546081a7317531a1538053a14363815041)) = box214_gram61_run8 := by decide +kernel

private def box214_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram61_run8.bind (run (encodedSigns sides) 8 0xa153a05370828731a5747154a731753173a47154753143a673a463107154))).map Grid.toRows)
private def box214_gram61_run16 : Option (Grid 12) := box214_gram61_run16Rows.map Grid.ofRows
private theorem box214_gram61_run16_eq : (box214_gram61_run8.bind (run (encodedSigns sides) 8 0xa153a05370828731a5747154a731753173a47154753143a673a463107154)) = box214_gram61_run16 := by decide +kernel

private def box214_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram61_run16.bind (run (encodedSigns sides) 7 0xa153a05370828731a5747154a731))).map Grid.toRows)
private def box214_gram61_run24 : Option (Grid 12) := box214_gram61_run24Rows.map Grid.ofRows
private theorem box214_gram61_run24_eq : (box214_gram61_run16.bind (run (encodedSigns sides) 7 0xa153a05370828731a5747154a731)) = box214_gram61_run24 := by decide +kernel

private theorem box214_gram61_run : box214_gram59_right.bind (run (encodedSigns sides) 31 0xa153a05370828731a5747154a731753173a47154753143a673a4631071546081a7317531a1538053a14363815041403143a6a18681957394915343516310) = box214_gram61_run24 :=
  run_from_eq (encodedSigns sides) 8 23 0xa153a05370828731a5747154a731753173a47154753143a673a4631071546081a7317531a1538053a14363815041403143a6a18681957394915343516310 box214_gram61_run0_eq (run_from_eq (encodedSigns sides) 8 15 0xa153a05370828731a5747154a731753173a47154753143a673a4631071546081a7317531a1538053a14363815041 box214_gram61_run8_eq (run_from_eq (encodedSigns sides) 8 7 0xa153a05370828731a5747154a731753173a47154753143a673a463107154 box214_gram61_run16_eq (box214_gram61_run24_eq)))

private def box214_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box214_gram61_run24 0 0 3 5 (-81725932962445) false).map Grid.toRows)
private def box214_gram61_left : Option (Grid 12) := box214_gram61_leftRows.map Grid.ofRows
private theorem box214_gram61_left_eq : splitChild? (encodedSigns sides) box214_gram61_run24 0 0 3 5 (-81725932962445) false = box214_gram61_left := by decide +kernel

private def box214_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box214_gram61_run24 0 0 3 5 (-81725932962445) true).map Grid.toRows)
private def box214_gram61_right : Option (Grid 12) := box214_gram61_rightRows.map Grid.ofRows
private theorem box214_gram61_right_eq : splitChild? (encodedSigns sides) box214_gram61_run24 0 0 3 5 (-81725932962445) true = box214_gram61_right := by decide +kernel

private def box214_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram61_left.bind (run (encodedSigns sides) 8 0x60a563a4a574a73175316531643165a8a18663a4643163a4a5747154a8938793a9536431638181959170a0537082a731873175317590819573a490839853915380534351a950))).map Grid.toRows)
private def box214_gram62_run0 : Option (Grid 12) := box214_gram62_run0Rows.map Grid.ofRows
private theorem box214_gram62_run0_eq : (box214_gram61_left.bind (run (encodedSigns sides) 8 0x60a563a4a574a73175316531643165a8a18663a4643163a4a5747154a8938793a9536431638181959170a0537082a731873175317590819573a490839853915380534351a950)) = box214_gram62_run0 := by decide +kernel

private def box214_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram62_run0.bind (run (encodedSigns sides) 8 0x60a563a4a574a73175316531643165a8a18663a4643163a4a5747154a8938793a9536431638181959170a0537082a731873175317590))).map Grid.toRows)
private def box214_gram62_run8 : Option (Grid 12) := box214_gram62_run8Rows.map Grid.ofRows
private theorem box214_gram62_run8_eq : (box214_gram62_run0.bind (run (encodedSigns sides) 8 0x60a563a4a574a73175316531643165a8a18663a4643163a4a5747154a8938793a9536431638181959170a0537082a731873175317590)) = box214_gram62_run8 := by decide +kernel

private def box214_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram62_run8.bind (run (encodedSigns sides) 8 0x60a563a4a574a73175316531643165a8a18663a4643163a4a5747154a8938793a95364316381))).map Grid.toRows)
private def box214_gram62_run16 : Option (Grid 12) := box214_gram62_run16Rows.map Grid.ofRows
private theorem box214_gram62_run16_eq : (box214_gram62_run8.bind (run (encodedSigns sides) 8 0x60a563a4a574a73175316531643165a8a18663a4643163a4a5747154a8938793a95364316381)) = box214_gram62_run16 := by decide +kernel

private def box214_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram62_run16.bind (run (encodedSigns sides) 8 0x60a563a4a574a73175316531643165a8a18663a46431))).map Grid.toRows)
private def box214_gram62_run24 : Option (Grid 12) := box214_gram62_run24Rows.map Grid.ofRows
private theorem box214_gram62_run24_eq : (box214_gram62_run16.bind (run (encodedSigns sides) 8 0x60a563a4a574a73175316531643165a8a18663a46431)) = box214_gram62_run24 := by decide +kernel

private def box214_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram62_run24.bind (run (encodedSigns sides) 3 0x60a563a4a574))).map Grid.toRows)
private def box214_gram62_run32 : Option (Grid 12) := box214_gram62_run32Rows.map Grid.ofRows
private theorem box214_gram62_run32_eq : (box214_gram62_run24.bind (run (encodedSigns sides) 3 0x60a563a4a574)) = box214_gram62_run32 := by decide +kernel

private theorem box214_gram62_run : box214_gram61_left.bind (run (encodedSigns sides) 35 0x60a563a4a574a73175316531643165a8a18663a4643163a4a5747154a8938793a9536431638181959170a0537082a731873175317590819573a490839853915380534351a950) = box214_gram62_run32 :=
  run_from_eq (encodedSigns sides) 8 27 0x60a563a4a574a73175316531643165a8a18663a4643163a4a5747154a8938793a9536431638181959170a0537082a731873175317590819573a490839853915380534351a950 box214_gram62_run0_eq (run_from_eq (encodedSigns sides) 8 19 0x60a563a4a574a73175316531643165a8a18663a4643163a4a5747154a8938793a9536431638181959170a0537082a731873175317590 box214_gram62_run8_eq (run_from_eq (encodedSigns sides) 8 11 0x60a563a4a574a73175316531643165a8a18663a4643163a4a5747154a8938793a95364316381 box214_gram62_run16_eq (run_from_eq (encodedSigns sides) 8 3 0x60a563a4a574a73175316531643165a8a18663a46431 box214_gram62_run24_eq (box214_gram62_run32_eq))))

private def box214_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box214_gram62_run32 0 0 1 3 (59745221884128) false).map Grid.toRows)
private def box214_gram62_left : Option (Grid 12) := box214_gram62_leftRows.map Grid.ofRows
private theorem box214_gram62_left_eq : splitChild? (encodedSigns sides) box214_gram62_run32 0 0 1 3 (59745221884128) false = box214_gram62_left := by decide +kernel

private def box214_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box214_gram62_run32 0 0 1 3 (59745221884128) true).map Grid.toRows)
private def box214_gram62_right : Option (Grid 12) := box214_gram62_rightRows.map Grid.ofRows
private theorem box214_gram62_right_eq : splitChild? (encodedSigns sides) box214_gram62_run32 0 0 1 3 (59745221884128) true = box214_gram62_right := by decide +kernel

private def box214_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram62_left.bind (run (encodedSigns sides) 8 0xa154a5636381a5416531a186819563a4a893a9539153a1438672435187317631643173106310))).map Grid.toRows)
private def box214_gram63_run0 : Option (Grid 12) := box214_gram63_run0Rows.map Grid.ofRows
private theorem box214_gram63_run0_eq : (box214_gram62_left.bind (run (encodedSigns sides) 8 0xa154a5636381a5416531a186819563a4a893a9539153a1438672435187317631643173106310)) = box214_gram63_run0 := by decide +kernel

private def box214_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram63_run0.bind (run (encodedSigns sides) 8 0xa154a5636381a5416531a186819563a4a893a9539153))).map Grid.toRows)
private def box214_gram63_run8 : Option (Grid 12) := box214_gram63_run8Rows.map Grid.ofRows
private theorem box214_gram63_run8_eq : (box214_gram63_run0.bind (run (encodedSigns sides) 8 0xa154a5636381a5416531a186819563a4a893a9539153)) = box214_gram63_run8 := by decide +kernel

private def box214_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram63_run8.bind (run (encodedSigns sides) 3 0xa154a5636381))).map Grid.toRows)
private def box214_gram63_run16 : Option (Grid 12) := box214_gram63_run16Rows.map Grid.ofRows
private theorem box214_gram63_run16_eq : (box214_gram63_run8.bind (run (encodedSigns sides) 3 0xa154a5636381)) = box214_gram63_run16 := by decide +kernel

private theorem box214_gram63_run : box214_gram62_left.bind (run (encodedSigns sides) 19 0xa154a5636381a5416531a186819563a4a893a9539153a1438672435187317631643173106310) = box214_gram63_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0xa154a5636381a5416531a186819563a4a893a9539153a1438672435187317631643173106310 box214_gram63_run0_eq (run_from_eq (encodedSigns sides) 8 3 0xa154a5636381a5416531a186819563a4a893a9539153 box214_gram63_run8_eq (box214_gram63_run16_eq))

def box214_gram63 : Tree 12 := .close 19 0xa154a5636381a5416531a186819563a4a893a9539153a1438672435187317631643173106310
private theorem box214_gram63_checked : box214_gram63.checkToFrom (encodedSigns sides) (finish box214Bounds) box214_gram62_left = true :=
  Tree.checkToFrom_close_eq box214_gram63_run (by decide +kernel)

private def box214_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram62_right.bind (run (encodedSigns sides) 8 0x6583867263818731763165317310819573a463a471549173708286728731763175316431759043a6819573a463a47394715490839153945143517531643180316310))).map Grid.toRows)
private def box214_gram64_run0 : Option (Grid 12) := box214_gram64_run0Rows.map Grid.ofRows
private theorem box214_gram64_run0_eq : (box214_gram62_right.bind (run (encodedSigns sides) 8 0x6583867263818731763165317310819573a463a471549173708286728731763175316431759043a6819573a463a47394715490839153945143517531643180316310)) = box214_gram64_run0 := by decide +kernel

private def box214_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram64_run0.bind (run (encodedSigns sides) 8 0x6583867263818731763165317310819573a463a471549173708286728731763175316431759043a6819573a463a473947154))).map Grid.toRows)
private def box214_gram64_run8 : Option (Grid 12) := box214_gram64_run8Rows.map Grid.ofRows
private theorem box214_gram64_run8_eq : (box214_gram64_run0.bind (run (encodedSigns sides) 8 0x6583867263818731763165317310819573a463a471549173708286728731763175316431759043a6819573a463a473947154)) = box214_gram64_run8 := by decide +kernel

private def box214_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram64_run8.bind (run (encodedSigns sides) 8 0x6583867263818731763165317310819573a463a47154917370828672873176317531))).map Grid.toRows)
private def box214_gram64_run16 : Option (Grid 12) := box214_gram64_run16Rows.map Grid.ofRows
private theorem box214_gram64_run16_eq : (box214_gram64_run8.bind (run (encodedSigns sides) 8 0x6583867263818731763165317310819573a463a47154917370828672873176317531)) = box214_gram64_run16 := by decide +kernel

private def box214_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram64_run16.bind (run (encodedSigns sides) 8 0x6583867263818731763165317310819573a4))).map Grid.toRows)
private def box214_gram64_run24 : Option (Grid 12) := box214_gram64_run24Rows.map Grid.ofRows
private theorem box214_gram64_run24_eq : (box214_gram64_run16.bind (run (encodedSigns sides) 8 0x6583867263818731763165317310819573a4)) = box214_gram64_run24 := by decide +kernel

private def box214_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram64_run24.bind (run (encodedSigns sides) 1 0x6583))).map Grid.toRows)
private def box214_gram64_run32 : Option (Grid 12) := box214_gram64_run32Rows.map Grid.ofRows
private theorem box214_gram64_run32_eq : (box214_gram64_run24.bind (run (encodedSigns sides) 1 0x6583)) = box214_gram64_run32 := by decide +kernel

private theorem box214_gram64_run : box214_gram62_right.bind (run (encodedSigns sides) 33 0x6583867263818731763165317310819573a463a471549173708286728731763175316431759043a6819573a463a47394715490839153945143517531643180316310) = box214_gram64_run32 :=
  run_from_eq (encodedSigns sides) 8 25 0x6583867263818731763165317310819573a463a471549173708286728731763175316431759043a6819573a463a47394715490839153945143517531643180316310 box214_gram64_run0_eq (run_from_eq (encodedSigns sides) 8 17 0x6583867263818731763165317310819573a463a471549173708286728731763175316431759043a6819573a463a473947154 box214_gram64_run8_eq (run_from_eq (encodedSigns sides) 8 9 0x6583867263818731763165317310819573a463a47154917370828672873176317531 box214_gram64_run16_eq (run_from_eq (encodedSigns sides) 8 1 0x6583867263818731763165317310819573a4 box214_gram64_run24_eq (box214_gram64_run32_eq))))

def box214_gram64 : Tree 12 := .close 33 0x6583867263818731763165317310819573a463a471549173708286728731763175316431759043a6819573a463a47394715490839153945143517531643180316310
private theorem box214_gram64_checked : box214_gram64.checkToFrom (encodedSigns sides) (finish box214Bounds) box214_gram62_right = true :=
  Tree.checkToFrom_close_eq box214_gram64_run (by decide +kernel)

def box214_gram62 : Tree 12 := .split 35 0x60a563a4a574a73175316531643165a8a18663a4643163a4a5747154a8938793a9536431638181959170a0537082a731873175317590819573a490839853915380534351a950 1 3 (59745221884128) box214_gram63 box214_gram64
private theorem box214_gram62_checked : box214_gram62.checkToFrom (encodedSigns sides) (finish box214Bounds) box214_gram61_left = true :=
  Tree.checkToFrom_split_eq box214_gram62_run box214_gram62_left_eq box214_gram62_right_eq box214_gram63_checked box214_gram64_checked

private def box214_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram61_right.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653175906310a18663a560a5819573a47394a5747154a8939083a9539853915380534351a731753165319170a950))).map Grid.toRows)
private def box214_gram65_run0 : Option (Grid 12) := box214_gram65_run0Rows.map Grid.ofRows
private theorem box214_gram65_run0_eq : (box214_gram61_right.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653175906310a18663a560a5819573a47394a5747154a8939083a9539853915380534351a731753165319170a950)) = box214_gram65_run0 := by decide +kernel

private def box214_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram65_run0.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653175906310a18663a560a5819573a47394a5747154a8939083a9539853))).map Grid.toRows)
private def box214_gram65_run8 : Option (Grid 12) := box214_gram65_run8Rows.map Grid.ofRows
private theorem box214_gram65_run8_eq : (box214_gram65_run0.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653175906310a18663a560a5819573a47394a5747154a8939083a9539853)) = box214_gram65_run8 := by decide +kernel

private def box214_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram65_run8.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653175906310a18663a560a58195))).map Grid.toRows)
private def box214_gram65_run16 : Option (Grid 12) := box214_gram65_run16Rows.map Grid.ofRows
private theorem box214_gram65_run16_eq : (box214_gram65_run8.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653175906310a18663a560a58195)) = box214_gram65_run16 := by decide +kernel

private def box214_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram65_run16.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a153867287317631))).map Grid.toRows)
private def box214_gram65_run24 : Option (Grid 12) := box214_gram65_run24Rows.map Grid.ofRows
private theorem box214_gram65_run24_eq : (box214_gram65_run16.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a153867287317631)) = box214_gram65_run24 := by decide +kernel

private def box214_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram65_run24.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3))).map Grid.toRows)
private def box214_gram65_run32 : Option (Grid 12) := box214_gram65_run32Rows.map Grid.ofRows
private theorem box214_gram65_run32_eq : (box214_gram65_run24.bind (run (encodedSigns sides) 8 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3)) = box214_gram65_run32 := by decide +kernel

private def box214_gram65_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box214_gram65_run32.bind (run (encodedSigns sides) 7 0x8653867287a15361635176316531))).map Grid.toRows)
private def box214_gram65_run40 : Option (Grid 12) := box214_gram65_run40Rows.map Grid.ofRows
private theorem box214_gram65_run40_eq : (box214_gram65_run32.bind (run (encodedSigns sides) 7 0x8653867287a15361635176316531)) = box214_gram65_run40 := by decide +kernel

private theorem box214_gram65_run : box214_gram61_right.bind (run (encodedSigns sides) 47 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653175906310a18663a560a5819573a47394a5747154a8939083a9539853915380534351a731753165319170a950) = box214_gram65_run40 :=
  run_from_eq (encodedSigns sides) 8 39 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653175906310a18663a560a5819573a47394a5747154a8939083a9539853915380534351a731753165319170a950 box214_gram65_run0_eq (run_from_eq (encodedSigns sides) 8 31 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653175906310a18663a560a5819573a47394a5747154a8939083a9539853 box214_gram65_run8_eq (run_from_eq (encodedSigns sides) 8 23 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653175906310a18663a560a58195 box214_gram65_run16_eq (run_from_eq (encodedSigns sides) 8 15 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a153867287317631 box214_gram65_run24_eq (run_from_eq (encodedSigns sides) 8 7 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3 box214_gram65_run32_eq (box214_gram65_run40_eq)))))

def box214_gram65 : Tree 12 := .close 47 0x8653867287a1536163517631653165a8a18686a563a58195a574715491a3a893a7938793a953a1538672873176317531653175906310a18663a560a5819573a47394a5747154a8939083a9539853915380534351a731753165319170a950
private theorem box214_gram65_checked : box214_gram65.checkToFrom (encodedSigns sides) (finish box214Bounds) box214_gram61_right = true :=
  Tree.checkToFrom_close_eq box214_gram65_run (by decide +kernel)

def box214_gram61 : Tree 12 := .split 31 0xa153a05370828731a5747154a731753173a47154753143a673a4631071546081a7317531a1538053a14363815041403143a6a18681957394915343516310 3 5 (-81725932962445) box214_gram62 box214_gram65
private theorem box214_gram61_checked : box214_gram61.checkToFrom (encodedSigns sides) (finish box214Bounds) box214_gram59_right = true :=
  Tree.checkToFrom_split_eq box214_gram61_run box214_gram61_left_eq box214_gram61_right_eq box214_gram62_checked box214_gram65_checked

def box214_gram59 : Tree 12 := .split 15 0x608175909083805363818195809571549183504175314031739498534351 1 3 (49083066679189) box214_gram60 box214_gram61
theorem box214_gram59_checked : box214_gram59.checkToFrom (encodedSigns sides) (finish box214Bounds) box214_gram49_right = true :=
  Tree.checkToFrom_split_eq box214_gram59_run box214_gram59_left_eq box214_gram59_right_eq box214_gram60_checked box214_gram61_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
