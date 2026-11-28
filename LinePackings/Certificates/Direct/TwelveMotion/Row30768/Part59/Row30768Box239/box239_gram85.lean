module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box239.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box239.Bounds

/-! # Motion replay on coherence interval 239
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box239_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram67_right.bind (run (encodedSigns sides) 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351))).map Grid.toRows)
private def box239_gram85_run0 : Option (Grid 12) := box239_gram85_run0Rows.map Grid.ofRows
private theorem box239_gram85_run0_eq : (box239_gram67_right.bind (run (encodedSigns sides) 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351)) = box239_gram85_run0 := by decide +kernel

private theorem box239_gram85_run : box239_gram67_right.bind (run (encodedSigns sides) 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351) = box239_gram85_run0 :=
  box239_gram85_run0_eq

private def box239_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram85_run0 0 0 1 3 (50368889638189) false).map Grid.toRows)
private def box239_gram85_left : Option (Grid 12) := box239_gram85_leftRows.map Grid.ofRows
private theorem box239_gram85_left_eq : splitChild? (encodedSigns sides) box239_gram85_run0 0 0 1 3 (50368889638189) false = box239_gram85_left := by decide +kernel

private def box239_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram85_run0 0 0 1 3 (50368889638189) true).map Grid.toRows)
private def box239_gram85_right : Option (Grid 12) := box239_gram85_rightRows.map Grid.ofRows
private theorem box239_gram85_right_eq : splitChild? (encodedSigns sides) box239_gram85_run0 0 0 1 3 (50368889638189) true = box239_gram85_right := by decide +kernel

private def box239_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram85_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box239_gram86_run0 : Option (Grid 12) := box239_gram86_run0Rows.map Grid.ofRows
private theorem box239_gram86_run0_eq : (box239_gram85_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a7318731753165318031a13073104310)) = box239_gram86_run0 := by decide +kernel

private theorem box239_gram86_run : box239_gram85_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a7318731753165318031a13073104310) = box239_gram86_run0 :=
  box239_gram86_run0_eq

def box239_gram86 : Tree 12 := .close 27 0x87628731863176313170731063a58195a57471548793917397537153a7437082638173514351a7318731753165318031a13073104310
private theorem box239_gram86_checked : box239_gram86.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram85_left = true :=
  Tree.checkToFrom_close_eq box239_gram86_run (by decide +kernel)

private def box239_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram85_right.bind (run (encodedSigns sides) 7 0xa731a950a0535041403173944351))).map Grid.toRows)
private def box239_gram87_run0 : Option (Grid 12) := box239_gram87_run0Rows.map Grid.ofRows
private theorem box239_gram87_run0_eq : (box239_gram85_right.bind (run (encodedSigns sides) 7 0xa731a950a0535041403173944351)) = box239_gram87_run0 := by decide +kernel

private theorem box239_gram87_run : box239_gram85_right.bind (run (encodedSigns sides) 7 0xa731a950a0535041403173944351) = box239_gram87_run0 :=
  box239_gram87_run0_eq

private def box239_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram87_run0 0 0 3 5 (-81956954867581) false).map Grid.toRows)
private def box239_gram87_left : Option (Grid 12) := box239_gram87_leftRows.map Grid.ofRows
private theorem box239_gram87_left_eq : splitChild? (encodedSigns sides) box239_gram87_run0 0 0 3 5 (-81956954867581) false = box239_gram87_left := by decide +kernel

private def box239_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram87_run0 0 0 3 5 (-81956954867581) true).map Grid.toRows)
private def box239_gram87_right : Option (Grid 12) := box239_gram87_rightRows.map Grid.ofRows
private theorem box239_gram87_right_eq : splitChild? (encodedSigns sides) box239_gram87_run0 0 0 3 5 (-81956954867581) true = box239_gram87_right := by decide +kernel

private def box239_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram87_left.bind (run (encodedSigns sides) 32 0x71548793a153638181957394a57460819451a73175319170a15370828731a18681957394a57471549451a731753191707394715470829451873175317590a186819573a4a8939083a9539853a15391538053a1434351))).map Grid.toRows)
private def box239_gram88_run0 : Option (Grid 12) := box239_gram88_run0Rows.map Grid.ofRows
private theorem box239_gram88_run0_eq : (box239_gram87_left.bind (run (encodedSigns sides) 32 0x71548793a153638181957394a57460819451a73175319170a15370828731a18681957394a57471549451a731753191707394715470829451873175317590a186819573a4a8939083a9539853a15391538053a1434351)) = box239_gram88_run0 := by decide +kernel

private def box239_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram88_run0.bind (run (encodedSigns sides) 11 0x71548793a153638181957394a57460819451a7317531))).map Grid.toRows)
private def box239_gram88_run32 : Option (Grid 12) := box239_gram88_run32Rows.map Grid.ofRows
private theorem box239_gram88_run32_eq : (box239_gram88_run0.bind (run (encodedSigns sides) 11 0x71548793a153638181957394a57460819451a7317531)) = box239_gram88_run32 := by decide +kernel

private theorem box239_gram88_run : box239_gram87_left.bind (run (encodedSigns sides) 43 0x71548793a153638181957394a57460819451a73175319170a15370828731a18681957394a57471549451a731753191707394715470829451873175317590a186819573a4a8939083a9539853a15391538053a1434351) = box239_gram88_run32 :=
  run_from_eq (encodedSigns sides) 32 11 0x71548793a153638181957394a57460819451a73175319170a15370828731a18681957394a57471549451a731753191707394715470829451873175317590a186819573a4a8939083a9539853a15391538053a1434351 box239_gram88_run0_eq (box239_gram88_run32_eq)

private def box239_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram88_run32 0 0 1 3 (60836696584710) false).map Grid.toRows)
private def box239_gram88_left : Option (Grid 12) := box239_gram88_leftRows.map Grid.ofRows
private theorem box239_gram88_left_eq : splitChild? (encodedSigns sides) box239_gram88_run32 0 0 1 3 (60836696584710) false = box239_gram88_left := by decide +kernel

private def box239_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram88_run32 0 0 1 3 (60836696584710) true).map Grid.toRows)
private def box239_gram88_right : Option (Grid 12) := box239_gram88_rightRows.map Grid.ofRows
private theorem box239_gram88_right_eq : splitChild? (encodedSigns sides) box239_gram88_run32 0 0 1 3 (60836696584710) true = box239_gram88_right := by decide +kernel

private def box239_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram88_left.bind (run (encodedSigns sides) 32 0xa9b6a685a574a8939683a95386726381a73187317631753165317590a186819573a463a47394a5747154908391538053a1438672638143515041a73187317631753164318031403173106310))).map Grid.toRows)
private def box239_gram89_run0 : Option (Grid 12) := box239_gram89_run0Rows.map Grid.ofRows
private theorem box239_gram89_run0_eq : (box239_gram88_left.bind (run (encodedSigns sides) 32 0xa9b6a685a574a8939683a95386726381a73187317631753165317590a186819573a463a47394a5747154908391538053a1438672638143515041a73187317631753164318031403173106310)) = box239_gram89_run0 := by decide +kernel

private def box239_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram89_run0.bind (run (encodedSigns sides) 6 0xa9b6a685a574a8939683a953))).map Grid.toRows)
private def box239_gram89_run32 : Option (Grid 12) := box239_gram89_run32Rows.map Grid.ofRows
private theorem box239_gram89_run32_eq : (box239_gram89_run0.bind (run (encodedSigns sides) 6 0xa9b6a685a574a8939683a953)) = box239_gram89_run32 := by decide +kernel

private theorem box239_gram89_run : box239_gram88_left.bind (run (encodedSigns sides) 38 0xa9b6a685a574a8939683a95386726381a73187317631753165317590a186819573a463a47394a5747154908391538053a1438672638143515041a73187317631753164318031403173106310) = box239_gram89_run32 :=
  run_from_eq (encodedSigns sides) 32 6 0xa9b6a685a574a8939683a95386726381a73187317631753165317590a186819573a463a47394a5747154908391538053a1438672638143515041a73187317631753164318031403173106310 box239_gram89_run0_eq (box239_gram89_run32_eq)

def box239_gram89 : Tree 12 := .close 38 0xa9b6a685a574a8939683a95386726381a73187317631753165317590a186819573a463a47394a5747154908391538053a1438672638143515041a73187317631753164318031403173106310
private theorem box239_gram89_checked : box239_gram89.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram88_left = true :=
  Tree.checkToFrom_close_eq box239_gram89_run (by decide +kernel)

private def box239_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram88_right.bind (run (encodedSigns sides) 32 0x40a9a097a9b6a7b69485846596838463a953a053a643708286726381645150418731763165314031731065a843a6819573a463a4a57491a3a893a953a143708286726381a731873176316431731043a6a186819563a4a5747154917370828672a7318731763175316431819573a463a47394715491538053a14343517531643150316310))).map Grid.toRows)
private def box239_gram90_run0 : Option (Grid 12) := box239_gram90_run0Rows.map Grid.ofRows
private theorem box239_gram90_run0_eq : (box239_gram88_right.bind (run (encodedSigns sides) 32 0x40a9a097a9b6a7b69485846596838463a953a053a643708286726381645150418731763165314031731065a843a6819573a463a4a57491a3a893a953a143708286726381a731873176316431731043a6a186819563a4a5747154917370828672a7318731763175316431819573a463a47394715491538053a14343517531643150316310)) = box239_gram90_run0 := by decide +kernel

private def box239_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram90_run0.bind (run (encodedSigns sides) 32 0x40a9a097a9b6a7b69485846596838463a953a053a643708286726381645150418731763165314031731065a843a6819573a463a4a57491a3a893a953a143708286726381))).map Grid.toRows)
private def box239_gram90_run32 : Option (Grid 12) := box239_gram90_run32Rows.map Grid.ofRows
private theorem box239_gram90_run32_eq : (box239_gram90_run0.bind (run (encodedSigns sides) 32 0x40a9a097a9b6a7b69485846596838463a953a053a643708286726381645150418731763165314031731065a843a6819573a463a4a57491a3a893a953a143708286726381)) = box239_gram90_run32 := by decide +kernel

private def box239_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram90_run32.bind (run (encodedSigns sides) 2 0x40a9a097))).map Grid.toRows)
private def box239_gram90_run64 : Option (Grid 12) := box239_gram90_run64Rows.map Grid.ofRows
private theorem box239_gram90_run64_eq : (box239_gram90_run32.bind (run (encodedSigns sides) 2 0x40a9a097)) = box239_gram90_run64 := by decide +kernel

private theorem box239_gram90_run : box239_gram88_right.bind (run (encodedSigns sides) 66 0x40a9a097a9b6a7b69485846596838463a953a053a643708286726381645150418731763165314031731065a843a6819573a463a4a57491a3a893a953a143708286726381a731873176316431731043a6a186819563a4a5747154917370828672a7318731763175316431819573a463a47394715491538053a14343517531643150316310) = box239_gram90_run64 :=
  run_from_eq (encodedSigns sides) 32 34 0x40a9a097a9b6a7b69485846596838463a953a053a643708286726381645150418731763165314031731065a843a6819573a463a4a57491a3a893a953a143708286726381a731873176316431731043a6a186819563a4a5747154917370828672a7318731763175316431819573a463a47394715491538053a14343517531643150316310 box239_gram90_run0_eq (run_from_eq (encodedSigns sides) 32 2 0x40a9a097a9b6a7b69485846596838463a953a053a643708286726381645150418731763165314031731065a843a6819573a463a4a57491a3a893a953a143708286726381 box239_gram90_run32_eq (box239_gram90_run64_eq))

def box239_gram90 : Tree 12 := .close 66 0x40a9a097a9b6a7b69485846596838463a953a053a643708286726381645150418731763165314031731065a843a6819573a463a4a57491a3a893a953a143708286726381a731873176316431731043a6a186819563a4a5747154917370828672a7318731763175316431819573a463a47394715491538053a14343517531643150316310
private theorem box239_gram90_checked : box239_gram90.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram88_right = true :=
  Tree.checkToFrom_close_eq box239_gram90_run (by decide +kernel)

def box239_gram88 : Tree 12 := .split 43 0x71548793a153638181957394a57460819451a73175319170a15370828731a18681957394a57471549451a731753191707394715470829451873175317590a186819573a4a8939083a9539853a15391538053a1434351 1 3 (60836696584710) box239_gram89 box239_gram90
private theorem box239_gram88_checked : box239_gram88.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram87_left = true :=
  Tree.checkToFrom_split_eq box239_gram88_run box239_gram88_left_eq box239_gram88_right_eq box239_gram89_checked box239_gram90_checked

private def box239_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram87_right.bind (run (encodedSigns sides) 32 0x807370828762806287a186a173a160a17631a18686a563a5819591a3a8938793a953a153867287317631653163a57394a57471549451a7317531653175906310a18660a5819573a463a4739471549083a8539853a1539153a0538053a143435175316531))).map Grid.toRows)
private def box239_gram91_run0 : Option (Grid 12) := box239_gram91_run0Rows.map Grid.ofRows
private theorem box239_gram91_run0_eq : (box239_gram87_right.bind (run (encodedSigns sides) 32 0x807370828762806287a186a173a160a17631a18686a563a5819591a3a8938793a953a153867287317631653163a57394a57471549451a7317531653175906310a18660a5819573a463a4739471549083a8539853a1539153a0538053a143435175316531)) = box239_gram91_run0 := by decide +kernel

private def box239_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram91_run0.bind (run (encodedSigns sides) 18 0x807370828762806287a186a173a160a17631a18686a563a5819591a3a8938793a953a153))).map Grid.toRows)
private def box239_gram91_run32 : Option (Grid 12) := box239_gram91_run32Rows.map Grid.ofRows
private theorem box239_gram91_run32_eq : (box239_gram91_run0.bind (run (encodedSigns sides) 18 0x807370828762806287a186a173a160a17631a18686a563a5819591a3a8938793a953a153)) = box239_gram91_run32 := by decide +kernel

private theorem box239_gram91_run : box239_gram87_right.bind (run (encodedSigns sides) 50 0x807370828762806287a186a173a160a17631a18686a563a5819591a3a8938793a953a153867287317631653163a57394a57471549451a7317531653175906310a18660a5819573a463a4739471549083a8539853a1539153a0538053a143435175316531) = box239_gram91_run32 :=
  run_from_eq (encodedSigns sides) 32 18 0x807370828762806287a186a173a160a17631a18686a563a5819591a3a8938793a953a153867287317631653163a57394a57471549451a7317531653175906310a18660a5819573a463a4739471549083a8539853a1539153a0538053a143435175316531 box239_gram91_run0_eq (box239_gram91_run32_eq)

def box239_gram91 : Tree 12 := .close 50 0x807370828762806287a186a173a160a17631a18686a563a5819591a3a8938793a953a153867287317631653163a57394a57471549451a7317531653175906310a18660a5819573a463a4739471549083a8539853a1539153a0538053a143435175316531
private theorem box239_gram91_checked : box239_gram91.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram87_right = true :=
  Tree.checkToFrom_close_eq box239_gram91_run (by decide +kernel)

def box239_gram87 : Tree 12 := .split 7 0xa731a950a0535041403173944351 3 5 (-81956954867581) box239_gram88 box239_gram91
private theorem box239_gram87_checked : box239_gram87.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram85_right = true :=
  Tree.checkToFrom_split_eq box239_gram87_run box239_gram87_left_eq box239_gram87_right_eq box239_gram88_checked box239_gram91_checked

def box239_gram85 : Tree 12 := .split 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351 1 3 (50368889638189) box239_gram86 box239_gram87
theorem box239_gram85_checked : box239_gram85.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram67_right = true :=
  Tree.checkToFrom_split_eq box239_gram85_run box239_gram85_left_eq box239_gram85_right_eq box239_gram86_checked box239_gram87_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
