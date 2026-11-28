module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box240.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box240.Bounds

/-! # Motion replay on coherence interval 240
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box240_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351))).map Grid.toRows)
private def box240_gram87_run0 : Option (Grid 12) := box240_gram87_run0Rows.map Grid.ofRows
private theorem box240_gram87_run0_eq : (box240_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351)) = box240_gram87_run0 := by decide +kernel

private theorem box240_gram87_run : box240_gram67_right.bind (run (encodedSigns sides) 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351) = box240_gram87_run0 :=
  box240_gram87_run0_eq

private def box240_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram87_run0 0 0 1 3 (50420318211665) false).map Grid.toRows)
private def box240_gram87_left : Option (Grid 12) := box240_gram87_leftRows.map Grid.ofRows
private theorem box240_gram87_left_eq : splitChild? (encodedSigns sides) box240_gram87_run0 0 0 1 3 (50420318211665) false = box240_gram87_left := by decide +kernel

private def box240_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram87_run0 0 0 1 3 (50420318211665) true).map Grid.toRows)
private def box240_gram87_right : Option (Grid 12) := box240_gram87_rightRows.map Grid.ofRows
private theorem box240_gram87_right_eq : splitChild? (encodedSigns sides) box240_gram87_run0 0 0 1 3 (50420318211665) true = box240_gram87_right := by decide +kernel

private def box240_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram87_left.bind (run (encodedSigns sides) 29 0x87628731863176313170731063a581957394a574715487939473917397537153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box240_gram88_run0 : Option (Grid 12) := box240_gram88_run0Rows.map Grid.ofRows
private theorem box240_gram88_run0_eq : (box240_gram87_left.bind (run (encodedSigns sides) 29 0x87628731863176313170731063a581957394a574715487939473917397537153a7437082638173514351a7318731753165318031a13073104310)) = box240_gram88_run0 := by decide +kernel

private theorem box240_gram88_run : box240_gram87_left.bind (run (encodedSigns sides) 29 0x87628731863176313170731063a581957394a574715487939473917397537153a7437082638173514351a7318731753165318031a13073104310) = box240_gram88_run0 :=
  box240_gram88_run0_eq

def box240_gram88 : Tree 12 := .close 29 0x87628731863176313170731063a581957394a574715487939473917397537153a7437082638173514351a7318731753165318031a13073104310
private theorem box240_gram88_checked : box240_gram88.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram87_left = true :=
  Tree.checkToFrom_close_eq box240_gram88_run (by decide +kernel)

private def box240_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram87_right.bind (run (encodedSigns sides) 7 0xa731a9507394a053504140314351))).map Grid.toRows)
private def box240_gram89_run0 : Option (Grid 12) := box240_gram89_run0Rows.map Grid.ofRows
private theorem box240_gram89_run0_eq : (box240_gram87_right.bind (run (encodedSigns sides) 7 0xa731a9507394a053504140314351)) = box240_gram89_run0 := by decide +kernel

private theorem box240_gram89_run : box240_gram87_right.bind (run (encodedSigns sides) 7 0xa731a9507394a053504140314351) = box240_gram89_run0 :=
  box240_gram89_run0_eq

private def box240_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram89_run0 0 0 3 5 (-81966020358133) false).map Grid.toRows)
private def box240_gram89_left : Option (Grid 12) := box240_gram89_leftRows.map Grid.ofRows
private theorem box240_gram89_left_eq : splitChild? (encodedSigns sides) box240_gram89_run0 0 0 3 5 (-81966020358133) false = box240_gram89_left := by decide +kernel

private def box240_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram89_run0 0 0 3 5 (-81966020358133) true).map Grid.toRows)
private def box240_gram89_right : Option (Grid 12) := box240_gram89_rightRows.map Grid.ofRows
private theorem box240_gram89_right_eq : splitChild? (encodedSigns sides) box240_gram89_run0 0 0 3 5 (-81966020358133) true = box240_gram89_right := by decide +kernel

private def box240_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram89_left.bind (run (encodedSigns sides) 32 0xa1537082a1867394a5747154a8938793a95363819451a73187317531a18681957394a5747154917070829451a73187317531917073947154708260819451873175317590a186819573a4a8939083a9539853a15391538053a1434351))).map Grid.toRows)
private def box240_gram90_run0 : Option (Grid 12) := box240_gram90_run0Rows.map Grid.ofRows
private theorem box240_gram90_run0_eq : (box240_gram89_left.bind (run (encodedSigns sides) 32 0xa1537082a1867394a5747154a8938793a95363819451a73187317531a18681957394a5747154917070829451a73187317531917073947154708260819451873175317590a186819573a4a8939083a9539853a15391538053a1434351)) = box240_gram90_run0 := by decide +kernel

private def box240_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram90_run0.bind (run (encodedSigns sides) 14 0xa1537082a1867394a5747154a8938793a95363819451a73187317531))).map Grid.toRows)
private def box240_gram90_run32 : Option (Grid 12) := box240_gram90_run32Rows.map Grid.ofRows
private theorem box240_gram90_run32_eq : (box240_gram90_run0.bind (run (encodedSigns sides) 14 0xa1537082a1867394a5747154a8938793a95363819451a73187317531)) = box240_gram90_run32 := by decide +kernel

private theorem box240_gram90_run : box240_gram89_left.bind (run (encodedSigns sides) 46 0xa1537082a1867394a5747154a8938793a95363819451a73187317531a18681957394a5747154917070829451a73187317531917073947154708260819451873175317590a186819573a4a8939083a9539853a15391538053a1434351) = box240_gram90_run32 :=
  run_from_eq (encodedSigns sides) 32 14 0xa1537082a1867394a5747154a8938793a95363819451a73187317531a18681957394a5747154917070829451a73187317531917073947154708260819451873175317590a186819573a4a8939083a9539853a15391538053a1434351 box240_gram90_run0_eq (box240_gram90_run32_eq)

private def box240_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram90_run32 0 0 1 3 (60880302030993) false).map Grid.toRows)
private def box240_gram90_left : Option (Grid 12) := box240_gram90_leftRows.map Grid.ofRows
private theorem box240_gram90_left_eq : splitChild? (encodedSigns sides) box240_gram90_run32 0 0 1 3 (60880302030993) false = box240_gram90_left := by decide +kernel

private def box240_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box240_gram90_run32 0 0 1 3 (60880302030993) true).map Grid.toRows)
private def box240_gram90_right : Option (Grid 12) := box240_gram90_rightRows.map Grid.ofRows
private theorem box240_gram90_right_eq : splitChild? (encodedSigns sides) box240_gram90_run32 0 0 1 3 (60880302030993) true = box240_gram90_right := by decide +kernel

private def box240_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram90_left.bind (run (encodedSigns sides) 32 0xa9b8a9b6b8a6b8a586a5a685a574b893a8939683a95386726381a73187317631753165317590b570b3a9a1868195a98573a463a4b3947394b094a5747154a8939083a95391538053a143708286726381945143515041a731873176317531643180314031917073106310))).map Grid.toRows)
private def box240_gram91_run0 : Option (Grid 12) := box240_gram91_run0Rows.map Grid.ofRows
private theorem box240_gram91_run0_eq : (box240_gram90_left.bind (run (encodedSigns sides) 32 0xa9b8a9b6b8a6b8a586a5a685a574b893a8939683a95386726381a73187317631753165317590b570b3a9a1868195a98573a463a4b3947394b094a5747154a8939083a95391538053a143708286726381945143515041a731873176317531643180314031917073106310)) = box240_gram91_run0 := by decide +kernel

private def box240_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram91_run0.bind (run (encodedSigns sides) 21 0xa9b8a9b6b8a6b8a586a5a685a574b893a8939683a95386726381a73187317631753165317590b570b3a9))).map Grid.toRows)
private def box240_gram91_run32 : Option (Grid 12) := box240_gram91_run32Rows.map Grid.ofRows
private theorem box240_gram91_run32_eq : (box240_gram91_run0.bind (run (encodedSigns sides) 21 0xa9b8a9b6b8a6b8a586a5a685a574b893a8939683a95386726381a73187317631753165317590b570b3a9)) = box240_gram91_run32 := by decide +kernel

private theorem box240_gram91_run : box240_gram90_left.bind (run (encodedSigns sides) 53 0xa9b8a9b6b8a6b8a586a5a685a574b893a8939683a95386726381a73187317631753165317590b570b3a9a1868195a98573a463a4b3947394b094a5747154a8939083a95391538053a143708286726381945143515041a731873176317531643180314031917073106310) = box240_gram91_run32 :=
  run_from_eq (encodedSigns sides) 32 21 0xa9b8a9b6b8a6b8a586a5a685a574b893a8939683a95386726381a73187317631753165317590b570b3a9a1868195a98573a463a4b3947394b094a5747154a8939083a95391538053a143708286726381945143515041a731873176317531643180314031917073106310 box240_gram91_run0_eq (box240_gram91_run32_eq)

def box240_gram91 : Tree 12 := .close 53 0xa9b8a9b6b8a6b8a586a5a685a574b893a8939683a95386726381a73187317631753165317590b570b3a9a1868195a98573a463a4b3947394b094a5747154a8939083a95391538053a143708286726381945143515041a731873176317531643180314031917073106310
private theorem box240_gram91_checked : box240_gram91.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram90_left = true :=
  Tree.checkToFrom_close_eq box240_gram91_run (by decide +kernel)

private def box240_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram90_right.bind (run (encodedSigns sides) 32 0x50a9a097a9b6a5749683a053a6438672638164515041a7318731763175316531403165a843a6a186819573a463a4a57491a3a893a953a14386726381a731873176316431731043a6a186819563a4a5747154917370828672a7318731763175316431819573a463a47394715491538053a14343517531643150316310))).map Grid.toRows)
private def box240_gram92_run0 : Option (Grid 12) := box240_gram92_run0Rows.map Grid.ofRows
private theorem box240_gram92_run0_eq : (box240_gram90_right.bind (run (encodedSigns sides) 32 0x50a9a097a9b6a5749683a053a6438672638164515041a7318731763175316531403165a843a6a186819573a463a4a57491a3a893a953a14386726381a731873176316431731043a6a186819563a4a5747154917370828672a7318731763175316431819573a463a47394715491538053a14343517531643150316310)) = box240_gram92_run0 := by decide +kernel

private def box240_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram92_run0.bind (run (encodedSigns sides) 30 0x50a9a097a9b6a5749683a053a6438672638164515041a7318731763175316531403165a843a6a186819573a463a4a57491a3a893a953a14386726381))).map Grid.toRows)
private def box240_gram92_run32 : Option (Grid 12) := box240_gram92_run32Rows.map Grid.ofRows
private theorem box240_gram92_run32_eq : (box240_gram92_run0.bind (run (encodedSigns sides) 30 0x50a9a097a9b6a5749683a053a6438672638164515041a7318731763175316531403165a843a6a186819573a463a4a57491a3a893a953a14386726381)) = box240_gram92_run32 := by decide +kernel

private theorem box240_gram92_run : box240_gram90_right.bind (run (encodedSigns sides) 62 0x50a9a097a9b6a5749683a053a6438672638164515041a7318731763175316531403165a843a6a186819573a463a4a57491a3a893a953a14386726381a731873176316431731043a6a186819563a4a5747154917370828672a7318731763175316431819573a463a47394715491538053a14343517531643150316310) = box240_gram92_run32 :=
  run_from_eq (encodedSigns sides) 32 30 0x50a9a097a9b6a5749683a053a6438672638164515041a7318731763175316531403165a843a6a186819573a463a4a57491a3a893a953a14386726381a731873176316431731043a6a186819563a4a5747154917370828672a7318731763175316431819573a463a47394715491538053a14343517531643150316310 box240_gram92_run0_eq (box240_gram92_run32_eq)

def box240_gram92 : Tree 12 := .close 62 0x50a9a097a9b6a5749683a053a6438672638164515041a7318731763175316531403165a843a6a186819573a463a4a57491a3a893a953a14386726381a731873176316431731043a6a186819563a4a5747154917370828672a7318731763175316431819573a463a47394715491538053a14343517531643150316310
private theorem box240_gram92_checked : box240_gram92.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram90_right = true :=
  Tree.checkToFrom_close_eq box240_gram92_run (by decide +kernel)

def box240_gram90 : Tree 12 := .split 46 0xa1537082a1867394a5747154a8938793a95363819451a73187317531a18681957394a5747154917070829451a73187317531917073947154708260819451873175317590a186819573a4a8939083a9539853a15391538053a1434351 1 3 (60880302030993) box240_gram91 box240_gram92
private theorem box240_gram90_checked : box240_gram90.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram89_left = true :=
  Tree.checkToFrom_split_eq box240_gram90_run box240_gram90_left_eq box240_gram90_right_eq box240_gram91_checked box240_gram92_checked

private def box240_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram89_right.bind (run (encodedSigns sides) 32 0xa865a5646583867287a186a1a681645163517631653165a8a18686a563a58195715491a3a8938793a953a153867276316531759063a5a574a7318731753165316310a18660a5819573a463a47394a574715490839853a1539153a0538053a143435175316531))).map Grid.toRows)
private def box240_gram93_run0 : Option (Grid 12) := box240_gram93_run0Rows.map Grid.ofRows
private theorem box240_gram93_run0_eq : (box240_gram89_right.bind (run (encodedSigns sides) 32 0xa865a5646583867287a186a1a681645163517631653165a8a18686a563a58195715491a3a8938793a953a153867276316531759063a5a574a7318731753165316310a18660a5819573a463a47394a574715490839853a1539153a0538053a143435175316531)) = box240_gram93_run0 := by decide +kernel

private def box240_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram93_run0.bind (run (encodedSigns sides) 19 0xa865a5646583867287a186a1a681645163517631653165a8a18686a563a58195715491a3a893))).map Grid.toRows)
private def box240_gram93_run32 : Option (Grid 12) := box240_gram93_run32Rows.map Grid.ofRows
private theorem box240_gram93_run32_eq : (box240_gram93_run0.bind (run (encodedSigns sides) 19 0xa865a5646583867287a186a1a681645163517631653165a8a18686a563a58195715491a3a893)) = box240_gram93_run32 := by decide +kernel

private theorem box240_gram93_run : box240_gram89_right.bind (run (encodedSigns sides) 51 0xa865a5646583867287a186a1a681645163517631653165a8a18686a563a58195715491a3a8938793a953a153867276316531759063a5a574a7318731753165316310a18660a5819573a463a47394a574715490839853a1539153a0538053a143435175316531) = box240_gram93_run32 :=
  run_from_eq (encodedSigns sides) 32 19 0xa865a5646583867287a186a1a681645163517631653165a8a18686a563a58195715491a3a8938793a953a153867276316531759063a5a574a7318731753165316310a18660a5819573a463a47394a574715490839853a1539153a0538053a143435175316531 box240_gram93_run0_eq (box240_gram93_run32_eq)

def box240_gram93 : Tree 12 := .close 51 0xa865a5646583867287a186a1a681645163517631653165a8a18686a563a58195715491a3a8938793a953a153867276316531759063a5a574a7318731753165316310a18660a5819573a463a47394a574715490839853a1539153a0538053a143435175316531
private theorem box240_gram93_checked : box240_gram93.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram89_right = true :=
  Tree.checkToFrom_close_eq box240_gram93_run (by decide +kernel)

def box240_gram89 : Tree 12 := .split 7 0xa731a9507394a053504140314351 3 5 (-81966020358133) box240_gram90 box240_gram93
private theorem box240_gram89_checked : box240_gram89.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram87_right = true :=
  Tree.checkToFrom_split_eq box240_gram89_run box240_gram89_left_eq box240_gram89_right_eq box240_gram90_checked box240_gram93_checked

def box240_gram87 : Tree 12 := .split 18 0x75908195715491839083805363817590819580959183a053504175314031739498534351 1 3 (50420318211665) box240_gram88 box240_gram89
theorem box240_gram87_checked : box240_gram87.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram67_right = true :=
  Tree.checkToFrom_split_eq box240_gram87_run box240_gram87_left_eq box240_gram87_right_eq box240_gram88_checked box240_gram89_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
