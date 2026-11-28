module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box232.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box232.Bounds

/-! # Motion replay on coherence interval 232
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box232_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram59_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351))).map Grid.toRows)
private def box232_gram75_run0 : Option (Grid 12) := box232_gram75_run0Rows.map Grid.ofRows
private theorem box232_gram75_run0_eq : (box232_gram59_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351)) = box232_gram75_run0 := by decide +kernel

private theorem box232_gram75_run : box232_gram59_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351) = box232_gram75_run0 :=
  box232_gram75_run0_eq

private def box232_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram75_run0 0 0 1 3 (50008878691173) false).map Grid.toRows)
private def box232_gram75_left : Option (Grid 12) := box232_gram75_leftRows.map Grid.ofRows
private theorem box232_gram75_left_eq : splitChild? (encodedSigns sides) box232_gram75_run0 0 0 1 3 (50008878691173) false = box232_gram75_left := by decide +kernel

private def box232_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram75_run0 0 0 1 3 (50008878691173) true).map Grid.toRows)
private def box232_gram75_right : Option (Grid 12) := box232_gram75_rightRows.map Grid.ofRows
private theorem box232_gram75_right_eq : splitChild? (encodedSigns sides) box232_gram75_run0 0 0 1 3 (50008878691173) true = box232_gram75_right := by decide +kernel

private def box232_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box232_gram76_run0 : Option (Grid 12) := box232_gram76_run0Rows.map Grid.ofRows
private theorem box232_gram76_run0_eq : (box232_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310)) = box232_gram76_run0 := by decide +kernel

private theorem box232_gram76_run : box232_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310) = box232_gram76_run0 :=
  box232_gram76_run0_eq

def box232_gram76 : Tree 12 := .close 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310
private theorem box232_gram76_checked : box232_gram76.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram75_left = true :=
  Tree.checkToFrom_close_eq box232_gram76_run (by decide +kernel)

private def box232_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram75_right.bind (run (encodedSigns sides) 11 0xa95071549083a0538053638150417531403173944351))).map Grid.toRows)
private def box232_gram77_run0 : Option (Grid 12) := box232_gram77_run0Rows.map Grid.ofRows
private theorem box232_gram77_run0_eq : (box232_gram75_right.bind (run (encodedSigns sides) 11 0xa95071549083a0538053638150417531403173944351)) = box232_gram77_run0 := by decide +kernel

private theorem box232_gram77_run : box232_gram75_right.bind (run (encodedSigns sides) 11 0xa95071549083a0538053638150417531403173944351) = box232_gram77_run0 :=
  box232_gram77_run0_eq

private def box232_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram77_run0 0 0 3 5 (-81893116807146) false).map Grid.toRows)
private def box232_gram77_left : Option (Grid 12) := box232_gram77_leftRows.map Grid.ofRows
private theorem box232_gram77_left_eq : splitChild? (encodedSigns sides) box232_gram77_run0 0 0 3 5 (-81893116807146) false = box232_gram77_left := by decide +kernel

private def box232_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram77_run0 0 0 3 5 (-81893116807146) true).map Grid.toRows)
private def box232_gram77_right : Option (Grid 12) := box232_gram77_rightRows.map Grid.ofRows
private theorem box232_gram77_right_eq : splitChild? (encodedSigns sides) box232_gram77_run0 0 0 3 5 (-81893116807146) true = box232_gram77_right := by decide +kernel

private def box232_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram77_left.bind (run (encodedSigns sides) 22 0x7394a57471548793638160819451a73175317590a186819573a4a893a7939083a9539853a1539153a1434351))).map Grid.toRows)
private def box232_gram78_run0 : Option (Grid 12) := box232_gram78_run0Rows.map Grid.ofRows
private theorem box232_gram78_run0_eq : (box232_gram77_left.bind (run (encodedSigns sides) 22 0x7394a57471548793638160819451a73175317590a186819573a4a893a7939083a9539853a1539153a1434351)) = box232_gram78_run0 := by decide +kernel

private theorem box232_gram78_run : box232_gram77_left.bind (run (encodedSigns sides) 22 0x7394a57471548793638160819451a73175317590a186819573a4a893a7939083a9539853a1539153a1434351) = box232_gram78_run0 :=
  box232_gram78_run0_eq

private def box232_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram78_run0 0 0 1 3 (60531340778353) false).map Grid.toRows)
private def box232_gram78_left : Option (Grid 12) := box232_gram78_leftRows.map Grid.ofRows
private theorem box232_gram78_left_eq : splitChild? (encodedSigns sides) box232_gram78_run0 0 0 1 3 (60531340778353) false = box232_gram78_left := by decide +kernel

private def box232_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box232_gram78_run0 0 0 1 3 (60531340778353) true).map Grid.toRows)
private def box232_gram78_right : Option (Grid 12) := box232_gram78_rightRows.map Grid.ofRows
private theorem box232_gram78_right_eq : splitChild? (encodedSigns sides) box232_gram78_run0 0 0 1 3 (60531340778353) true = box232_gram78_right := by decide +kernel

private def box232_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram78_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a57486726451a831a7318731763175316531917065a8a186819573a463a47394a5747154a893a9539153a143708286724351a7318731763175316431803173106310))).map Grid.toRows)
private def box232_gram79_run0 : Option (Grid 12) := box232_gram79_run0Rows.map Grid.ofRows
private theorem box232_gram79_run0_eq : (box232_gram78_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a57486726451a831a7318731763175316531917065a8a186819573a463a47394a5747154a893a9539153a143708286724351a7318731763175316431803173106310)) = box232_gram79_run0 := by decide +kernel

private def box232_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram79_run0.bind (run (encodedSigns sides) 5 0x318686a5819563a4a574))).map Grid.toRows)
private def box232_gram79_run32 : Option (Grid 12) := box232_gram79_run32Rows.map Grid.ofRows
private theorem box232_gram79_run32_eq : (box232_gram79_run0.bind (run (encodedSigns sides) 5 0x318686a5819563a4a574)) = box232_gram79_run32 := by decide +kernel

private theorem box232_gram79_run : box232_gram78_left.bind (run (encodedSigns sides) 37 0x318686a5819563a4a57486726451a831a7318731763175316531917065a8a186819573a463a47394a5747154a893a9539153a143708286724351a7318731763175316431803173106310) = box232_gram79_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0x318686a5819563a4a57486726451a831a7318731763175316531917065a8a186819573a463a47394a5747154a893a9539153a143708286724351a7318731763175316431803173106310 box232_gram79_run0_eq (box232_gram79_run32_eq)

def box232_gram79 : Tree 12 := .close 37 0x318686a5819563a4a57486726451a831a7318731763175316531917065a8a186819573a463a47394a5747154a893a9539153a143708286724351a7318731763175316431803173106310
private theorem box232_gram79_checked : box232_gram79.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram78_left = true :=
  Tree.checkToFrom_close_eq box232_gram79_run (by decide +kernel)

private def box232_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram78_right.bind (run (encodedSigns sides) 32 0xa154a5636381a5416531a186819563a491a3a893a953a1438672873176316431731043a6a186819573a463a4a5747154917370828672a7318731763175316431759043a673a463a47394908391538053a1434351643150316310))).map Grid.toRows)
private def box232_gram80_run0 : Option (Grid 12) := box232_gram80_run0Rows.map Grid.ofRows
private theorem box232_gram80_run0_eq : (box232_gram78_right.bind (run (encodedSigns sides) 32 0xa154a5636381a5416531a186819563a491a3a893a953a1438672873176316431731043a6a186819573a463a4a5747154917370828672a7318731763175316431759043a673a463a47394908391538053a1434351643150316310)) = box232_gram80_run0 := by decide +kernel

private def box232_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram80_run0.bind (run (encodedSigns sides) 13 0xa154a5636381a5416531a186819563a491a3a893a953a1438672))).map Grid.toRows)
private def box232_gram80_run32 : Option (Grid 12) := box232_gram80_run32Rows.map Grid.ofRows
private theorem box232_gram80_run32_eq : (box232_gram80_run0.bind (run (encodedSigns sides) 13 0xa154a5636381a5416531a186819563a491a3a893a953a1438672)) = box232_gram80_run32 := by decide +kernel

private theorem box232_gram80_run : box232_gram78_right.bind (run (encodedSigns sides) 45 0xa154a5636381a5416531a186819563a491a3a893a953a1438672873176316431731043a6a186819573a463a4a5747154917370828672a7318731763175316431759043a673a463a47394908391538053a1434351643150316310) = box232_gram80_run32 :=
  run_from_eq (encodedSigns sides) 32 13 0xa154a5636381a5416531a186819563a491a3a893a953a1438672873176316431731043a6a186819573a463a4a5747154917370828672a7318731763175316431759043a673a463a47394908391538053a1434351643150316310 box232_gram80_run0_eq (box232_gram80_run32_eq)

def box232_gram80 : Tree 12 := .close 45 0xa154a5636381a5416531a186819563a491a3a893a953a1438672873176316431731043a6a186819573a463a4a5747154917370828672a7318731763175316431759043a673a463a47394908391538053a1434351643150316310
private theorem box232_gram80_checked : box232_gram80.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram78_right = true :=
  Tree.checkToFrom_close_eq box232_gram80_run (by decide +kernel)

def box232_gram78 : Tree 12 := .split 22 0x7394a57471548793638160819451a73175317590a186819573a4a893a7939083a9539853a1539153a1434351 1 3 (60531340778353) box232_gram79 box232_gram80
private theorem box232_gram78_checked : box232_gram78.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram77_left = true :=
  Tree.checkToFrom_split_eq box232_gram78_run box232_gram78_left_eq box232_gram78_right_eq box232_gram79_checked box232_gram80_checked

private def box232_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram77_right.bind (run (encodedSigns sides) 32 0xa851a541a53181a6a186318686a563a58195a685a57491a3a893a953a153867287a1763175316531a18663a5a5747154a893a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a893a7939083a953a15391538053a143435175316531))).map Grid.toRows)
private def box232_gram81_run0 : Option (Grid 12) := box232_gram81_run0Rows.map Grid.ofRows
private theorem box232_gram81_run0_eq : (box232_gram77_right.bind (run (encodedSigns sides) 32 0xa851a541a53181a6a186318686a563a58195a685a57491a3a893a953a153867287a1763175316531a18663a5a5747154a893a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a893a7939083a953a15391538053a143435175316531)) = box232_gram81_run0 := by decide +kernel

private def box232_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram81_run0.bind (run (encodedSigns sides) 22 0xa851a541a53181a6a186318686a563a58195a685a57491a3a893a953a153867287a1763175316531a18663a5))).map Grid.toRows)
private def box232_gram81_run32 : Option (Grid 12) := box232_gram81_run32Rows.map Grid.ofRows
private theorem box232_gram81_run32_eq : (box232_gram81_run0.bind (run (encodedSigns sides) 22 0xa851a541a53181a6a186318686a563a58195a685a57491a3a893a953a153867287a1763175316531a18663a5)) = box232_gram81_run32 := by decide +kernel

private theorem box232_gram81_run : box232_gram77_right.bind (run (encodedSigns sides) 54 0xa851a541a53181a6a186318686a563a58195a685a57491a3a893a953a153867287a1763175316531a18663a5a5747154a893a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a893a7939083a953a15391538053a143435175316531) = box232_gram81_run32 :=
  run_from_eq (encodedSigns sides) 32 22 0xa851a541a53181a6a186318686a563a58195a685a57491a3a893a953a153867287a1763175316531a18663a5a5747154a893a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a893a7939083a953a15391538053a143435175316531 box232_gram81_run0_eq (box232_gram81_run32_eq)

def box232_gram81 : Tree 12 := .close 54 0xa851a541a53181a6a186318686a563a58195a685a57491a3a893a953a153867287a1763175316531a18663a5a5747154a893a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a893a7939083a953a15391538053a143435175316531
private theorem box232_gram81_checked : box232_gram81.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram77_right = true :=
  Tree.checkToFrom_close_eq box232_gram81_run (by decide +kernel)

def box232_gram77 : Tree 12 := .split 11 0xa95071549083a0538053638150417531403173944351 3 5 (-81893116807146) box232_gram78 box232_gram81
private theorem box232_gram77_checked : box232_gram77.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram75_right = true :=
  Tree.checkToFrom_split_eq box232_gram77_run box232_gram77_left_eq box232_gram77_right_eq box232_gram78_checked box232_gram81_checked

def box232_gram75 : Tree 12 := .split 17 0x71546381753175908195918390838053819580959183a05350414031739498534351 1 3 (50008878691173) box232_gram76 box232_gram77
theorem box232_gram75_checked : box232_gram75.checkToFrom (encodedSigns sides) (finish box232Bounds) box232_gram59_right = true :=
  Tree.checkToFrom_split_eq box232_gram75_run box232_gram75_left_eq box232_gram75_right_eq box232_gram76_checked box232_gram77_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
