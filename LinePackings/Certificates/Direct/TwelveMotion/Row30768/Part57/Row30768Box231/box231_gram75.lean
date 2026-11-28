module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box231.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box231.Bounds

/-! # Motion replay on coherence interval 231
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box231_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram59_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351))).map Grid.toRows)
private def box231_gram75_run0 : Option (Grid 12) := box231_gram75_run0Rows.map Grid.ofRows
private theorem box231_gram75_run0_eq : (box231_gram59_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351)) = box231_gram75_run0 := by decide +kernel

private theorem box231_gram75_run : box231_gram59_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351) = box231_gram75_run0 :=
  box231_gram75_run0_eq

private def box231_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram75_run0 0 0 1 3 (49957447107875) false).map Grid.toRows)
private def box231_gram75_left : Option (Grid 12) := box231_gram75_leftRows.map Grid.ofRows
private theorem box231_gram75_left_eq : splitChild? (encodedSigns sides) box231_gram75_run0 0 0 1 3 (49957447107875) false = box231_gram75_left := by decide +kernel

private def box231_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram75_run0 0 0 1 3 (49957447107875) true).map Grid.toRows)
private def box231_gram75_right : Option (Grid 12) := box231_gram75_rightRows.map Grid.ofRows
private theorem box231_gram75_right_eq : splitChild? (encodedSigns sides) box231_gram75_run0 0 0 1 3 (49957447107875) true = box231_gram75_right := by decide +kernel

private def box231_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box231_gram76_run0 : Option (Grid 12) := box231_gram76_run0Rows.map Grid.ofRows
private theorem box231_gram76_run0_eq : (box231_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310)) = box231_gram76_run0 := by decide +kernel

private theorem box231_gram76_run : box231_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310) = box231_gram76_run0 :=
  box231_gram76_run0_eq

def box231_gram76 : Tree 12 := .close 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310
private theorem box231_gram76_checked : box231_gram76.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram75_left = true :=
  Tree.checkToFrom_close_eq box231_gram76_run (by decide +kernel)

private def box231_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram75_right.bind (run (encodedSigns sides) 17 0x43a671547531631060817590a9509083a05380536381504140318195739491534351))).map Grid.toRows)
private def box231_gram77_run0 : Option (Grid 12) := box231_gram77_run0Rows.map Grid.ofRows
private theorem box231_gram77_run0_eq : (box231_gram75_right.bind (run (encodedSigns sides) 17 0x43a671547531631060817590a9509083a05380536381504140318195739491534351)) = box231_gram77_run0 := by decide +kernel

private theorem box231_gram77_run : box231_gram75_right.bind (run (encodedSigns sides) 17 0x43a671547531631060817590a9509083a05380536381504140318195739491534351) = box231_gram77_run0 :=
  box231_gram77_run0_eq

private def box231_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram77_run0 0 0 3 5 (-81883942986965) false).map Grid.toRows)
private def box231_gram77_left : Option (Grid 12) := box231_gram77_leftRows.map Grid.ofRows
private theorem box231_gram77_left_eq : splitChild? (encodedSigns sides) box231_gram77_run0 0 0 3 5 (-81883942986965) false = box231_gram77_left := by decide +kernel

private def box231_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram77_run0 0 0 3 5 (-81883942986965) true).map Grid.toRows)
private def box231_gram77_right : Option (Grid 12) := box231_gram77_rightRows.map Grid.ofRows
private theorem box231_gram77_right_eq : splitChild? (encodedSigns sides) box231_gram77_run0 0 0 3 5 (-81883942986965) true = box231_gram77_right := by decide +kernel

private def box231_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram77_left.bind (run (encodedSigns sides) 16 0x7154879375317590a186819573a4a893a7939083a953985391538053a1434351))).map Grid.toRows)
private def box231_gram78_run0 : Option (Grid 12) := box231_gram78_run0Rows.map Grid.ofRows
private theorem box231_gram78_run0_eq : (box231_gram77_left.bind (run (encodedSigns sides) 16 0x7154879375317590a186819573a4a893a7939083a953985391538053a1434351)) = box231_gram78_run0 := by decide +kernel

private theorem box231_gram78_run : box231_gram77_left.bind (run (encodedSigns sides) 16 0x7154879375317590a186819573a4a893a7939083a953985391538053a1434351) = box231_gram78_run0 :=
  box231_gram78_run0_eq

private def box231_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram78_run0 0 0 1 3 (60487701879237) false).map Grid.toRows)
private def box231_gram78_left : Option (Grid 12) := box231_gram78_leftRows.map Grid.ofRows
private theorem box231_gram78_left_eq : splitChild? (encodedSigns sides) box231_gram78_run0 0 0 1 3 (60487701879237) false = box231_gram78_left := by decide +kernel

private def box231_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box231_gram78_run0 0 0 1 3 (60487701879237) true).map Grid.toRows)
private def box231_gram78_right : Option (Grid 12) := box231_gram78_rightRows.map Grid.ofRows
private theorem box231_gram78_right_eq : splitChild? (encodedSigns sides) box231_gram78_run0 0 0 1 3 (60487701879237) true = box231_gram78_right := by decide +kernel

private def box231_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram78_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a57471549153a1437082867294514351a731873176317531643173106310))).map Grid.toRows)
private def box231_gram79_run0 : Option (Grid 12) := box231_gram79_run0Rows.map Grid.ofRows
private theorem box231_gram79_run0_eq : (box231_gram78_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a57471549153a1437082867294514351a731873176317531643173106310)) = box231_gram79_run0 := by decide +kernel

private def box231_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram79_run0.bind (run (encodedSigns sides) 3 0x318686a58195))).map Grid.toRows)
private def box231_gram79_run32 : Option (Grid 12) := box231_gram79_run32Rows.map Grid.ofRows
private theorem box231_gram79_run32_eq : (box231_gram79_run0.bind (run (encodedSigns sides) 3 0x318686a58195)) = box231_gram79_run32 := by decide +kernel

private theorem box231_gram79_run : box231_gram78_left.bind (run (encodedSigns sides) 35 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a57471549153a1437082867294514351a731873176317531643173106310) = box231_gram79_run32 :=
  run_from_eq (encodedSigns sides) 32 3 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a57471549153a1437082867294514351a731873176317531643173106310 box231_gram79_run0_eq (box231_gram79_run32_eq)

def box231_gram79 : Tree 12 := .close 35 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a57471549153a1437082867294514351a731873176317531643173106310
private theorem box231_gram79_checked : box231_gram79.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram78_left = true :=
  Tree.checkToFrom_close_eq box231_gram79_run (by decide +kernel)

private def box231_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram78_right.bind (run (encodedSigns sides) 32 0xa154a56363816531a186819563a4a57491a3a893a953a14386728731763175316431731043a6a186819573a463a4a5747154917370828672a731873176317531643143a673a463a473949153a143435164316310))).map Grid.toRows)
private def box231_gram80_run0 : Option (Grid 12) := box231_gram80_run0Rows.map Grid.ofRows
private theorem box231_gram80_run0_eq : (box231_gram78_right.bind (run (encodedSigns sides) 32 0xa154a56363816531a186819563a4a57491a3a893a953a14386728731763175316431731043a6a186819573a463a4a5747154917370828672a731873176317531643143a673a463a473949153a143435164316310)) = box231_gram80_run0 := by decide +kernel

private def box231_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram80_run0.bind (run (encodedSigns sides) 10 0xa154a56363816531a186819563a4a57491a3a893))).map Grid.toRows)
private def box231_gram80_run32 : Option (Grid 12) := box231_gram80_run32Rows.map Grid.ofRows
private theorem box231_gram80_run32_eq : (box231_gram80_run0.bind (run (encodedSigns sides) 10 0xa154a56363816531a186819563a4a57491a3a893)) = box231_gram80_run32 := by decide +kernel

private theorem box231_gram80_run : box231_gram78_right.bind (run (encodedSigns sides) 42 0xa154a56363816531a186819563a4a57491a3a893a953a14386728731763175316431731043a6a186819573a463a4a5747154917370828672a731873176317531643143a673a463a473949153a143435164316310) = box231_gram80_run32 :=
  run_from_eq (encodedSigns sides) 32 10 0xa154a56363816531a186819563a4a57491a3a893a953a14386728731763175316431731043a6a186819573a463a4a5747154917370828672a731873176317531643143a673a463a473949153a143435164316310 box231_gram80_run0_eq (box231_gram80_run32_eq)

def box231_gram80 : Tree 12 := .close 42 0xa154a56363816531a186819563a4a57491a3a893a953a14386728731763175316431731043a6a186819573a463a4a5747154917370828672a731873176317531643143a673a463a473949153a143435164316310
private theorem box231_gram80_checked : box231_gram80.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram78_right = true :=
  Tree.checkToFrom_close_eq box231_gram80_run (by decide +kernel)

def box231_gram78 : Tree 12 := .split 16 0x7154879375317590a186819573a4a893a7939083a953985391538053a1434351 1 3 (60487701879237) box231_gram79 box231_gram80
private theorem box231_gram78_checked : box231_gram78.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram77_left = true :=
  Tree.checkToFrom_split_eq box231_gram78_run box231_gram78_left_eq box231_gram78_right_eq box231_gram79_checked box231_gram80_checked

private def box231_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram77_right.bind (run (encodedSigns sides) 32 0xa541a531a186318686a563a58195a57491a3a893a953a153867287a1763175316531a18663a5a5747154a893a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a7939083a9539853a15391538053a143435175316531))).map Grid.toRows)
private def box231_gram81_run0 : Option (Grid 12) := box231_gram81_run0Rows.map Grid.ofRows
private theorem box231_gram81_run0_eq : (box231_gram77_right.bind (run (encodedSigns sides) 32 0xa541a531a186318686a563a58195a57491a3a893a953a153867287a1763175316531a18663a5a5747154a893a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a7939083a9539853a15391538053a143435175316531)) = box231_gram81_run0 := by decide +kernel

private def box231_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram81_run0.bind (run (encodedSigns sides) 19 0xa541a531a186318686a563a58195a57491a3a893a953a153867287a1763175316531a18663a5))).map Grid.toRows)
private def box231_gram81_run32 : Option (Grid 12) := box231_gram81_run32Rows.map Grid.ofRows
private theorem box231_gram81_run32_eq : (box231_gram81_run0.bind (run (encodedSigns sides) 19 0xa541a531a186318686a563a58195a57491a3a893a953a153867287a1763175316531a18663a5)) = box231_gram81_run32 := by decide +kernel

private theorem box231_gram81_run : box231_gram77_right.bind (run (encodedSigns sides) 51 0xa541a531a186318686a563a58195a57491a3a893a953a153867287a1763175316531a18663a5a5747154a893a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a7939083a9539853a15391538053a143435175316531) = box231_gram81_run32 :=
  run_from_eq (encodedSigns sides) 32 19 0xa541a531a186318686a563a58195a57491a3a893a953a153867287a1763175316531a18663a5a5747154a893a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a7939083a9539853a15391538053a143435175316531 box231_gram81_run0_eq (box231_gram81_run32_eq)

def box231_gram81 : Tree 12 := .close 51 0xa541a531a186318686a563a58195a57491a3a893a953a153867287a1763175316531a18663a5a5747154a893a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a7939083a9539853a15391538053a143435175316531
private theorem box231_gram81_checked : box231_gram81.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram77_right = true :=
  Tree.checkToFrom_close_eq box231_gram81_run (by decide +kernel)

def box231_gram77 : Tree 12 := .split 17 0x43a671547531631060817590a9509083a05380536381504140318195739491534351 3 5 (-81883942986965) box231_gram78 box231_gram81
private theorem box231_gram77_checked : box231_gram77.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram75_right = true :=
  Tree.checkToFrom_split_eq box231_gram77_run box231_gram77_left_eq box231_gram77_right_eq box231_gram78_checked box231_gram81_checked

def box231_gram75 : Tree 12 := .split 17 0x71546381753175908195918390838053819580959183a05350414031739498534351 1 3 (49957447107875) box231_gram76 box231_gram77
theorem box231_gram75_checked : box231_gram75.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram59_right = true :=
  Tree.checkToFrom_split_eq box231_gram75_run box231_gram75_left_eq box231_gram75_right_eq box231_gram76_checked box231_gram77_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
