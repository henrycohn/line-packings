module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box227.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box227.Bounds

/-! # Motion replay on coherence interval 227
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box227_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram57_right.bind (run (encodedSigns sides) 17 0x75909083805363818195809571549183a05350417531403181957394918398534351))).map Grid.toRows)
private def box227_gram73_run0 : Option (Grid 12) := box227_gram73_run0Rows.map Grid.ofRows
private theorem box227_gram73_run0_eq : (box227_gram57_right.bind (run (encodedSigns sides) 17 0x75909083805363818195809571549183a05350417531403181957394918398534351)) = box227_gram73_run0 := by decide +kernel

private theorem box227_gram73_run : box227_gram57_right.bind (run (encodedSigns sides) 17 0x75909083805363818195809571549183a05350417531403181957394918398534351) = box227_gram73_run0 :=
  box227_gram73_run0_eq

private def box227_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram73_run0 0 0 1 3 (49751717530554) false).map Grid.toRows)
private def box227_gram73_left : Option (Grid 12) := box227_gram73_leftRows.map Grid.ofRows
private theorem box227_gram73_left_eq : splitChild? (encodedSigns sides) box227_gram73_run0 0 0 1 3 (49751717530554) false = box227_gram73_left := by decide +kernel

private def box227_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram73_run0 0 0 1 3 (49751717530554) true).map Grid.toRows)
private def box227_gram73_right : Option (Grid 12) := box227_gram73_rightRows.map Grid.ofRows
private theorem box227_gram73_right_eq : splitChild? (encodedSigns sides) box227_gram73_run0 0 0 1 3 (49751717530554) true = box227_gram73_right := by decide +kernel

private def box227_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram73_left.bind (run (encodedSigns sides) 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box227_gram74_run0 : Option (Grid 12) := box227_gram74_run0Rows.map Grid.ofRows
private theorem box227_gram74_run0_eq : (box227_gram73_left.bind (run (encodedSigns sides) 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310)) = box227_gram74_run0 := by decide +kernel

private theorem box227_gram74_run : box227_gram73_left.bind (run (encodedSigns sides) 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310) = box227_gram74_run0 :=
  box227_gram74_run0_eq

def box227_gram74 : Tree 12 := .close 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310
private theorem box227_gram74_checked : box227_gram74.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram73_left = true :=
  Tree.checkToFrom_close_eq box227_gram74_run (by decide +kernel)

private def box227_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram73_right.bind (run (encodedSigns sides) 17 0x43a671546310608175317590a9509083a05380536381504140318195739491534351))).map Grid.toRows)
private def box227_gram75_run0 : Option (Grid 12) := box227_gram75_run0Rows.map Grid.ofRows
private theorem box227_gram75_run0_eq : (box227_gram73_right.bind (run (encodedSigns sides) 17 0x43a671546310608175317590a9509083a05380536381504140318195739491534351)) = box227_gram75_run0 := by decide +kernel

private theorem box227_gram75_run : box227_gram73_right.bind (run (encodedSigns sides) 17 0x43a671546310608175317590a9509083a05380536381504140318195739491534351) = box227_gram75_run0 :=
  box227_gram75_run0_eq

private def box227_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram75_run0 0 0 3 5 (-81847112910005) false).map Grid.toRows)
private def box227_gram75_left : Option (Grid 12) := box227_gram75_leftRows.map Grid.ofRows
private theorem box227_gram75_left_eq : splitChild? (encodedSigns sides) box227_gram75_run0 0 0 3 5 (-81847112910005) false = box227_gram75_left := by decide +kernel

private def box227_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram75_run0 0 0 3 5 (-81847112910005) true).map Grid.toRows)
private def box227_gram75_right : Option (Grid 12) := box227_gram75_rightRows.map Grid.ofRows
private theorem box227_gram75_right_eq : splitChild? (encodedSigns sides) box227_gram75_run0 0 0 3 5 (-81847112910005) true = box227_gram75_right := by decide +kernel

private def box227_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram75_left.bind (run (encodedSigns sides) 22 0x739471547082638160819451873175317590a186819573a4a893a7939083a9539853a15391538053a1434351))).map Grid.toRows)
private def box227_gram76_run0 : Option (Grid 12) := box227_gram76_run0Rows.map Grid.ofRows
private theorem box227_gram76_run0_eq : (box227_gram75_left.bind (run (encodedSigns sides) 22 0x739471547082638160819451873175317590a186819573a4a893a7939083a9539853a15391538053a1434351)) = box227_gram76_run0 := by decide +kernel

private theorem box227_gram76_run : box227_gram75_left.bind (run (encodedSigns sides) 22 0x739471547082638160819451873175317590a186819573a4a893a7939083a9539853a15391538053a1434351) = box227_gram76_run0 :=
  box227_gram76_run0_eq

private def box227_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram76_run0 0 0 1 3 (60313105243948) false).map Grid.toRows)
private def box227_gram76_left : Option (Grid 12) := box227_gram76_leftRows.map Grid.ofRows
private theorem box227_gram76_left_eq : splitChild? (encodedSigns sides) box227_gram76_run0 0 0 1 3 (60313105243948) false = box227_gram76_left := by decide +kernel

private def box227_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box227_gram76_run0 0 0 1 3 (60313105243948) true).map Grid.toRows)
private def box227_gram76_right : Option (Grid 12) := box227_gram76_rightRows.map Grid.ofRows
private theorem box227_gram76_right_eq : splitChild? (encodedSigns sides) box227_gram76_run0 0 0 1 3 (60313105243948) true = box227_gram76_right := by decide +kernel

private def box227_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram76_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a57491a3a8939173a953a15386726451873176317531653165a873a463a47394a5747154867263814351a731873176317531643173106310))).map Grid.toRows)
private def box227_gram77_run0 : Option (Grid 12) := box227_gram77_run0Rows.map Grid.ofRows
private theorem box227_gram77_run0_eq : (box227_gram76_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a57491a3a8939173a953a15386726451873176317531653165a873a463a47394a5747154867263814351a731873176317531643173106310)) = box227_gram77_run0 := by decide +kernel

private theorem box227_gram77_run : box227_gram76_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a57491a3a8939173a953a15386726451873176317531653165a873a463a47394a5747154867263814351a731873176317531643173106310) = box227_gram77_run0 :=
  box227_gram77_run0_eq

def box227_gram77 : Tree 12 := .close 32 0x318686a5819563a4a57491a3a8939173a953a15386726451873176317531653165a873a463a47394a5747154867263814351a731873176317531643173106310
private theorem box227_gram77_checked : box227_gram77.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram76_left = true :=
  Tree.checkToFrom_close_eq box227_gram77_run (by decide +kernel)

private def box227_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram76_right.bind (run (encodedSigns sides) 32 0x534143a653864386318681956385846563a491a36583a953a143867263816451873176316531731065a843a6a186819573a463a4a5747154a8939173a95370828672a7318731763175316431759043a6819573a463a47394a5747154908391538053a14394514351a73175316431503191706310))).map Grid.toRows)
private def box227_gram78_run0 : Option (Grid 12) := box227_gram78_run0Rows.map Grid.ofRows
private theorem box227_gram78_run0_eq : (box227_gram76_right.bind (run (encodedSigns sides) 32 0x534143a653864386318681956385846563a491a36583a953a143867263816451873176316531731065a843a6a186819573a463a4a5747154a8939173a95370828672a7318731763175316431759043a6819573a463a47394a5747154908391538053a14394514351a73175316431503191706310)) = box227_gram78_run0 := by decide +kernel

private def box227_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram78_run0.bind (run (encodedSigns sides) 26 0x534143a653864386318681956385846563a491a36583a953a143867263816451873176316531731065a843a6a186819573a463a4))).map Grid.toRows)
private def box227_gram78_run32 : Option (Grid 12) := box227_gram78_run32Rows.map Grid.ofRows
private theorem box227_gram78_run32_eq : (box227_gram78_run0.bind (run (encodedSigns sides) 26 0x534143a653864386318681956385846563a491a36583a953a143867263816451873176316531731065a843a6a186819573a463a4)) = box227_gram78_run32 := by decide +kernel

private theorem box227_gram78_run : box227_gram76_right.bind (run (encodedSigns sides) 58 0x534143a653864386318681956385846563a491a36583a953a143867263816451873176316531731065a843a6a186819573a463a4a5747154a8939173a95370828672a7318731763175316431759043a6819573a463a47394a5747154908391538053a14394514351a73175316431503191706310) = box227_gram78_run32 :=
  run_from_eq (encodedSigns sides) 32 26 0x534143a653864386318681956385846563a491a36583a953a143867263816451873176316531731065a843a6a186819573a463a4a5747154a8939173a95370828672a7318731763175316431759043a6819573a463a47394a5747154908391538053a14394514351a73175316431503191706310 box227_gram78_run0_eq (box227_gram78_run32_eq)

def box227_gram78 : Tree 12 := .close 58 0x534143a653864386318681956385846563a491a36583a953a143867263816451873176316531731065a843a6a186819573a463a4a5747154a8939173a95370828672a7318731763175316431759043a6819573a463a47394a5747154908391538053a14394514351a73175316431503191706310
private theorem box227_gram78_checked : box227_gram78.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram76_right = true :=
  Tree.checkToFrom_close_eq box227_gram78_run (by decide +kernel)

def box227_gram76 : Tree 12 := .split 22 0x739471547082638160819451873175317590a186819573a4a893a7939083a9539853a15391538053a1434351 1 3 (60313105243948) box227_gram77 box227_gram78
private theorem box227_gram76_checked : box227_gram76.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram75_left = true :=
  Tree.checkToFrom_split_eq box227_gram76_run box227_gram76_left_eq box227_gram76_right_eq box227_gram77_checked box227_gram78_checked

private def box227_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram75_right.bind (run (encodedSigns sides) 32 0xa9b6a6859685a574a893a9539653867287a1635176317531653165a8a18663a58195a5747154a8939173a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a893a7939083a95391538053a143435175316531))).map Grid.toRows)
private def box227_gram79_run0 : Option (Grid 12) := box227_gram79_run0Rows.map Grid.ofRows
private theorem box227_gram79_run0_eq : (box227_gram75_right.bind (run (encodedSigns sides) 32 0xa9b6a6859685a574a893a9539653867287a1635176317531653165a8a18663a58195a5747154a8939173a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a893a7939083a95391538053a143435175316531)) = box227_gram79_run0 := by decide +kernel

private def box227_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram79_run0.bind (run (encodedSigns sides) 17 0xa9b6a6859685a574a893a9539653867287a1635176317531653165a8a18663a58195))).map Grid.toRows)
private def box227_gram79_run32 : Option (Grid 12) := box227_gram79_run32Rows.map Grid.ofRows
private theorem box227_gram79_run32_eq : (box227_gram79_run0.bind (run (encodedSigns sides) 17 0xa9b6a6859685a574a893a9539653867287a1635176317531653165a8a18663a58195)) = box227_gram79_run32 := by decide +kernel

private theorem box227_gram79_run : box227_gram75_right.bind (run (encodedSigns sides) 49 0xa9b6a6859685a574a893a9539653867287a1635176317531653165a8a18663a58195a5747154a8939173a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a893a7939083a95391538053a143435175316531) = box227_gram79_run32 :=
  run_from_eq (encodedSigns sides) 32 17 0xa9b6a6859685a574a893a9539653867287a1635176317531653165a8a18663a58195a5747154a8939173a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a893a7939083a95391538053a143435175316531 box227_gram79_run0_eq (box227_gram79_run32_eq)

def box227_gram79 : Tree 12 := .close 49 0xa9b6a6859685a574a893a9539653867287a1635176317531653165a8a18663a58195a5747154a8939173a953a1538672a731873176317531653175906310a18663a560a5819573a47394a5747154a893a7939083a95391538053a143435175316531
private theorem box227_gram79_checked : box227_gram79.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram75_right = true :=
  Tree.checkToFrom_close_eq box227_gram79_run (by decide +kernel)

def box227_gram75 : Tree 12 := .split 17 0x43a671546310608175317590a9509083a05380536381504140318195739491534351 3 5 (-81847112910005) box227_gram76 box227_gram79
private theorem box227_gram75_checked : box227_gram75.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram73_right = true :=
  Tree.checkToFrom_split_eq box227_gram75_run box227_gram75_left_eq box227_gram75_right_eq box227_gram76_checked box227_gram79_checked

def box227_gram73 : Tree 12 := .split 17 0x75909083805363818195809571549183a05350417531403181957394918398534351 1 3 (49751717530554) box227_gram74 box227_gram75
theorem box227_gram73_checked : box227_gram73.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram57_right = true :=
  Tree.checkToFrom_split_eq box227_gram73_run box227_gram73_left_eq box227_gram73_right_eq box227_gram74_checked box227_gram75_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
