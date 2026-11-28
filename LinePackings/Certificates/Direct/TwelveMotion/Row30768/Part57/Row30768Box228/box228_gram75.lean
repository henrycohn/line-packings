module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.Bounds

/-! # Motion replay on coherence interval 228
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box228_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram59_right.bind (run (encodedSigns sides) 17 0x75909083805363818195809571549183a05350417531403181957394918398534351))).map Grid.toRows)
private def box228_gram75_run0 : Option (Grid 12) := box228_gram75_run0Rows.map Grid.ofRows
private theorem box228_gram75_run0_eq : (box228_gram59_right.bind (run (encodedSigns sides) 17 0x75909083805363818195809571549183a05350417531403181957394918398534351)) = box228_gram75_run0 := by decide +kernel

private theorem box228_gram75_run : box228_gram59_right.bind (run (encodedSigns sides) 17 0x75909083805363818195809571549183a05350417531403181957394918398534351) = box228_gram75_run0 :=
  box228_gram75_run0_eq

private def box228_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram75_run0 0 0 1 3 (49803150392855) false).map Grid.toRows)
private def box228_gram75_left : Option (Grid 12) := box228_gram75_leftRows.map Grid.ofRows
private theorem box228_gram75_left_eq : splitChild? (encodedSigns sides) box228_gram75_run0 0 0 1 3 (49803150392855) false = box228_gram75_left := by decide +kernel

private def box228_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram75_run0 0 0 1 3 (49803150392855) true).map Grid.toRows)
private def box228_gram75_right : Option (Grid 12) := box228_gram75_rightRows.map Grid.ofRows
private theorem box228_gram75_right_eq : splitChild? (encodedSigns sides) box228_gram75_run0 0 0 1 3 (49803150392855) true = box228_gram75_right := by decide +kernel

private def box228_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram75_left.bind (run (encodedSigns sides) 25 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box228_gram76_run0 : Option (Grid 12) := box228_gram76_run0Rows.map Grid.ofRows
private theorem box228_gram76_run0_eq : (box228_gram75_left.bind (run (encodedSigns sides) 25 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a731873175316531a13073104310)) = box228_gram76_run0 := by decide +kernel

private theorem box228_gram76_run : box228_gram75_left.bind (run (encodedSigns sides) 25 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a731873175316531a13073104310) = box228_gram76_run0 :=
  box228_gram76_run0_eq

def box228_gram76 : Tree 12 := .close 25 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a731873175316531a13073104310
private theorem box228_gram76_checked : box228_gram76.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram75_left = true :=
  Tree.checkToFrom_close_eq box228_gram76_run (by decide +kernel)

private def box228_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram75_right.bind (run (encodedSigns sides) 15 0x43a67154631060817531a950a05380536381504140318195739491534351))).map Grid.toRows)
private def box228_gram77_run0 : Option (Grid 12) := box228_gram77_run0Rows.map Grid.ofRows
private theorem box228_gram77_run0_eq : (box228_gram75_right.bind (run (encodedSigns sides) 15 0x43a67154631060817531a950a05380536381504140318195739491534351)) = box228_gram77_run0 := by decide +kernel

private theorem box228_gram77_run : box228_gram75_right.bind (run (encodedSigns sides) 15 0x43a67154631060817531a950a05380536381504140318195739491534351) = box228_gram77_run0 :=
  box228_gram77_run0_eq

private def box228_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram77_run0 0 0 3 5 (-81856340626474) false).map Grid.toRows)
private def box228_gram77_left : Option (Grid 12) := box228_gram77_leftRows.map Grid.ofRows
private theorem box228_gram77_left_eq : splitChild? (encodedSigns sides) box228_gram77_run0 0 0 3 5 (-81856340626474) false = box228_gram77_left := by decide +kernel

private def box228_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram77_run0 0 0 3 5 (-81856340626474) true).map Grid.toRows)
private def box228_gram77_right : Option (Grid 12) := box228_gram77_rightRows.map Grid.ofRows
private theorem box228_gram77_right_eq : splitChild? (encodedSigns sides) box228_gram77_run0 0 0 3 5 (-81856340626474) true = box228_gram77_right := by decide +kernel

private def box228_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram77_left.bind (run (encodedSigns sides) 32 0x7154a15370826381a18681957394a57460819451a731873175319170a18673947154a89370828731945175317590819573a4a7939083a9539853a15391538053a1434351))).map Grid.toRows)
private def box228_gram78_run0 : Option (Grid 12) := box228_gram78_run0Rows.map Grid.ofRows
private theorem box228_gram78_run0_eq : (box228_gram77_left.bind (run (encodedSigns sides) 32 0x7154a15370826381a18681957394a57460819451a731873175319170a18673947154a89370828731945175317590819573a4a7939083a9539853a15391538053a1434351)) = box228_gram78_run0 := by decide +kernel

private def box228_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram78_run0.bind (run (encodedSigns sides) 2 0x7154a153))).map Grid.toRows)
private def box228_gram78_run32 : Option (Grid 12) := box228_gram78_run32Rows.map Grid.ofRows
private theorem box228_gram78_run32_eq : (box228_gram78_run0.bind (run (encodedSigns sides) 2 0x7154a153)) = box228_gram78_run32 := by decide +kernel

private theorem box228_gram78_run : box228_gram77_left.bind (run (encodedSigns sides) 34 0x7154a15370826381a18681957394a57460819451a731873175319170a18673947154a89370828731945175317590819573a4a7939083a9539853a15391538053a1434351) = box228_gram78_run32 :=
  run_from_eq (encodedSigns sides) 32 2 0x7154a15370826381a18681957394a57460819451a731873175319170a18673947154a89370828731945175317590819573a4a7939083a9539853a15391538053a1434351 box228_gram78_run0_eq (box228_gram78_run32_eq)

private def box228_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram78_run32 0 0 1 3 (60356760530620) false).map Grid.toRows)
private def box228_gram78_left : Option (Grid 12) := box228_gram78_leftRows.map Grid.ofRows
private theorem box228_gram78_left_eq : splitChild? (encodedSigns sides) box228_gram78_run32 0 0 1 3 (60356760530620) false = box228_gram78_left := by decide +kernel

private def box228_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box228_gram78_run32 0 0 1 3 (60356760530620) true).map Grid.toRows)
private def box228_gram78_right : Option (Grid 12) := box228_gram78_rightRows.map Grid.ofRows
private theorem box228_gram78_right_eq : splitChild? (encodedSigns sides) box228_gram78_run32 0 0 1 3 (60356760530620) true = box228_gram78_right := by decide +kernel

private def box228_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram78_left.bind (run (encodedSigns sides) 26 0x3186819563a491a3a953a1538672645187317631653165a873a463a47394a5747154867263814351a73187317631753164317310))).map Grid.toRows)
private def box228_gram79_run0 : Option (Grid 12) := box228_gram79_run0Rows.map Grid.ofRows
private theorem box228_gram79_run0_eq : (box228_gram78_left.bind (run (encodedSigns sides) 26 0x3186819563a491a3a953a1538672645187317631653165a873a463a47394a5747154867263814351a73187317631753164317310)) = box228_gram79_run0 := by decide +kernel

private theorem box228_gram79_run : box228_gram78_left.bind (run (encodedSigns sides) 26 0x3186819563a491a3a953a1538672645187317631653165a873a463a47394a5747154867263814351a73187317631753164317310) = box228_gram79_run0 :=
  box228_gram79_run0_eq

def box228_gram79 : Tree 12 := .close 26 0x3186819563a491a3a953a1538672645187317631653165a873a463a47394a5747154867263814351a73187317631753164317310
private theorem box228_gram79_checked : box228_gram79.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram78_left = true :=
  Tree.checkToFrom_close_eq box228_gram79_run (by decide +kernel)

private def box228_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram78_right.bind (run (encodedSigns sides) 32 0x8762873186317631731076baa7b631868195638573a463a4715491a36583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154a8939173a9538053708286725041a73187317631753164314031759043a6819573a463a47394a574715490839153a14394514351a73175316431803191706310))).map Grid.toRows)
private def box228_gram80_run0 : Option (Grid 12) := box228_gram80_run0Rows.map Grid.ofRows
private theorem box228_gram80_run0_eq : (box228_gram78_right.bind (run (encodedSigns sides) 32 0x8762873186317631731076baa7b631868195638573a463a4715491a36583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154a8939173a9538053708286725041a73187317631753164314031759043a6819573a463a47394a574715490839153a14394514351a73175316431803191706310)) = box228_gram80_run0 := by decide +kernel

private def box228_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram80_run0.bind (run (encodedSigns sides) 32 0x8762873186317631731076baa7b631868195638573a463a4715491a36583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154))).map Grid.toRows)
private def box228_gram80_run32 : Option (Grid 12) := box228_gram80_run32Rows.map Grid.ofRows
private theorem box228_gram80_run32_eq : (box228_gram80_run0.bind (run (encodedSigns sides) 32 0x8762873186317631731076baa7b631868195638573a463a4715491a36583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154)) = box228_gram80_run32 := by decide +kernel

private def box228_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram80_run32.bind (run (encodedSigns sides) 3 0x876287318631))).map Grid.toRows)
private def box228_gram80_run64 : Option (Grid 12) := box228_gram80_run64Rows.map Grid.ofRows
private theorem box228_gram80_run64_eq : (box228_gram80_run32.bind (run (encodedSigns sides) 3 0x876287318631)) = box228_gram80_run64 := by decide +kernel

private theorem box228_gram80_run : box228_gram78_right.bind (run (encodedSigns sides) 67 0x8762873186317631731076baa7b631868195638573a463a4715491a36583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154a8939173a9538053708286725041a73187317631753164314031759043a6819573a463a47394a574715490839153a14394514351a73175316431803191706310) = box228_gram80_run64 :=
  run_from_eq (encodedSigns sides) 32 35 0x8762873186317631731076baa7b631868195638573a463a4715491a36583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154a8939173a9538053708286725041a73187317631753164314031759043a6819573a463a47394a574715490839153a14394514351a73175316431803191706310 box228_gram80_run0_eq (run_from_eq (encodedSigns sides) 32 3 0x8762873186317631731076baa7b631868195638573a463a4715491a36583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154 box228_gram80_run32_eq (box228_gram80_run64_eq))

def box228_gram80 : Tree 12 := .close 67 0x8762873186317631731076baa7b631868195638573a463a4715491a36583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154a8939173a9538053708286725041a73187317631753164314031759043a6819573a463a47394a574715490839153a14394514351a73175316431803191706310
private theorem box228_gram80_checked : box228_gram80.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram78_right = true :=
  Tree.checkToFrom_close_eq box228_gram80_run (by decide +kernel)

def box228_gram78 : Tree 12 := .split 34 0x7154a15370826381a18681957394a57460819451a731873175319170a18673947154a89370828731945175317590819573a4a7939083a9539853a15391538053a1434351 1 3 (60356760530620) box228_gram79 box228_gram80
private theorem box228_gram78_checked : box228_gram78.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram77_left = true :=
  Tree.checkToFrom_split_eq box228_gram78_run box228_gram78_left_eq box228_gram78_right_eq box228_gram79_checked box228_gram80_checked

private def box228_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram77_right.bind (run (encodedSigns sides) 32 0x53a9a9b6a58686a5a6859685a574a893a9539653867287a176317531653165a8a18663a5a5747154a893a953a1538672a7318731763175316531759063a5819573a47394a5747154a7939083a953a15391538053a143435175316531))).map Grid.toRows)
private def box228_gram81_run0 : Option (Grid 12) := box228_gram81_run0Rows.map Grid.ofRows
private theorem box228_gram81_run0_eq : (box228_gram77_right.bind (run (encodedSigns sides) 32 0x53a9a9b6a58686a5a6859685a574a893a9539653867287a176317531653165a8a18663a5a5747154a893a953a1538672a7318731763175316531759063a5819573a47394a5747154a7939083a953a15391538053a143435175316531)) = box228_gram81_run0 := by decide +kernel

private def box228_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box228_gram81_run0.bind (run (encodedSigns sides) 14 0x53a9a9b6a58686a5a6859685a574a893a9539653867287a176317531))).map Grid.toRows)
private def box228_gram81_run32 : Option (Grid 12) := box228_gram81_run32Rows.map Grid.ofRows
private theorem box228_gram81_run32_eq : (box228_gram81_run0.bind (run (encodedSigns sides) 14 0x53a9a9b6a58686a5a6859685a574a893a9539653867287a176317531)) = box228_gram81_run32 := by decide +kernel

private theorem box228_gram81_run : box228_gram77_right.bind (run (encodedSigns sides) 46 0x53a9a9b6a58686a5a6859685a574a893a9539653867287a176317531653165a8a18663a5a5747154a893a953a1538672a7318731763175316531759063a5819573a47394a5747154a7939083a953a15391538053a143435175316531) = box228_gram81_run32 :=
  run_from_eq (encodedSigns sides) 32 14 0x53a9a9b6a58686a5a6859685a574a893a9539653867287a176317531653165a8a18663a5a5747154a893a953a1538672a7318731763175316531759063a5819573a47394a5747154a7939083a953a15391538053a143435175316531 box228_gram81_run0_eq (box228_gram81_run32_eq)

def box228_gram81 : Tree 12 := .close 46 0x53a9a9b6a58686a5a6859685a574a893a9539653867287a176317531653165a8a18663a5a5747154a893a953a1538672a7318731763175316531759063a5819573a47394a5747154a7939083a953a15391538053a143435175316531
private theorem box228_gram81_checked : box228_gram81.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram77_right = true :=
  Tree.checkToFrom_close_eq box228_gram81_run (by decide +kernel)

def box228_gram77 : Tree 12 := .split 15 0x43a67154631060817531a950a05380536381504140318195739491534351 3 5 (-81856340626474) box228_gram78 box228_gram81
private theorem box228_gram77_checked : box228_gram77.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram75_right = true :=
  Tree.checkToFrom_split_eq box228_gram77_run box228_gram77_left_eq box228_gram77_right_eq box228_gram78_checked box228_gram81_checked

def box228_gram75 : Tree 12 := .split 17 0x75909083805363818195809571549183a05350417531403181957394918398534351 1 3 (49803150392855) box228_gram76 box228_gram77
theorem box228_gram75_checked : box228_gram75.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram59_right = true :=
  Tree.checkToFrom_split_eq box228_gram75_run box228_gram75_left_eq box228_gram75_right_eq box228_gram76_checked box228_gram77_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
