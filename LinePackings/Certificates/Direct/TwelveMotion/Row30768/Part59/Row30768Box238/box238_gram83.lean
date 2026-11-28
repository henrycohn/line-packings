module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box238.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box238.Bounds

/-! # Motion replay on coherence interval 238
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box238_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram65_right.bind (run (encodedSigns sides) 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351))).map Grid.toRows)
private def box238_gram83_run0 : Option (Grid 12) := box238_gram83_run0Rows.map Grid.ofRows
private theorem box238_gram83_run0_eq : (box238_gram65_right.bind (run (encodedSigns sides) 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351)) = box238_gram83_run0 := by decide +kernel

private theorem box238_gram83_run : box238_gram65_right.bind (run (encodedSigns sides) 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351) = box238_gram83_run0 :=
  box238_gram83_run0_eq

private def box238_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram83_run0 0 0 1 3 (50317460655197) false).map Grid.toRows)
private def box238_gram83_left : Option (Grid 12) := box238_gram83_leftRows.map Grid.ofRows
private theorem box238_gram83_left_eq : splitChild? (encodedSigns sides) box238_gram83_run0 0 0 1 3 (50317460655197) false = box238_gram83_left := by decide +kernel

private def box238_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram83_run0 0 0 1 3 (50317460655197) true).map Grid.toRows)
private def box238_gram83_right : Option (Grid 12) := box238_gram83_rightRows.map Grid.ofRows
private theorem box238_gram83_right_eq : splitChild? (encodedSigns sides) box238_gram83_run0 0 0 1 3 (50317460655197) true = box238_gram83_right := by decide +kernel

private def box238_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram83_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box238_gram84_run0 : Option (Grid 12) := box238_gram84_run0Rows.map Grid.ofRows
private theorem box238_gram84_run0_eq : (box238_gram83_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310)) = box238_gram84_run0 := by decide +kernel

private theorem box238_gram84_run : box238_gram83_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310) = box238_gram84_run0 :=
  box238_gram84_run0_eq

def box238_gram84 : Tree 12 := .close 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310
private theorem box238_gram84_checked : box238_gram84.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram83_left = true :=
  Tree.checkToFrom_close_eq box238_gram84_run (by decide +kernel)

private def box238_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram83_right.bind (run (encodedSigns sides) 13 0x7590a95071549083a05380536381504175314031819591534351))).map Grid.toRows)
private def box238_gram85_run0 : Option (Grid 12) := box238_gram85_run0Rows.map Grid.ofRows
private theorem box238_gram85_run0_eq : (box238_gram83_right.bind (run (encodedSigns sides) 13 0x7590a95071549083a05380536381504175314031819591534351)) = box238_gram85_run0 := by decide +kernel

private theorem box238_gram85_run : box238_gram83_right.bind (run (encodedSigns sides) 13 0x7590a95071549083a05380536381504175314031819591534351) = box238_gram85_run0 :=
  box238_gram85_run0_eq

private def box238_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram85_run0 0 0 3 5 (-81947875796328) false).map Grid.toRows)
private def box238_gram85_left : Option (Grid 12) := box238_gram85_leftRows.map Grid.ofRows
private theorem box238_gram85_left_eq : splitChild? (encodedSigns sides) box238_gram85_run0 0 0 3 5 (-81947875796328) false = box238_gram85_left := by decide +kernel

private def box238_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram85_run0 0 0 3 5 (-81947875796328) true).map Grid.toRows)
private def box238_gram85_right : Option (Grid 12) := box238_gram85_rightRows.map Grid.ofRows
private theorem box238_gram85_right_eq : splitChild? (encodedSigns sides) box238_gram85_run0 0 0 3 5 (-81947875796328) true = box238_gram85_right := by decide +kernel

private def box238_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram85_left.bind (run (encodedSigns sides) 25 0x8793708263818731a186819573947154a893608194519170a953a153708287317531759081959083985391538053a1434351))).map Grid.toRows)
private def box238_gram86_run0 : Option (Grid 12) := box238_gram86_run0Rows.map Grid.ofRows
private theorem box238_gram86_run0_eq : (box238_gram85_left.bind (run (encodedSigns sides) 25 0x8793708263818731a186819573947154a893608194519170a953a153708287317531759081959083985391538053a1434351)) = box238_gram86_run0 := by decide +kernel

private theorem box238_gram86_run : box238_gram85_left.bind (run (encodedSigns sides) 25 0x8793708263818731a186819573947154a893608194519170a953a153708287317531759081959083985391538053a1434351) = box238_gram86_run0 :=
  box238_gram86_run0_eq

private def box238_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram86_run0 0 0 1 3 (60793086906892) false).map Grid.toRows)
private def box238_gram86_left : Option (Grid 12) := box238_gram86_leftRows.map Grid.ofRows
private theorem box238_gram86_left_eq : splitChild? (encodedSigns sides) box238_gram86_run0 0 0 1 3 (60793086906892) false = box238_gram86_left := by decide +kernel

private def box238_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box238_gram86_run0 0 0 1 3 (60793086906892) true).map Grid.toRows)
private def box238_gram86_right : Option (Grid 12) := box238_gram86_rightRows.map Grid.ofRows
private theorem box238_gram86_right_eq : splitChild? (encodedSigns sides) box238_gram86_run0 0 0 1 3 (60793086906892) true = box238_gram86_right := by decide +kernel

private def box238_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram86_left.bind (run (encodedSigns sides) 32 0xa9b6a685a574a8939683a95386726381a7318731763175316531819573a463a47394a57471549153a143867263814351a7318731763175316431917073106310))).map Grid.toRows)
private def box238_gram87_run0 : Option (Grid 12) := box238_gram87_run0Rows.map Grid.ofRows
private theorem box238_gram87_run0_eq : (box238_gram86_left.bind (run (encodedSigns sides) 32 0xa9b6a685a574a8939683a95386726381a7318731763175316531819573a463a47394a57471549153a143867263814351a7318731763175316431917073106310)) = box238_gram87_run0 := by decide +kernel

private theorem box238_gram87_run : box238_gram86_left.bind (run (encodedSigns sides) 32 0xa9b6a685a574a8939683a95386726381a7318731763175316531819573a463a47394a57471549153a143867263814351a7318731763175316431917073106310) = box238_gram87_run0 :=
  box238_gram87_run0_eq

def box238_gram87 : Tree 12 := .close 32 0xa9b6a685a574a8939683a95386726381a7318731763175316531819573a463a47394a57471549153a143867263814351a7318731763175316431917073106310
private theorem box238_gram87_checked : box238_gram87.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram86_left = true :=
  Tree.checkToFrom_close_eq box238_gram87_run (by decide +kernel)

private def box238_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram86_right.bind (run (encodedSigns sides) 32 0xa9b69683a953a64386726381873176316431731043a673a463a4a5747154708286726381a7318731763175316431731043a6819563a471549173708286728731763175316431819573a463a47394715491538053a1434351a7317531643150316310))).map Grid.toRows)
private def box238_gram88_run0 : Option (Grid 12) := box238_gram88_run0Rows.map Grid.ofRows
private theorem box238_gram88_run0_eq : (box238_gram86_right.bind (run (encodedSigns sides) 32 0xa9b69683a953a64386726381873176316431731043a673a463a4a5747154708286726381a7318731763175316431731043a6819563a471549173708286728731763175316431819573a463a47394715491538053a1434351a7317531643150316310)) = box238_gram88_run0 := by decide +kernel

private def box238_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram88_run0.bind (run (encodedSigns sides) 17 0xa9b69683a953a64386726381873176316431731043a673a463a4a574715470828672))).map Grid.toRows)
private def box238_gram88_run32 : Option (Grid 12) := box238_gram88_run32Rows.map Grid.ofRows
private theorem box238_gram88_run32_eq : (box238_gram88_run0.bind (run (encodedSigns sides) 17 0xa9b69683a953a64386726381873176316431731043a673a463a4a574715470828672)) = box238_gram88_run32 := by decide +kernel

private theorem box238_gram88_run : box238_gram86_right.bind (run (encodedSigns sides) 49 0xa9b69683a953a64386726381873176316431731043a673a463a4a5747154708286726381a7318731763175316431731043a6819563a471549173708286728731763175316431819573a463a47394715491538053a1434351a7317531643150316310) = box238_gram88_run32 :=
  run_from_eq (encodedSigns sides) 32 17 0xa9b69683a953a64386726381873176316431731043a673a463a4a5747154708286726381a7318731763175316431731043a6819563a471549173708286728731763175316431819573a463a47394715491538053a1434351a7317531643150316310 box238_gram88_run0_eq (box238_gram88_run32_eq)

def box238_gram88 : Tree 12 := .close 49 0xa9b69683a953a64386726381873176316431731043a673a463a4a5747154708286726381a7318731763175316431731043a6819563a471549173708286728731763175316431819573a463a47394715491538053a1434351a7317531643150316310
private theorem box238_gram88_checked : box238_gram88.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram86_right = true :=
  Tree.checkToFrom_close_eq box238_gram88_run (by decide +kernel)

def box238_gram86 : Tree 12 := .split 25 0x8793708263818731a186819573947154a893608194519170a953a153708287317531759081959083985391538053a1434351 1 3 (60793086906892) box238_gram87 box238_gram88
private theorem box238_gram86_checked : box238_gram86.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram85_left = true :=
  Tree.checkToFrom_split_eq box238_gram86_run box238_gram86_left_eq box238_gram86_right_eq box238_gram87_checked box238_gram88_checked

private def box238_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram85_right.bind (run (encodedSigns sides) 32 0x876287a186a176316310a186318686a563a58195a574715491a3a893a7938793a953a153867287a173a17631753165317590a18663a5a5747154a8939083a953a153805386725041a7318731763175316531403175906310a18663a560a5819573a47394a5747154a893a7939083a9539853a15391538053a1437351435175316531))).map Grid.toRows)
private def box238_gram89_run0 : Option (Grid 12) := box238_gram89_run0Rows.map Grid.ofRows
private theorem box238_gram89_run0_eq : (box238_gram85_right.bind (run (encodedSigns sides) 32 0x876287a186a176316310a186318686a563a58195a574715491a3a893a7938793a953a153867287a173a17631753165317590a18663a5a5747154a8939083a953a153805386725041a7318731763175316531403175906310a18663a560a5819573a47394a5747154a893a7939083a9539853a15391538053a1437351435175316531)) = box238_gram89_run0 := by decide +kernel

private def box238_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram89_run0.bind (run (encodedSigns sides) 32 0x876287a186a176316310a186318686a563a58195a574715491a3a893a7938793a953a153867287a173a17631753165317590a18663a5a5747154a8939083a953a153))).map Grid.toRows)
private def box238_gram89_run32 : Option (Grid 12) := box238_gram89_run32Rows.map Grid.ofRows
private theorem box238_gram89_run32_eq : (box238_gram89_run0.bind (run (encodedSigns sides) 32 0x876287a186a176316310a186318686a563a58195a574715491a3a893a7938793a953a153867287a173a17631753165317590a18663a5a5747154a8939083a953a153)) = box238_gram89_run32 := by decide +kernel

private def box238_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram89_run32.bind (run (encodedSigns sides) 1 0x8762))).map Grid.toRows)
private def box238_gram89_run64 : Option (Grid 12) := box238_gram89_run64Rows.map Grid.ofRows
private theorem box238_gram89_run64_eq : (box238_gram89_run32.bind (run (encodedSigns sides) 1 0x8762)) = box238_gram89_run64 := by decide +kernel

private theorem box238_gram89_run : box238_gram85_right.bind (run (encodedSigns sides) 65 0x876287a186a176316310a186318686a563a58195a574715491a3a893a7938793a953a153867287a173a17631753165317590a18663a5a5747154a8939083a953a153805386725041a7318731763175316531403175906310a18663a560a5819573a47394a5747154a893a7939083a9539853a15391538053a1437351435175316531) = box238_gram89_run64 :=
  run_from_eq (encodedSigns sides) 32 33 0x876287a186a176316310a186318686a563a58195a574715491a3a893a7938793a953a153867287a173a17631753165317590a18663a5a5747154a8939083a953a153805386725041a7318731763175316531403175906310a18663a560a5819573a47394a5747154a893a7939083a9539853a15391538053a1437351435175316531 box238_gram89_run0_eq (run_from_eq (encodedSigns sides) 32 1 0x876287a186a176316310a186318686a563a58195a574715491a3a893a7938793a953a153867287a173a17631753165317590a18663a5a5747154a8939083a953a153 box238_gram89_run32_eq (box238_gram89_run64_eq))

def box238_gram89 : Tree 12 := .close 65 0x876287a186a176316310a186318686a563a58195a574715491a3a893a7938793a953a153867287a173a17631753165317590a18663a5a5747154a8939083a953a153805386725041a7318731763175316531403175906310a18663a560a5819573a47394a5747154a893a7939083a9539853a15391538053a1437351435175316531
private theorem box238_gram89_checked : box238_gram89.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram85_right = true :=
  Tree.checkToFrom_close_eq box238_gram89_run (by decide +kernel)

def box238_gram85 : Tree 12 := .split 13 0x7590a95071549083a05380536381504175314031819591534351 3 5 (-81947875796328) box238_gram86 box238_gram89
private theorem box238_gram85_checked : box238_gram85.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram83_right = true :=
  Tree.checkToFrom_split_eq box238_gram85_run box238_gram85_left_eq box238_gram85_right_eq box238_gram86_checked box238_gram89_checked

def box238_gram83 : Tree 12 := .split 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351 1 3 (50317460655197) box238_gram84 box238_gram85
theorem box238_gram83_checked : box238_gram83.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram65_right = true :=
  Tree.checkToFrom_split_eq box238_gram83_run box238_gram83_left_eq box238_gram83_right_eq box238_gram84_checked box238_gram85_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
