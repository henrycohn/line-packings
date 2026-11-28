module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box237.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box237.Bounds

/-! # Motion replay on coherence interval 237
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box237_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram63_right.bind (run (encodedSigns sides) 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351))).map Grid.toRows)
private def box237_gram81_run0 : Option (Grid 12) := box237_gram81_run0Rows.map Grid.ofRows
private theorem box237_gram81_run0_eq : (box237_gram63_right.bind (run (encodedSigns sides) 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351)) = box237_gram81_run0 := by decide +kernel

private theorem box237_gram81_run : box237_gram63_right.bind (run (encodedSigns sides) 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351) = box237_gram81_run0 :=
  box237_gram81_run0_eq

private def box237_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram81_run0 0 0 1 3 (50266031272256) false).map Grid.toRows)
private def box237_gram81_left : Option (Grid 12) := box237_gram81_leftRows.map Grid.ofRows
private theorem box237_gram81_left_eq : splitChild? (encodedSigns sides) box237_gram81_run0 0 0 1 3 (50266031272256) false = box237_gram81_left := by decide +kernel

private def box237_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram81_run0 0 0 1 3 (50266031272256) true).map Grid.toRows)
private def box237_gram81_right : Option (Grid 12) := box237_gram81_rightRows.map Grid.ofRows
private theorem box237_gram81_right_eq : splitChild? (encodedSigns sides) box237_gram81_run0 0 0 1 3 (50266031272256) true = box237_gram81_right := by decide +kernel

private def box237_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram81_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box237_gram82_run0 : Option (Grid 12) := box237_gram82_run0Rows.map Grid.ofRows
private theorem box237_gram82_run0_eq : (box237_gram81_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310)) = box237_gram82_run0 := by decide +kernel

private theorem box237_gram82_run : box237_gram81_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310) = box237_gram82_run0 :=
  box237_gram82_run0_eq

def box237_gram82 : Tree 12 := .close 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310
private theorem box237_gram82_checked : box237_gram82.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram81_left = true :=
  Tree.checkToFrom_close_eq box237_gram82_run (by decide +kernel)

private def box237_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram81_right.bind (run (encodedSigns sides) 7 0xa9509083a0538053504140314351))).map Grid.toRows)
private def box237_gram83_run0 : Option (Grid 12) := box237_gram83_run0Rows.map Grid.ofRows
private theorem box237_gram83_run0_eq : (box237_gram81_right.bind (run (encodedSigns sides) 7 0xa9509083a0538053504140314351)) = box237_gram83_run0 := by decide +kernel

private theorem box237_gram83_run : box237_gram81_right.bind (run (encodedSigns sides) 7 0xa9509083a0538053504140314351) = box237_gram83_run0 :=
  box237_gram83_run0_eq

private def box237_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram83_run0 0 0 3 5 (-81938783155710) false).map Grid.toRows)
private def box237_gram83_left : Option (Grid 12) := box237_gram83_leftRows.map Grid.ofRows
private theorem box237_gram83_left_eq : splitChild? (encodedSigns sides) box237_gram83_run0 0 0 3 5 (-81938783155710) false = box237_gram83_left := by decide +kernel

private def box237_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram83_run0 0 0 3 5 (-81938783155710) true).map Grid.toRows)
private def box237_gram83_right : Option (Grid 12) := box237_gram83_rightRows.map Grid.ofRows
private theorem box237_gram83_right_eq : splitChild? (encodedSigns sides) box237_gram83_run0 0 0 3 5 (-81938783155710) true = box237_gram83_right := by decide +kernel

private def box237_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram83_left.bind (run (encodedSigns sides) 17 0x879373947154708263816081945187317531759081959083985391538053a1434351))).map Grid.toRows)
private def box237_gram84_run0 : Option (Grid 12) := box237_gram84_run0Rows.map Grid.ofRows
private theorem box237_gram84_run0_eq : (box237_gram83_left.bind (run (encodedSigns sides) 17 0x879373947154708263816081945187317531759081959083985391538053a1434351)) = box237_gram84_run0 := by decide +kernel

private theorem box237_gram84_run : box237_gram83_left.bind (run (encodedSigns sides) 17 0x879373947154708263816081945187317531759081959083985391538053a1434351) = box237_gram84_run0 :=
  box237_gram84_run0_eq

private def box237_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram84_run0 0 0 1 3 (60749473011888) false).map Grid.toRows)
private def box237_gram84_left : Option (Grid 12) := box237_gram84_leftRows.map Grid.ofRows
private theorem box237_gram84_left_eq : splitChild? (encodedSigns sides) box237_gram84_run0 0 0 1 3 (60749473011888) false = box237_gram84_left := by decide +kernel

private def box237_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box237_gram84_run0 0 0 1 3 (60749473011888) true).map Grid.toRows)
private def box237_gram84_right : Option (Grid 12) := box237_gram84_rightRows.map Grid.ofRows
private theorem box237_gram84_right_eq : splitChild? (encodedSigns sides) box237_gram84_run0 0 0 1 3 (60749473011888) true = box237_gram84_right := by decide +kernel

private def box237_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram84_left.bind (run (encodedSigns sides) 32 0xa9b6a685a574a8939683a95386726381a7318731763175316531a186819573a463a47394a57471549153a143867263814351a7318731763175316431917073106310))).map Grid.toRows)
private def box237_gram85_run0 : Option (Grid 12) := box237_gram85_run0Rows.map Grid.ofRows
private theorem box237_gram85_run0_eq : (box237_gram84_left.bind (run (encodedSigns sides) 32 0xa9b6a685a574a8939683a95386726381a7318731763175316531a186819573a463a47394a57471549153a143867263814351a7318731763175316431917073106310)) = box237_gram85_run0 := by decide +kernel

private def box237_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram85_run0.bind (run (encodedSigns sides) 1 0xa9b6))).map Grid.toRows)
private def box237_gram85_run32 : Option (Grid 12) := box237_gram85_run32Rows.map Grid.ofRows
private theorem box237_gram85_run32_eq : (box237_gram85_run0.bind (run (encodedSigns sides) 1 0xa9b6)) = box237_gram85_run32 := by decide +kernel

private theorem box237_gram85_run : box237_gram84_left.bind (run (encodedSigns sides) 33 0xa9b6a685a574a8939683a95386726381a7318731763175316531a186819573a463a47394a57471549153a143867263814351a7318731763175316431917073106310) = box237_gram85_run32 :=
  run_from_eq (encodedSigns sides) 32 1 0xa9b6a685a574a8939683a95386726381a7318731763175316531a186819573a463a47394a57471549153a143867263814351a7318731763175316431917073106310 box237_gram85_run0_eq (box237_gram85_run32_eq)

def box237_gram85 : Tree 12 := .close 33 0xa9b6a685a574a8939683a95386726381a7318731763175316531a186819573a463a47394a57471549153a143867263814351a7318731763175316431917073106310
private theorem box237_gram85_checked : box237_gram85.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram84_left = true :=
  Tree.checkToFrom_close_eq box237_gram85_run (by decide +kernel)

private def box237_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram84_right.bind (run (encodedSigns sides) 32 0xa9b69683a953a64386726381873176316431731043a673a463a4a574708286726381a7318731763175316431731043a6a186819563a471549173708286728731763175316431819573a463a4739491534351a731643180316310))).map Grid.toRows)
private def box237_gram86_run0 : Option (Grid 12) := box237_gram86_run0Rows.map Grid.ofRows
private theorem box237_gram86_run0_eq : (box237_gram84_right.bind (run (encodedSigns sides) 32 0xa9b69683a953a64386726381873176316431731043a673a463a4a574708286726381a7318731763175316431731043a6a186819563a471549173708286728731763175316431819573a463a4739491534351a731643180316310)) = box237_gram86_run0 := by decide +kernel

private def box237_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram86_run0.bind (run (encodedSigns sides) 13 0xa9b69683a953a64386726381873176316431731043a673a463a4))).map Grid.toRows)
private def box237_gram86_run32 : Option (Grid 12) := box237_gram86_run32Rows.map Grid.ofRows
private theorem box237_gram86_run32_eq : (box237_gram86_run0.bind (run (encodedSigns sides) 13 0xa9b69683a953a64386726381873176316431731043a673a463a4)) = box237_gram86_run32 := by decide +kernel

private theorem box237_gram86_run : box237_gram84_right.bind (run (encodedSigns sides) 45 0xa9b69683a953a64386726381873176316431731043a673a463a4a574708286726381a7318731763175316431731043a6a186819563a471549173708286728731763175316431819573a463a4739491534351a731643180316310) = box237_gram86_run32 :=
  run_from_eq (encodedSigns sides) 32 13 0xa9b69683a953a64386726381873176316431731043a673a463a4a574708286726381a7318731763175316431731043a6a186819563a471549173708286728731763175316431819573a463a4739491534351a731643180316310 box237_gram86_run0_eq (box237_gram86_run32_eq)

def box237_gram86 : Tree 12 := .close 45 0xa9b69683a953a64386726381873176316431731043a673a463a4a574708286726381a7318731763175316431731043a6a186819563a471549173708286728731763175316431819573a463a4739491534351a731643180316310
private theorem box237_gram86_checked : box237_gram86.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram84_right = true :=
  Tree.checkToFrom_close_eq box237_gram86_run (by decide +kernel)

def box237_gram84 : Tree 12 := .split 17 0x879373947154708263816081945187317531759081959083985391538053a1434351 1 3 (60749473011888) box237_gram85 box237_gram86
private theorem box237_gram84_checked : box237_gram84.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram83_left = true :=
  Tree.checkToFrom_split_eq box237_gram84_run box237_gram84_left_eq box237_gram84_right_eq box237_gram85_checked box237_gram86_checked

private def box237_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram83_right.bind (run (encodedSigns sides) 32 0x876287a186a17631a18686a563a58195715491a3a8938793a953a153867287a173a1763175316531a18663a5a5747154a893a953a153a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053a1437351435175316531))).map Grid.toRows)
private def box237_gram87_run0 : Option (Grid 12) := box237_gram87_run0Rows.map Grid.ofRows
private theorem box237_gram87_run0_eq : (box237_gram83_right.bind (run (encodedSigns sides) 32 0x876287a186a17631a18686a563a58195715491a3a8938793a953a153867287a173a1763175316531a18663a5a5747154a893a953a153a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053a1437351435175316531)) = box237_gram87_run0 := by decide +kernel

private def box237_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram87_run0.bind (run (encodedSigns sides) 22 0x876287a186a17631a18686a563a58195715491a3a8938793a953a153867287a173a1763175316531a18663a5))).map Grid.toRows)
private def box237_gram87_run32 : Option (Grid 12) := box237_gram87_run32Rows.map Grid.ofRows
private theorem box237_gram87_run32_eq : (box237_gram87_run0.bind (run (encodedSigns sides) 22 0x876287a186a17631a18686a563a58195715491a3a8938793a953a153867287a173a1763175316531a18663a5)) = box237_gram87_run32 := by decide +kernel

private theorem box237_gram87_run : box237_gram83_right.bind (run (encodedSigns sides) 54 0x876287a186a17631a18686a563a58195715491a3a8938793a953a153867287a173a1763175316531a18663a5a5747154a893a953a153a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053a1437351435175316531) = box237_gram87_run32 :=
  run_from_eq (encodedSigns sides) 32 22 0x876287a186a17631a18686a563a58195715491a3a8938793a953a153867287a173a1763175316531a18663a5a5747154a893a953a153a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053a1437351435175316531 box237_gram87_run0_eq (box237_gram87_run32_eq)

def box237_gram87 : Tree 12 := .close 54 0x876287a186a17631a18686a563a58195715491a3a8938793a953a153867287a173a1763175316531a18663a5a5747154a893a953a153a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053a1437351435175316531
private theorem box237_gram87_checked : box237_gram87.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram83_right = true :=
  Tree.checkToFrom_close_eq box237_gram87_run (by decide +kernel)

def box237_gram83 : Tree 12 := .split 7 0xa9509083a0538053504140314351 3 5 (-81938783155710) box237_gram84 box237_gram87
private theorem box237_gram83_checked : box237_gram83.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram81_right = true :=
  Tree.checkToFrom_split_eq box237_gram83_run box237_gram83_left_eq box237_gram83_right_eq box237_gram84_checked box237_gram87_checked

def box237_gram81 : Tree 12 := .split 18 0x759071549083805363817590819580959183a05350417531403181957394918398534351 1 3 (50266031272256) box237_gram82 box237_gram83
theorem box237_gram81_checked : box237_gram81.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram63_right = true :=
  Tree.checkToFrom_split_eq box237_gram81_run box237_gram81_left_eq box237_gram81_right_eq box237_gram82_checked box237_gram83_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
