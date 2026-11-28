module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.Bounds

/-! # Motion replay on coherence interval 235
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box235_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram63_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351))).map Grid.toRows)
private def box235_gram81_run0 : Option (Grid 12) := box235_gram81_run0Rows.map Grid.ofRows
private theorem box235_gram81_run0_eq : (box235_gram63_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351)) = box235_gram81_run0 := by decide +kernel

private theorem box235_gram81_run : box235_gram63_right.bind (run (encodedSigns sides) 17 0x71546381753175908195918390838053819580959183a05350414031739498534351) = box235_gram81_run0 :=
  box235_gram81_run0_eq

private def box235_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box235_gram81_run0 0 0 1 3 (50163171344650) false).map Grid.toRows)
private def box235_gram81_left : Option (Grid 12) := box235_gram81_leftRows.map Grid.ofRows
private theorem box235_gram81_left_eq : splitChild? (encodedSigns sides) box235_gram81_run0 0 0 1 3 (50163171344650) false = box235_gram81_left := by decide +kernel

private def box235_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box235_gram81_run0 0 0 1 3 (50163171344650) true).map Grid.toRows)
private def box235_gram81_right : Option (Grid 12) := box235_gram81_rightRows.map Grid.ofRows
private theorem box235_gram81_right_eq : splitChild? (encodedSigns sides) box235_gram81_run0 0 0 1 3 (50163171344650) true = box235_gram81_right := by decide +kernel

private def box235_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram81_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box235_gram82_run0 : Option (Grid 12) := box235_gram82_run0Rows.map Grid.ofRows
private theorem box235_gram82_run0_eq : (box235_gram81_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310)) = box235_gram82_run0 := by decide +kernel

private theorem box235_gram82_run : box235_gram81_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310) = box235_gram82_run0 :=
  box235_gram82_run0_eq

def box235_gram82 : Tree 12 := .close 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310
private theorem box235_gram82_checked : box235_gram82.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram81_left = true :=
  Tree.checkToFrom_close_eq box235_gram82_run (by decide +kernel)

private def box235_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram81_right.bind (run (encodedSigns sides) 7 0xa731a950a0535041403173944351))).map Grid.toRows)
private def box235_gram83_run0 : Option (Grid 12) := box235_gram83_run0Rows.map Grid.ofRows
private theorem box235_gram83_run0_eq : (box235_gram81_right.bind (run (encodedSigns sides) 7 0xa731a950a0535041403173944351)) = box235_gram83_run0 := by decide +kernel

private theorem box235_gram83_run : box235_gram81_right.bind (run (encodedSigns sides) 7 0xa731a950a0535041403173944351) = box235_gram83_run0 :=
  box235_gram83_run0_eq

private def box235_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box235_gram83_run0 0 0 3 5 (-81920557211605) false).map Grid.toRows)
private def box235_gram83_left : Option (Grid 12) := box235_gram83_leftRows.map Grid.ofRows
private theorem box235_gram83_left_eq : splitChild? (encodedSigns sides) box235_gram83_run0 0 0 3 5 (-81920557211605) false = box235_gram83_left := by decide +kernel

private def box235_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box235_gram83_run0 0 0 3 5 (-81920557211605) true).map Grid.toRows)
private def box235_gram83_right : Option (Grid 12) := box235_gram83_rightRows.map Grid.ofRows
private theorem box235_gram83_right_eq : splitChild? (encodedSigns sides) box235_gram83_run0 0 0 3 5 (-81920557211605) true = box235_gram83_right := by decide +kernel

private def box235_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram83_left.bind (run (encodedSigns sides) 31 0x8793a15381957394a5747154638160819451a73175319170a18673947154a893a953a15370829451873175317590819573a49083985391538053a1434351))).map Grid.toRows)
private def box235_gram84_run0 : Option (Grid 12) := box235_gram84_run0Rows.map Grid.ofRows
private theorem box235_gram84_run0_eq : (box235_gram83_left.bind (run (encodedSigns sides) 31 0x8793a15381957394a5747154638160819451a73175319170a18673947154a893a953a15370829451873175317590819573a49083985391538053a1434351)) = box235_gram84_run0 := by decide +kernel

private theorem box235_gram84_run : box235_gram83_left.bind (run (encodedSigns sides) 31 0x8793a15381957394a5747154638160819451a73175319170a18673947154a893a953a15370829451873175317590819573a49083985391538053a1434351) = box235_gram84_run0 :=
  box235_gram84_run0_eq

private def box235_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box235_gram84_run0 0 0 1 3 (60662232627503) false).map Grid.toRows)
private def box235_gram84_left : Option (Grid 12) := box235_gram84_leftRows.map Grid.ofRows
private theorem box235_gram84_left_eq : splitChild? (encodedSigns sides) box235_gram84_run0 0 0 1 3 (60662232627503) false = box235_gram84_left := by decide +kernel

private def box235_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box235_gram84_run0 0 0 1 3 (60662232627503) true).map Grid.toRows)
private def box235_gram84_right : Option (Grid 12) := box235_gram84_rightRows.map Grid.ofRows
private theorem box235_gram84_right_eq : splitChild? (encodedSigns sides) box235_gram84_run0 0 0 1 3 (60662232627503) true = box235_gram84_right := by decide +kernel

private def box235_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram84_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a5747154a893a9539153a1437082867263814351a731873176317531643173106310))).map Grid.toRows)
private def box235_gram85_run0 : Option (Grid 12) := box235_gram85_run0Rows.map Grid.ofRows
private theorem box235_gram85_run0_eq : (box235_gram84_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a5747154a893a9539153a1437082867263814351a731873176317531643173106310)) = box235_gram85_run0 := by decide +kernel

private def box235_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram85_run0.bind (run (encodedSigns sides) 5 0x318686a5819563a4a574))).map Grid.toRows)
private def box235_gram85_run32 : Option (Grid 12) := box235_gram85_run32Rows.map Grid.ofRows
private theorem box235_gram85_run32_eq : (box235_gram85_run0.bind (run (encodedSigns sides) 5 0x318686a5819563a4a574)) = box235_gram85_run32 := by decide +kernel

private theorem box235_gram85_run : box235_gram84_left.bind (run (encodedSigns sides) 37 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a5747154a893a9539153a1437082867263814351a731873176317531643173106310) = box235_gram85_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a5747154a893a9539153a1437082867263814351a731873176317531643173106310 box235_gram85_run0_eq (box235_gram85_run32_eq)

def box235_gram85 : Tree 12 := .close 37 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a5747154a893a9539153a1437082867263814351a731873176317531643173106310
private theorem box235_gram85_checked : box235_gram85.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram84_left = true :=
  Tree.checkToFrom_close_eq box235_gram85_run (by decide +kernel)

private def box235_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram84_right.bind (run (encodedSigns sides) 32 0x4185846584638163867263816451873176316531731065a843a6819573a463a4715491a3a893a953a143708286726381873176317531643143a6a186819573a463a4a5747154879391738672a731873176317531643143a673a463a473948053a1434351643150316310))).map Grid.toRows)
private def box235_gram86_run0 : Option (Grid 12) := box235_gram86_run0Rows.map Grid.ofRows
private theorem box235_gram86_run0_eq : (box235_gram84_right.bind (run (encodedSigns sides) 32 0x4185846584638163867263816451873176316531731065a843a6819573a463a4715491a3a893a953a143708286726381873176317531643143a6a186819573a463a4a5747154879391738672a731873176317531643143a673a463a473948053a1434351643150316310)) = box235_gram86_run0 := by decide +kernel

private def box235_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram86_run0.bind (run (encodedSigns sides) 21 0x4185846584638163867263816451873176316531731065a843a6819573a463a4715491a3a893a953a143))).map Grid.toRows)
private def box235_gram86_run32 : Option (Grid 12) := box235_gram86_run32Rows.map Grid.ofRows
private theorem box235_gram86_run32_eq : (box235_gram86_run0.bind (run (encodedSigns sides) 21 0x4185846584638163867263816451873176316531731065a843a6819573a463a4715491a3a893a953a143)) = box235_gram86_run32 := by decide +kernel

private theorem box235_gram86_run : box235_gram84_right.bind (run (encodedSigns sides) 53 0x4185846584638163867263816451873176316531731065a843a6819573a463a4715491a3a893a953a143708286726381873176317531643143a6a186819573a463a4a5747154879391738672a731873176317531643143a673a463a473948053a1434351643150316310) = box235_gram86_run32 :=
  run_from_eq (encodedSigns sides) 32 21 0x4185846584638163867263816451873176316531731065a843a6819573a463a4715491a3a893a953a143708286726381873176317531643143a6a186819573a463a4a5747154879391738672a731873176317531643143a673a463a473948053a1434351643150316310 box235_gram86_run0_eq (box235_gram86_run32_eq)

def box235_gram86 : Tree 12 := .close 53 0x4185846584638163867263816451873176316531731065a843a6819573a463a4715491a3a893a953a143708286726381873176317531643143a6a186819573a463a4a5747154879391738672a731873176317531643143a673a463a473948053a1434351643150316310
private theorem box235_gram86_checked : box235_gram86.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram84_right = true :=
  Tree.checkToFrom_close_eq box235_gram86_run (by decide +kernel)

def box235_gram84 : Tree 12 := .split 31 0x8793a15381957394a5747154638160819451a73175319170a18673947154a893a953a15370829451873175317590819573a49083985391538053a1434351 1 3 (60662232627503) box235_gram85 box235_gram86
private theorem box235_gram84_checked : box235_gram84.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram83_left = true :=
  Tree.checkToFrom_split_eq box235_gram84_run box235_gram84_left_eq box235_gram84_right_eq box235_gram85_checked box235_gram86_checked

private def box235_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram83_right.bind (run (encodedSigns sides) 32 0x876287a186a17631a18686a563a58195715491a3a8938793a953a1538672873176317531653163a5a5747154a731753165317590631060a5819573a463a47394715490839853a1539153a0538053a143435175316531))).map Grid.toRows)
private def box235_gram87_run0 : Option (Grid 12) := box235_gram87_run0Rows.map Grid.ofRows
private theorem box235_gram87_run0_eq : (box235_gram83_right.bind (run (encodedSigns sides) 32 0x876287a186a17631a18686a563a58195715491a3a8938793a953a1538672873176317531653163a5a5747154a731753165317590631060a5819573a463a47394715490839853a1539153a0538053a143435175316531)) = box235_gram87_run0 := by decide +kernel

private def box235_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram87_run0.bind (run (encodedSigns sides) 11 0x876287a186a17631a18686a563a58195715491a3a893))).map Grid.toRows)
private def box235_gram87_run32 : Option (Grid 12) := box235_gram87_run32Rows.map Grid.ofRows
private theorem box235_gram87_run32_eq : (box235_gram87_run0.bind (run (encodedSigns sides) 11 0x876287a186a17631a18686a563a58195715491a3a893)) = box235_gram87_run32 := by decide +kernel

private theorem box235_gram87_run : box235_gram83_right.bind (run (encodedSigns sides) 43 0x876287a186a17631a18686a563a58195715491a3a8938793a953a1538672873176317531653163a5a5747154a731753165317590631060a5819573a463a47394715490839853a1539153a0538053a143435175316531) = box235_gram87_run32 :=
  run_from_eq (encodedSigns sides) 32 11 0x876287a186a17631a18686a563a58195715491a3a8938793a953a1538672873176317531653163a5a5747154a731753165317590631060a5819573a463a47394715490839853a1539153a0538053a143435175316531 box235_gram87_run0_eq (box235_gram87_run32_eq)

def box235_gram87 : Tree 12 := .close 43 0x876287a186a17631a18686a563a58195715491a3a8938793a953a1538672873176317531653163a5a5747154a731753165317590631060a5819573a463a47394715490839853a1539153a0538053a143435175316531
private theorem box235_gram87_checked : box235_gram87.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram83_right = true :=
  Tree.checkToFrom_close_eq box235_gram87_run (by decide +kernel)

def box235_gram83 : Tree 12 := .split 7 0xa731a950a0535041403173944351 3 5 (-81920557211605) box235_gram84 box235_gram87
private theorem box235_gram83_checked : box235_gram83.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram81_right = true :=
  Tree.checkToFrom_split_eq box235_gram83_run box235_gram83_left_eq box235_gram83_right_eq box235_gram84_checked box235_gram87_checked

def box235_gram81 : Tree 12 := .split 17 0x71546381753175908195918390838053819580959183a05350414031739498534351 1 3 (50163171344650) box235_gram82 box235_gram83
theorem box235_gram81_checked : box235_gram81.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram63_right = true :=
  Tree.checkToFrom_split_eq box235_gram81_run box235_gram81_left_eq box235_gram81_right_eq box235_gram82_checked box235_gram83_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
