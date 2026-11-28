module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.Bounds

/-! # Motion replay on coherence interval 234
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box234_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram59_right.bind (run (encodedSigns sides) 19 0x819571549183638175317590908380538195809571549183a053504175314031739498534351))).map Grid.toRows)
private def box234_gram75_run0 : Option (Grid 12) := box234_gram75_run0Rows.map Grid.ofRows
private theorem box234_gram75_run0_eq : (box234_gram59_right.bind (run (encodedSigns sides) 19 0x819571549183638175317590908380538195809571549183a053504175314031739498534351)) = box234_gram75_run0 := by decide +kernel

private theorem box234_gram75_run : box234_gram59_right.bind (run (encodedSigns sides) 19 0x819571549183638175317590908380538195809571549183a053504175314031739498534351) = box234_gram75_run0 :=
  box234_gram75_run0_eq

private def box234_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box234_gram75_run0 0 0 1 3 (50111740818977) false).map Grid.toRows)
private def box234_gram75_left : Option (Grid 12) := box234_gram75_leftRows.map Grid.ofRows
private theorem box234_gram75_left_eq : splitChild? (encodedSigns sides) box234_gram75_run0 0 0 1 3 (50111740818977) false = box234_gram75_left := by decide +kernel

private def box234_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box234_gram75_run0 0 0 1 3 (50111740818977) true).map Grid.toRows)
private def box234_gram75_right : Option (Grid 12) := box234_gram75_rightRows.map Grid.ofRows
private theorem box234_gram75_right_eq : splitChild? (encodedSigns sides) box234_gram75_run0 0 0 1 3 (50111740818977) true = box234_gram75_right := by decide +kernel

private def box234_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram75_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box234_gram76_run0 : Option (Grid 12) := box234_gram76_run0Rows.map Grid.ofRows
private theorem box234_gram76_run0_eq : (box234_gram75_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310)) = box234_gram76_run0 := by decide +kernel

private theorem box234_gram76_run : box234_gram75_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310) = box234_gram76_run0 :=
  box234_gram76_run0_eq

def box234_gram76 : Tree 12 := .close 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310
private theorem box234_gram76_checked : box234_gram76.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram75_left = true :=
  Tree.checkToFrom_close_eq box234_gram76_run (by decide +kernel)

private def box234_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram75_right.bind (run (encodedSigns sides) 11 0xa731a95071549083a0538053504175314031a1434351))).map Grid.toRows)
private def box234_gram77_run0 : Option (Grid 12) := box234_gram77_run0Rows.map Grid.ofRows
private theorem box234_gram77_run0_eq : (box234_gram75_right.bind (run (encodedSigns sides) 11 0xa731a95071549083a0538053504175314031a1434351)) = box234_gram77_run0 := by decide +kernel

private theorem box234_gram77_run : box234_gram75_right.bind (run (encodedSigns sides) 11 0xa731a95071549083a0538053504175314031a1434351) = box234_gram77_run0 :=
  box234_gram77_run0_eq

private def box234_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box234_gram77_run0 0 0 3 5 (-81911423930658) false).map Grid.toRows)
private def box234_gram77_left : Option (Grid 12) := box234_gram77_leftRows.map Grid.ofRows
private theorem box234_gram77_left_eq : splitChild? (encodedSigns sides) box234_gram77_run0 0 0 3 5 (-81911423930658) false = box234_gram77_left := by decide +kernel

private def box234_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box234_gram77_run0 0 0 3 5 (-81911423930658) true).map Grid.toRows)
private def box234_gram77_right : Option (Grid 12) := box234_gram77_rightRows.map Grid.ofRows
private theorem box234_gram77_right_eq : splitChild? (encodedSigns sides) box234_gram77_run0 0 0 3 5 (-81911423930658) true = box234_gram77_right := by decide +kernel

private def box234_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram77_left.bind (run (encodedSigns sides) 32 0xa186a574a8938793a953a1536381a731a18681957394a574a1539451a7319170a574a15370826081a7318731a18681957394a57471549451a731753191707394715470829451873175317590a186819573a4a8939083a9539853a153915380534351))).map Grid.toRows)
private def box234_gram78_run0 : Option (Grid 12) := box234_gram78_run0Rows.map Grid.ofRows
private theorem box234_gram78_run0_eq : (box234_gram77_left.bind (run (encodedSigns sides) 32 0xa186a574a8938793a953a1536381a731a18681957394a574a1539451a7319170a574a15370826081a7318731a18681957394a57471549451a731753191707394715470829451873175317590a186819573a4a8939083a9539853a153915380534351)) = box234_gram78_run0 := by decide +kernel

private def box234_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram78_run0.bind (run (encodedSigns sides) 17 0xa186a574a8938793a953a1536381a731a18681957394a574a1539451a7319170a574))).map Grid.toRows)
private def box234_gram78_run32 : Option (Grid 12) := box234_gram78_run32Rows.map Grid.ofRows
private theorem box234_gram78_run32_eq : (box234_gram78_run0.bind (run (encodedSigns sides) 17 0xa186a574a8938793a953a1536381a731a18681957394a574a1539451a7319170a574)) = box234_gram78_run32 := by decide +kernel

private theorem box234_gram78_run : box234_gram77_left.bind (run (encodedSigns sides) 49 0xa186a574a8938793a953a1536381a731a18681957394a574a1539451a7319170a574a15370826081a7318731a18681957394a57471549451a731753191707394715470829451873175317590a186819573a4a8939083a9539853a153915380534351) = box234_gram78_run32 :=
  run_from_eq (encodedSigns sides) 32 17 0xa186a574a8938793a953a1536381a731a18681957394a574a1539451a7319170a574a15370826081a7318731a18681957394a57471549451a731753191707394715470829451873175317590a186819573a4a8939083a9539853a153915380534351 box234_gram78_run0_eq (box234_gram78_run32_eq)

private def box234_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box234_gram78_run32 0 0 1 3 (60618606166611) false).map Grid.toRows)
private def box234_gram78_left : Option (Grid 12) := box234_gram78_leftRows.map Grid.ofRows
private theorem box234_gram78_left_eq : splitChild? (encodedSigns sides) box234_gram78_run32 0 0 1 3 (60618606166611) false = box234_gram78_left := by decide +kernel

private def box234_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box234_gram78_run32 0 0 1 3 (60618606166611) true).map Grid.toRows)
private def box234_gram78_right : Option (Grid 12) := box234_gram78_rightRows.map Grid.ofRows
private theorem box234_gram78_right_eq : splitChild? (encodedSigns sides) box234_gram78_run32 0 0 1 3 (60618606166611) true = box234_gram78_right := by decide +kernel

private def box234_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram78_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a574a893a95386726451a73187317631753165317590917065a8819573a463a47394a5747154a8939083a95391538053a1437082867243515041a73187317631753164318031403173106310))).map Grid.toRows)
private def box234_gram79_run0 : Option (Grid 12) := box234_gram79_run0Rows.map Grid.ofRows
private theorem box234_gram79_run0_eq : (box234_gram78_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a574a893a95386726451a73187317631753165317590917065a8819573a463a47394a5747154a8939083a95391538053a1437082867243515041a73187317631753164318031403173106310)) = box234_gram79_run0 := by decide +kernel

private def box234_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram79_run0.bind (run (encodedSigns sides) 10 0x318686a5819563a4a574a893a95386726451a731))).map Grid.toRows)
private def box234_gram79_run32 : Option (Grid 12) := box234_gram79_run32Rows.map Grid.ofRows
private theorem box234_gram79_run32_eq : (box234_gram79_run0.bind (run (encodedSigns sides) 10 0x318686a5819563a4a574a893a95386726451a731)) = box234_gram79_run32 := by decide +kernel

private theorem box234_gram79_run : box234_gram78_left.bind (run (encodedSigns sides) 42 0x318686a5819563a4a574a893a95386726451a73187317631753165317590917065a8819573a463a47394a5747154a8939083a95391538053a1437082867243515041a73187317631753164318031403173106310) = box234_gram79_run32 :=
  run_from_eq (encodedSigns sides) 32 10 0x318686a5819563a4a574a893a95386726451a73187317631753165317590917065a8819573a463a47394a5747154a8939083a95391538053a1437082867243515041a73187317631753164318031403173106310 box234_gram79_run0_eq (box234_gram79_run32_eq)

def box234_gram79 : Tree 12 := .close 42 0x318686a5819563a4a574a893a95386726451a73187317631753165317590917065a8819573a463a47394a5747154a8939083a95391538053a1437082867243515041a73187317631753164318031403173106310
private theorem box234_gram79_checked : box234_gram79.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram78_left = true :=
  Tree.checkToFrom_close_eq box234_gram79_run (by decide +kernel)

private def box234_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram78_right.bind (run (encodedSigns sides) 32 0x318531a4816386726381534187317631731043a6a186819573a463a4715491a3a893a953a1437082867263818731763175316431731043a6a186819573a463a4a574715491738053708286725041a7318731763175316431403143a6819573a463a473949153a1434351643180316310))).map Grid.toRows)
private def box234_gram80_run0 : Option (Grid 12) := box234_gram80_run0Rows.map Grid.ofRows
private theorem box234_gram80_run0_eq : (box234_gram78_right.bind (run (encodedSigns sides) 32 0x318531a4816386726381534187317631731043a6a186819573a463a4715491a3a893a953a1437082867263818731763175316431731043a6a186819573a463a4a574715491738053708286725041a7318731763175316431403143a6819573a463a473949153a1434351643180316310)) = box234_gram80_run0 := by decide +kernel

private def box234_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram80_run0.bind (run (encodedSigns sides) 24 0x318531a4816386726381534187317631731043a6a186819573a463a4715491a3a893a953a14370828672638187317631))).map Grid.toRows)
private def box234_gram80_run32 : Option (Grid 12) := box234_gram80_run32Rows.map Grid.ofRows
private theorem box234_gram80_run32_eq : (box234_gram80_run0.bind (run (encodedSigns sides) 24 0x318531a4816386726381534187317631731043a6a186819573a463a4715491a3a893a953a14370828672638187317631)) = box234_gram80_run32 := by decide +kernel

private theorem box234_gram80_run : box234_gram78_right.bind (run (encodedSigns sides) 56 0x318531a4816386726381534187317631731043a6a186819573a463a4715491a3a893a953a1437082867263818731763175316431731043a6a186819573a463a4a574715491738053708286725041a7318731763175316431403143a6819573a463a473949153a1434351643180316310) = box234_gram80_run32 :=
  run_from_eq (encodedSigns sides) 32 24 0x318531a4816386726381534187317631731043a6a186819573a463a4715491a3a893a953a1437082867263818731763175316431731043a6a186819573a463a4a574715491738053708286725041a7318731763175316431403143a6819573a463a473949153a1434351643180316310 box234_gram80_run0_eq (box234_gram80_run32_eq)

def box234_gram80 : Tree 12 := .close 56 0x318531a4816386726381534187317631731043a6a186819573a463a4715491a3a893a953a1437082867263818731763175316431731043a6a186819573a463a4a574715491738053708286725041a7318731763175316431403143a6819573a463a473949153a1434351643180316310
private theorem box234_gram80_checked : box234_gram80.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram78_right = true :=
  Tree.checkToFrom_close_eq box234_gram80_run (by decide +kernel)

def box234_gram78 : Tree 12 := .split 49 0xa186a574a8938793a953a1536381a731a18681957394a574a1539451a7319170a574a15370826081a7318731a18681957394a57471549451a731753191707394715470829451873175317590a186819573a4a8939083a9539853a153915380534351 1 3 (60618606166611) box234_gram79 box234_gram80
private theorem box234_gram78_checked : box234_gram78.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram77_left = true :=
  Tree.checkToFrom_split_eq box234_gram78_run box234_gram78_left_eq box234_gram78_right_eq box234_gram79_checked box234_gram80_checked

private def box234_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram77_right.bind (run (encodedSigns sides) 32 0x876287a186a1a186819591a3a8938793a953a15386728731763163a5a5747154a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053735143517531))).map Grid.toRows)
private def box234_gram81_run0 : Option (Grid 12) := box234_gram81_run0Rows.map Grid.ofRows
private theorem box234_gram81_run0_eq : (box234_gram77_right.bind (run (encodedSigns sides) 32 0x876287a186a1a186819591a3a8938793a953a15386728731763163a5a5747154a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053735143517531)) = box234_gram81_run0 := by decide +kernel

private def box234_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram81_run0.bind (run (encodedSigns sides) 9 0x876287a186a1a186819591a3a8938793a953))).map Grid.toRows)
private def box234_gram81_run32 : Option (Grid 12) := box234_gram81_run32Rows.map Grid.ofRows
private theorem box234_gram81_run32_eq : (box234_gram81_run0.bind (run (encodedSigns sides) 9 0x876287a186a1a186819591a3a8938793a953)) = box234_gram81_run32 := by decide +kernel

private theorem box234_gram81_run : box234_gram77_right.bind (run (encodedSigns sides) 41 0x876287a186a1a186819591a3a8938793a953a15386728731763163a5a5747154a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053735143517531) = box234_gram81_run32 :=
  run_from_eq (encodedSigns sides) 32 9 0x876287a186a1a186819591a3a8938793a953a15386728731763163a5a5747154a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053735143517531 box234_gram81_run0_eq (box234_gram81_run32_eq)

def box234_gram81 : Tree 12 := .close 41 0x876287a186a1a186819591a3a8938793a953a15386728731763163a5a5747154a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053735143517531
private theorem box234_gram81_checked : box234_gram81.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram77_right = true :=
  Tree.checkToFrom_close_eq box234_gram81_run (by decide +kernel)

def box234_gram77 : Tree 12 := .split 11 0xa731a95071549083a0538053504175314031a1434351 3 5 (-81911423930658) box234_gram78 box234_gram81
private theorem box234_gram77_checked : box234_gram77.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram75_right = true :=
  Tree.checkToFrom_split_eq box234_gram77_run box234_gram77_left_eq box234_gram77_right_eq box234_gram78_checked box234_gram81_checked

def box234_gram75 : Tree 12 := .split 19 0x819571549183638175317590908380538195809571549183a053504175314031739498534351 1 3 (50111740818977) box234_gram76 box234_gram77
theorem box234_gram75_checked : box234_gram75.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram59_right = true :=
  Tree.checkToFrom_split_eq box234_gram75_run box234_gram75_left_eq box234_gram75_right_eq box234_gram76_checked box234_gram77_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
