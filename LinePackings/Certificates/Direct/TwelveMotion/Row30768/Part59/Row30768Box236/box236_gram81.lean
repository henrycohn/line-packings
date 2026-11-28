module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box236.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box236.Bounds

/-! # Motion replay on coherence interval 236
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box236_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram63_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351))).map Grid.toRows)
private def box236_gram81_run0 : Option (Grid 12) := box236_gram81_run0Rows.map Grid.ofRows
private theorem box236_gram81_run0_eq : (box236_gram63_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351)) = box236_gram81_run0 := by decide +kernel

private theorem box236_gram81_run : box236_gram63_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351) = box236_gram81_run0 :=
  box236_gram81_run0_eq

private def box236_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram81_run0 0 0 1 3 (50214601498905) false).map Grid.toRows)
private def box236_gram81_left : Option (Grid 12) := box236_gram81_leftRows.map Grid.ofRows
private theorem box236_gram81_left_eq : splitChild? (encodedSigns sides) box236_gram81_run0 0 0 1 3 (50214601498905) false = box236_gram81_left := by decide +kernel

private def box236_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram81_run0 0 0 1 3 (50214601498905) true).map Grid.toRows)
private def box236_gram81_right : Option (Grid 12) := box236_gram81_rightRows.map Grid.ofRows
private theorem box236_gram81_right_eq : splitChild? (encodedSigns sides) box236_gram81_run0 0 0 1 3 (50214601498905) true = box236_gram81_right := by decide +kernel

private def box236_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram81_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310))).map Grid.toRows)
private def box236_gram82_run0 : Option (Grid 12) := box236_gram82_run0Rows.map Grid.ofRows
private theorem box236_gram82_run0_eq : (box236_gram81_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310)) = box236_gram82_run0 := by decide +kernel

private theorem box236_gram82_run : box236_gram81_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310) = box236_gram82_run0 :=
  box236_gram82_run0_eq

def box236_gram82 : Tree 12 := .close 25 0x87628731863176313170731063a581957394a574715487939153a7437082638173514351a731873175316531a13073104310
private theorem box236_gram82_checked : box236_gram82.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram81_left = true :=
  Tree.checkToFrom_close_eq box236_gram82_run (by decide +kernel)

private def box236_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram81_right.bind (run (encodedSigns sides) 8 0xa9509083a05380535041403173944351))).map Grid.toRows)
private def box236_gram83_run0 : Option (Grid 12) := box236_gram83_run0Rows.map Grid.ofRows
private theorem box236_gram83_run0_eq : (box236_gram81_right.bind (run (encodedSigns sides) 8 0xa9509083a05380535041403173944351)) = box236_gram83_run0 := by decide +kernel

private theorem box236_gram83_run : box236_gram81_right.bind (run (encodedSigns sides) 8 0xa9509083a05380535041403173944351) = box236_gram83_run0 :=
  box236_gram83_run0_eq

private def box236_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram83_run0 0 0 3 5 (-81929676957038) false).map Grid.toRows)
private def box236_gram83_left : Option (Grid 12) := box236_gram83_leftRows.map Grid.ofRows
private theorem box236_gram83_left_eq : splitChild? (encodedSigns sides) box236_gram83_run0 0 0 3 5 (-81929676957038) false = box236_gram83_left := by decide +kernel

private def box236_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram83_run0 0 0 3 5 (-81929676957038) true).map Grid.toRows)
private def box236_gram83_right : Option (Grid 12) := box236_gram83_rightRows.map Grid.ofRows
private theorem box236_gram83_right_eq : splitChild? (encodedSigns sides) box236_gram83_run0 0 0 3 5 (-81929676957038) true = box236_gram83_right := by decide +kernel

private def box236_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram83_left.bind (run (encodedSigns sides) 32 0xa57487936381a731a18681957394a893a953a15394519170a57470826081a7318731a186a15381957394a57471549451a731753191707394715470829451873175317590a186819573a4a893a7939083a9539853a15391538053a1434351))).map Grid.toRows)
private def box236_gram84_run0 : Option (Grid 12) := box236_gram84_run0Rows.map Grid.ofRows
private theorem box236_gram84_run0_eq : (box236_gram83_left.bind (run (encodedSigns sides) 32 0xa57487936381a731a18681957394a893a953a15394519170a57470826081a7318731a186a15381957394a57471549451a731753191707394715470829451873175317590a186819573a4a893a7939083a9539853a15391538053a1434351)) = box236_gram84_run0 := by decide +kernel

private def box236_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram84_run0.bind (run (encodedSigns sides) 15 0xa57487936381a731a18681957394a893a953a15394519170a57470826081))).map Grid.toRows)
private def box236_gram84_run32 : Option (Grid 12) := box236_gram84_run32Rows.map Grid.ofRows
private theorem box236_gram84_run32_eq : (box236_gram84_run0.bind (run (encodedSigns sides) 15 0xa57487936381a731a18681957394a893a953a15394519170a57470826081)) = box236_gram84_run32 := by decide +kernel

private theorem box236_gram84_run : box236_gram83_left.bind (run (encodedSigns sides) 47 0xa57487936381a731a18681957394a893a953a15394519170a57470826081a7318731a186a15381957394a57471549451a731753191707394715470829451873175317590a186819573a4a893a7939083a9539853a15391538053a1434351) = box236_gram84_run32 :=
  run_from_eq (encodedSigns sides) 32 15 0xa57487936381a731a18681957394a893a953a15394519170a57470826081a7318731a186a15381957394a57471549451a731753191707394715470829451873175317590a186819573a4a893a7939083a9539853a15391538053a1434351 box236_gram84_run0_eq (box236_gram84_run32_eq)

private def box236_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram84_run32 0 0 1 3 (60705854914004) false).map Grid.toRows)
private def box236_gram84_left : Option (Grid 12) := box236_gram84_leftRows.map Grid.ofRows
private theorem box236_gram84_left_eq : splitChild? (encodedSigns sides) box236_gram84_run32 0 0 1 3 (60705854914004) false = box236_gram84_left := by decide +kernel

private def box236_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box236_gram84_run32 0 0 1 3 (60705854914004) true).map Grid.toRows)
private def box236_gram84_right : Option (Grid 12) := box236_gram84_rightRows.map Grid.ofRows
private theorem box236_gram84_right_eq : splitChild? (encodedSigns sides) box236_gram84_run32 0 0 1 3 (60705854914004) true = box236_gram84_right := by decide +kernel

private def box236_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram84_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a5747154a893a9539153a1437082867263814351a7318731763175316431803173106310))).map Grid.toRows)
private def box236_gram85_run0 : Option (Grid 12) := box236_gram85_run0Rows.map Grid.ofRows
private theorem box236_gram85_run0_eq : (box236_gram84_left.bind (run (encodedSigns sides) 32 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a5747154a893a9539153a1437082867263814351a7318731763175316431803173106310)) = box236_gram85_run0 := by decide +kernel

private def box236_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram85_run0.bind (run (encodedSigns sides) 6 0x318686a5819563a4a574a893))).map Grid.toRows)
private def box236_gram85_run32 : Option (Grid 12) := box236_gram85_run32Rows.map Grid.ofRows
private theorem box236_gram85_run32_eq : (box236_gram85_run0.bind (run (encodedSigns sides) 6 0x318686a5819563a4a574a893)) = box236_gram85_run32 := by decide +kernel

private theorem box236_gram85_run : box236_gram84_left.bind (run (encodedSigns sides) 38 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a5747154a893a9539153a1437082867263814351a7318731763175316431803173106310) = box236_gram85_run32 :=
  run_from_eq (encodedSigns sides) 32 6 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a5747154a893a9539153a1437082867263814351a7318731763175316431803173106310 box236_gram85_run0_eq (box236_gram85_run32_eq)

def box236_gram85 : Tree 12 := .close 38 0x318686a5819563a4a574a893a95386726451a7318731763175316531917065a8819573a463a47394a5747154a893a9539153a1437082867263814351a7318731763175316431803173106310
private theorem box236_gram85_checked : box236_gram85.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram84_left = true :=
  Tree.checkToFrom_close_eq box236_gram85_run (by decide +kernel)

private def box236_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram84_right.bind (run (encodedSigns sides) 32 0xa3b6b3a6b3a5a6856385b36563a4a5646583a863a643867263816451873176316531b590731065a843a68195b06573a463a4a574715491a3a893a953a1437082867263815041873176317531653164314031b570731065a843a6a1868195b06573a463a4b094a5747154a8939173a95380537082867294515041a7318731763175316531643140317590b57043a6819573a463a47394b094a57490839153a1434351a731643180316310))).map Grid.toRows)
private def box236_gram86_run0 : Option (Grid 12) := box236_gram86_run0Rows.map Grid.ofRows
private theorem box236_gram86_run0_eq : (box236_gram84_right.bind (run (encodedSigns sides) 32 0xa3b6b3a6b3a5a6856385b36563a4a5646583a863a643867263816451873176316531b590731065a843a68195b06573a463a4a574715491a3a893a953a1437082867263815041873176317531653164314031b570731065a843a6a1868195b06573a463a4b094a5747154a8939173a95380537082867294515041a7318731763175316531643140317590b57043a6819573a463a47394b094a57490839153a1434351a731643180316310)) = box236_gram86_run0 := by decide +kernel

private def box236_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram86_run0.bind (run (encodedSigns sides) 32 0xa3b6b3a6b3a5a6856385b36563a4a5646583a863a643867263816451873176316531b590731065a843a68195b06573a463a4a574715491a3a893a953a1437082867263815041873176317531653164314031b570731065a843a6a1868195b06573a463a4b094a5747154))).map Grid.toRows)
private def box236_gram86_run32 : Option (Grid 12) := box236_gram86_run32Rows.map Grid.ofRows
private theorem box236_gram86_run32_eq : (box236_gram86_run0.bind (run (encodedSigns sides) 32 0xa3b6b3a6b3a5a6856385b36563a4a5646583a863a643867263816451873176316531b590731065a843a68195b06573a463a4a574715491a3a893a953a1437082867263815041873176317531653164314031b570731065a843a6a1868195b06573a463a4b094a5747154)) = box236_gram86_run32 := by decide +kernel

private def box236_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram86_run32.bind (run (encodedSigns sides) 21 0xa3b6b3a6b3a5a6856385b36563a4a5646583a863a643867263816451873176316531b590731065a843a6))).map Grid.toRows)
private def box236_gram86_run64 : Option (Grid 12) := box236_gram86_run64Rows.map Grid.ofRows
private theorem box236_gram86_run64_eq : (box236_gram86_run32.bind (run (encodedSigns sides) 21 0xa3b6b3a6b3a5a6856385b36563a4a5646583a863a643867263816451873176316531b590731065a843a6)) = box236_gram86_run64 := by decide +kernel

private theorem box236_gram86_run : box236_gram84_right.bind (run (encodedSigns sides) 85 0xa3b6b3a6b3a5a6856385b36563a4a5646583a863a643867263816451873176316531b590731065a843a68195b06573a463a4a574715491a3a893a953a1437082867263815041873176317531653164314031b570731065a843a6a1868195b06573a463a4b094a5747154a8939173a95380537082867294515041a7318731763175316531643140317590b57043a6819573a463a47394b094a57490839153a1434351a731643180316310) = box236_gram86_run64 :=
  run_from_eq (encodedSigns sides) 32 53 0xa3b6b3a6b3a5a6856385b36563a4a5646583a863a643867263816451873176316531b590731065a843a68195b06573a463a4a574715491a3a893a953a1437082867263815041873176317531653164314031b570731065a843a6a1868195b06573a463a4b094a5747154a8939173a95380537082867294515041a7318731763175316531643140317590b57043a6819573a463a47394b094a57490839153a1434351a731643180316310 box236_gram86_run0_eq (run_from_eq (encodedSigns sides) 32 21 0xa3b6b3a6b3a5a6856385b36563a4a5646583a863a643867263816451873176316531b590731065a843a68195b06573a463a4a574715491a3a893a953a1437082867263815041873176317531653164314031b570731065a843a6a1868195b06573a463a4b094a5747154 box236_gram86_run32_eq (box236_gram86_run64_eq))

def box236_gram86 : Tree 12 := .close 85 0xa3b6b3a6b3a5a6856385b36563a4a5646583a863a643867263816451873176316531b590731065a843a68195b06573a463a4a574715491a3a893a953a1437082867263815041873176317531653164314031b570731065a843a6a1868195b06573a463a4b094a5747154a8939173a95380537082867294515041a7318731763175316531643140317590b57043a6819573a463a47394b094a57490839153a1434351a731643180316310
private theorem box236_gram86_checked : box236_gram86.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram84_right = true :=
  Tree.checkToFrom_close_eq box236_gram86_run (by decide +kernel)

def box236_gram84 : Tree 12 := .split 47 0xa57487936381a731a18681957394a893a953a15394519170a57470826081a7318731a186a15381957394a57471549451a731753191707394715470829451873175317590a186819573a4a893a7939083a9539853a15391538053a1434351 1 3 (60705854914004) box236_gram85 box236_gram86
private theorem box236_gram84_checked : box236_gram84.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram83_left = true :=
  Tree.checkToFrom_split_eq box236_gram84_run box236_gram84_left_eq box236_gram84_right_eq box236_gram85_checked box236_gram86_checked

private def box236_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram83_right.bind (run (encodedSigns sides) 32 0x876287a186a17631a18686a563a5819591a3a8938793a953a153867287317631653163a5a5747154a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053a14343517531))).map Grid.toRows)
private def box236_gram87_run0 : Option (Grid 12) := box236_gram87_run0Rows.map Grid.ofRows
private theorem box236_gram87_run0_eq : (box236_gram83_right.bind (run (encodedSigns sides) 32 0x876287a186a17631a18686a563a5819591a3a8938793a953a153867287317631653163a5a5747154a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053a14343517531)) = box236_gram87_run0 := by decide +kernel

private def box236_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram87_run0.bind (run (encodedSigns sides) 13 0x876287a186a17631a18686a563a5819591a3a8938793a953a153))).map Grid.toRows)
private def box236_gram87_run32 : Option (Grid 12) := box236_gram87_run32Rows.map Grid.ofRows
private theorem box236_gram87_run32_eq : (box236_gram87_run0.bind (run (encodedSigns sides) 13 0x876287a186a17631a18686a563a5819591a3a8938793a953a153)) = box236_gram87_run32 := by decide +kernel

private theorem box236_gram87_run : box236_gram83_right.bind (run (encodedSigns sides) 45 0x876287a186a17631a18686a563a5819591a3a8938793a953a153867287317631653163a5a5747154a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053a14343517531) = box236_gram87_run32 :=
  run_from_eq (encodedSigns sides) 32 13 0x876287a186a17631a18686a563a5819591a3a8938793a953a153867287317631653163a5a5747154a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053a14343517531 box236_gram87_run0_eq (box236_gram87_run32_eq)

def box236_gram87 : Tree 12 := .close 45 0x876287a186a17631a18686a563a5819591a3a8938793a953a153867287317631653163a5a5747154a7317531653175906310a18660a5819573a463a47394a5747154a893a7939083a9539853a1539153a0538053a14343517531
private theorem box236_gram87_checked : box236_gram87.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram83_right = true :=
  Tree.checkToFrom_close_eq box236_gram87_run (by decide +kernel)

def box236_gram83 : Tree 12 := .split 8 0xa9509083a05380535041403173944351 3 5 (-81929676957038) box236_gram84 box236_gram87
private theorem box236_gram83_checked : box236_gram83.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram81_right = true :=
  Tree.checkToFrom_split_eq box236_gram83_run box236_gram83_left_eq box236_gram83_right_eq box236_gram84_checked box236_gram87_checked

def box236_gram81 : Tree 12 := .split 17 0x7154638175908195918390838053819580959183a053504175314031739498534351 1 3 (50214601498905) box236_gram82 box236_gram83
theorem box236_gram81_checked : box236_gram81.checkToFrom (encodedSigns sides) (finish box236Bounds) box236_gram63_right = true :=
  Tree.checkToFrom_split_eq box236_gram81_run box236_gram81_left_eq box236_gram81_right_eq box236_gram82_checked box236_gram83_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
