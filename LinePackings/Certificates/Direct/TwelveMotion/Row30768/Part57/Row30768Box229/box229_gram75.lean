module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box229.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box229.Bounds

/-! # Motion replay on coherence interval 229
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box229_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram59_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351))).map Grid.toRows)
private def box229_gram75_run0 : Option (Grid 12) := box229_gram75_run0Rows.map Grid.ofRows
private theorem box229_gram75_run0_eq : (box229_gram59_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351)) = box229_gram75_run0 := by decide +kernel

private theorem box229_gram75_run : box229_gram59_right.bind (run (encodedSigns sides) 17 0x7154638175908195918390838053819580959183a053504175314031739498534351) = box229_gram75_run0 :=
  box229_gram75_run0_eq

private def box229_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram75_run0 0 0 1 3 (49854582949378) false).map Grid.toRows)
private def box229_gram75_left : Option (Grid 12) := box229_gram75_leftRows.map Grid.ofRows
private theorem box229_gram75_left_eq : splitChild? (encodedSigns sides) box229_gram75_run0 0 0 1 3 (49854582949378) false = box229_gram75_left := by decide +kernel

private def box229_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram75_run0 0 0 1 3 (49854582949378) true).map Grid.toRows)
private def box229_gram75_right : Option (Grid 12) := box229_gram75_rightRows.map Grid.ofRows
private theorem box229_gram75_right_eq : splitChild? (encodedSigns sides) box229_gram75_run0 0 0 1 3 (49854582949378) true = box229_gram75_right := by decide +kernel

private def box229_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a58195a574715487939153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box229_gram76_run0 : Option (Grid 12) := box229_gram76_run0Rows.map Grid.ofRows
private theorem box229_gram76_run0_eq : (box229_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a58195a574715487939153a7437082638173514351a7318731753165318031a13073104310)) = box229_gram76_run0 := by decide +kernel

private theorem box229_gram76_run : box229_gram75_left.bind (run (encodedSigns sides) 25 0x87628731863176313170731063a58195a574715487939153a7437082638173514351a7318731753165318031a13073104310) = box229_gram76_run0 :=
  box229_gram76_run0_eq

def box229_gram76 : Tree 12 := .close 25 0x87628731863176313170731063a58195a574715487939153a7437082638173514351a7318731753165318031a13073104310
private theorem box229_gram76_checked : box229_gram76.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram75_left = true :=
  Tree.checkToFrom_close_eq box229_gram76_run (by decide +kernel)

private def box229_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram75_right.bind (run (encodedSigns sides) 17 0x43a66310715460817590a9509083a053805363815041753140318195739491534351))).map Grid.toRows)
private def box229_gram77_run0 : Option (Grid 12) := box229_gram77_run0Rows.map Grid.ofRows
private theorem box229_gram77_run0_eq : (box229_gram75_right.bind (run (encodedSigns sides) 17 0x43a66310715460817590a9509083a053805363815041753140318195739491534351)) = box229_gram77_run0 := by decide +kernel

private theorem box229_gram77_run : box229_gram75_right.bind (run (encodedSigns sides) 17 0x43a66310715460817590a9509083a053805363815041753140318195739491534351) = box229_gram77_run0 :=
  box229_gram77_run0_eq

private def box229_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram77_run0 0 0 3 5 (-81865554885515) false).map Grid.toRows)
private def box229_gram77_left : Option (Grid 12) := box229_gram77_leftRows.map Grid.ofRows
private theorem box229_gram77_left_eq : splitChild? (encodedSigns sides) box229_gram77_run0 0 0 3 5 (-81865554885515) false = box229_gram77_left := by decide +kernel

private def box229_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram77_run0 0 0 3 5 (-81865554885515) true).map Grid.toRows)
private def box229_gram77_right : Option (Grid 12) := box229_gram77_rightRows.map Grid.ofRows
private theorem box229_gram77_right_eq : splitChild? (encodedSigns sides) box229_gram77_run0 0 0 3 5 (-81865554885515) true = box229_gram77_right := by decide +kernel

private def box229_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram77_left.bind (run (encodedSigns sides) 32 0x7154a15370826381608187317531a18681957394a5747154a8939451a73175319170a953a1537082a5747154a731873175317590a186819573a4a893a7939083a9539853a15391538053a1434351))).map Grid.toRows)
private def box229_gram78_run0 : Option (Grid 12) := box229_gram78_run0Rows.map Grid.ofRows
private theorem box229_gram78_run0_eq : (box229_gram77_left.bind (run (encodedSigns sides) 32 0x7154a15370826381608187317531a18681957394a5747154a8939451a73175319170a953a1537082a5747154a731873175317590a186819573a4a893a7939083a9539853a15391538053a1434351)) = box229_gram78_run0 := by decide +kernel

private def box229_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram78_run0.bind (run (encodedSigns sides) 7 0x7154a15370826381608187317531))).map Grid.toRows)
private def box229_gram78_run32 : Option (Grid 12) := box229_gram78_run32Rows.map Grid.ofRows
private theorem box229_gram78_run32_eq : (box229_gram78_run0.bind (run (encodedSigns sides) 7 0x7154a15370826381608187317531)) = box229_gram78_run32 := by decide +kernel

private theorem box229_gram78_run : box229_gram77_left.bind (run (encodedSigns sides) 39 0x7154a15370826381608187317531a18681957394a5747154a8939451a73175319170a953a1537082a5747154a731873175317590a186819573a4a893a7939083a9539853a15391538053a1434351) = box229_gram78_run32 :=
  run_from_eq (encodedSigns sides) 32 7 0x7154a15370826381608187317531a18681957394a5747154a8939451a73175319170a953a1537082a5747154a731873175317590a186819573a4a893a7939083a9539853a15391538053a1434351 box229_gram78_run0_eq (box229_gram78_run32_eq)

private def box229_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram78_run32 0 0 1 3 (60400411741363) false).map Grid.toRows)
private def box229_gram78_left : Option (Grid 12) := box229_gram78_leftRows.map Grid.ofRows
private theorem box229_gram78_left_eq : splitChild? (encodedSigns sides) box229_gram78_run32 0 0 1 3 (60400411741363) false = box229_gram78_left := by decide +kernel

private def box229_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box229_gram78_run32 0 0 1 3 (60400411741363) true).map Grid.toRows)
private def box229_gram78_right : Option (Grid 12) := box229_gram78_rightRows.map Grid.ofRows
private theorem box229_gram78_right_eq : splitChild? (encodedSigns sides) box229_gram78_run32 0 0 1 3 (60400411741363) true = box229_gram78_right := by decide +kernel

private def box229_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram78_left.bind (run (encodedSigns sides) 30 0x318686a5819563a4a57491a3a893a953a153867263816451a73187317631653165a873a463a47394a574715486724351a73187317631753164317310))).map Grid.toRows)
private def box229_gram79_run0 : Option (Grid 12) := box229_gram79_run0Rows.map Grid.ofRows
private theorem box229_gram79_run0_eq : (box229_gram78_left.bind (run (encodedSigns sides) 30 0x318686a5819563a4a57491a3a893a953a153867263816451a73187317631653165a873a463a47394a574715486724351a73187317631753164317310)) = box229_gram79_run0 := by decide +kernel

private theorem box229_gram79_run : box229_gram78_left.bind (run (encodedSigns sides) 30 0x318686a5819563a4a57491a3a893a953a153867263816451a73187317631653165a873a463a47394a574715486724351a73187317631753164317310) = box229_gram79_run0 :=
  box229_gram79_run0_eq

def box229_gram79 : Tree 12 := .close 30 0x318686a5819563a4a57491a3a893a953a153867263816451a73187317631653165a873a463a47394a574715486724351a73187317631753164317310
private theorem box229_gram79_checked : box229_gram79.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram78_left = true :=
  Tree.checkToFrom_close_eq box229_gram79_run (by decide +kernel)

private def box229_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram78_right.bind (run (encodedSigns sides) 32 0x8653867263815341873176316531731076ba43a65386819573a463a4715491a387936583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154a8939173a9538053708286725041a73187317631753164314031759043a6819573a463a47394a574715490839153a14394514351a73175316431803191706310))).map Grid.toRows)
private def box229_gram80_run0 : Option (Grid 12) := box229_gram80_run0Rows.map Grid.ofRows
private theorem box229_gram80_run0_eq : (box229_gram78_right.bind (run (encodedSigns sides) 32 0x8653867263815341873176316531731076ba43a65386819573a463a4715491a387936583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154a8939173a9538053708286725041a73187317631753164314031759043a6819573a463a47394a574715490839153a14394514351a73175316431803191706310)) = box229_gram80_run0 := by decide +kernel

private def box229_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram80_run0.bind (run (encodedSigns sides) 32 0x8653867263815341873176316531731076ba43a65386819573a463a4715491a387936583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154))).map Grid.toRows)
private def box229_gram80_run32 : Option (Grid 12) := box229_gram80_run32Rows.map Grid.ofRows
private theorem box229_gram80_run32_eq : (box229_gram80_run0.bind (run (encodedSigns sides) 32 0x8653867263815341873176316531731076ba43a65386819573a463a4715491a387936583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154)) = box229_gram80_run32 := by decide +kernel

private def box229_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram80_run32.bind (run (encodedSigns sides) 6 0x865386726381534187317631))).map Grid.toRows)
private def box229_gram80_run64 : Option (Grid 12) := box229_gram80_run64Rows.map Grid.ofRows
private theorem box229_gram80_run64_eq : (box229_gram80_run32.bind (run (encodedSigns sides) 6 0x865386726381534187317631)) = box229_gram80_run64 := by decide +kernel

private theorem box229_gram80_run : box229_gram78_right.bind (run (encodedSigns sides) 70 0x8653867263815341873176316531731076ba43a65386819573a463a4715491a387936583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154a8939173a9538053708286725041a73187317631753164314031759043a6819573a463a47394a574715490839153a14394514351a73175316431803191706310) = box229_gram80_run64 :=
  run_from_eq (encodedSigns sides) 32 38 0x8653867263815341873176316531731076ba43a65386819573a463a4715491a387936583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154a8939173a9538053708286725041a73187317631753164314031759043a6819573a463a47394a574715490839153a14394514351a73175316431803191706310 box229_gram80_run0_eq (run_from_eq (encodedSigns sides) 32 6 0x8653867263815341873176316531731076ba43a65386819573a463a4715491a387936583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154 box229_gram80_run32_eq (box229_gram80_run64_eq))

def box229_gram80 : Tree 12 := .close 70 0x8653867263815341873176316531731076ba43a65386819573a463a4715491a387936583a953a643a14370828672638164518731763175316531731065a843a6a186819573a463a4a5747154a8939173a9538053708286725041a73187317631753164314031759043a6819573a463a47394a574715490839153a14394514351a73175316431803191706310
private theorem box229_gram80_checked : box229_gram80.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram78_right = true :=
  Tree.checkToFrom_close_eq box229_gram80_run (by decide +kernel)

def box229_gram78 : Tree 12 := .split 39 0x7154a15370826381608187317531a18681957394a5747154a8939451a73175319170a953a1537082a5747154a731873175317590a186819573a4a893a7939083a9539853a15391538053a1434351 1 3 (60400411741363) box229_gram79 box229_gram80
private theorem box229_gram78_checked : box229_gram78.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram77_left = true :=
  Tree.checkToFrom_split_eq box229_gram78_run box229_gram78_left_eq box229_gram78_right_eq box229_gram79_checked box229_gram80_checked

private def box229_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram77_right.bind (run (encodedSigns sides) 32 0x83b9b8a9b3a9a9b6b8a686a5a6859685a865a574b893a893a9539653867287a17631753165317590b3a965a8a18663a58195a985a5747154a89390839173a953a153805386725041a731873176317531653140317590631063a560a5819573a47394a5747154a7939083a9539853a15391538053a143435175316531))).map Grid.toRows)
private def box229_gram81_run0 : Option (Grid 12) := box229_gram81_run0Rows.map Grid.ofRows
private theorem box229_gram81_run0_eq : (box229_gram77_right.bind (run (encodedSigns sides) 32 0x83b9b8a9b3a9a9b6b8a686a5a6859685a865a574b893a893a9539653867287a17631753165317590b3a965a8a18663a58195a985a5747154a89390839173a953a153805386725041a731873176317531653140317590631063a560a5819573a47394a5747154a7939083a9539853a15391538053a143435175316531)) = box229_gram81_run0 := by decide +kernel

private def box229_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram81_run0.bind (run (encodedSigns sides) 30 0x83b9b8a9b3a9a9b6b8a686a5a6859685a865a574b893a893a9539653867287a17631753165317590b3a965a8a18663a58195a985a5747154a8939083))).map Grid.toRows)
private def box229_gram81_run32 : Option (Grid 12) := box229_gram81_run32Rows.map Grid.ofRows
private theorem box229_gram81_run32_eq : (box229_gram81_run0.bind (run (encodedSigns sides) 30 0x83b9b8a9b3a9a9b6b8a686a5a6859685a865a574b893a893a9539653867287a17631753165317590b3a965a8a18663a58195a985a5747154a8939083)) = box229_gram81_run32 := by decide +kernel

private theorem box229_gram81_run : box229_gram77_right.bind (run (encodedSigns sides) 62 0x83b9b8a9b3a9a9b6b8a686a5a6859685a865a574b893a893a9539653867287a17631753165317590b3a965a8a18663a58195a985a5747154a89390839173a953a153805386725041a731873176317531653140317590631063a560a5819573a47394a5747154a7939083a9539853a15391538053a143435175316531) = box229_gram81_run32 :=
  run_from_eq (encodedSigns sides) 32 30 0x83b9b8a9b3a9a9b6b8a686a5a6859685a865a574b893a893a9539653867287a17631753165317590b3a965a8a18663a58195a985a5747154a89390839173a953a153805386725041a731873176317531653140317590631063a560a5819573a47394a5747154a7939083a9539853a15391538053a143435175316531 box229_gram81_run0_eq (box229_gram81_run32_eq)

def box229_gram81 : Tree 12 := .close 62 0x83b9b8a9b3a9a9b6b8a686a5a6859685a865a574b893a893a9539653867287a17631753165317590b3a965a8a18663a58195a985a5747154a89390839173a953a153805386725041a731873176317531653140317590631063a560a5819573a47394a5747154a7939083a9539853a15391538053a143435175316531
private theorem box229_gram81_checked : box229_gram81.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram77_right = true :=
  Tree.checkToFrom_close_eq box229_gram81_run (by decide +kernel)

def box229_gram77 : Tree 12 := .split 17 0x43a66310715460817590a9509083a053805363815041753140318195739491534351 3 5 (-81865554885515) box229_gram78 box229_gram81
private theorem box229_gram77_checked : box229_gram77.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram75_right = true :=
  Tree.checkToFrom_split_eq box229_gram77_run box229_gram77_left_eq box229_gram77_right_eq box229_gram78_checked box229_gram81_checked

def box229_gram75 : Tree 12 := .split 17 0x7154638175908195918390838053819580959183a053504175314031739498534351 1 3 (49854582949378) box229_gram76 box229_gram77
theorem box229_gram75_checked : box229_gram75.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram59_right = true :=
  Tree.checkToFrom_split_eq box229_gram75_run box229_gram75_left_eq box229_gram75_right_eq box229_gram76_checked box229_gram77_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
