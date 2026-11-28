module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11982_9_start : Option (Grid 12) := box11982_9_startRows.map Grid.ofRows
private theorem box11982_9_start_eq : (some (angleStart row11982Pattern row11982Cuts (207112806300908, 207482242207841))) = box11982_9_start := by decide +kernel

private def box11982_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_start.bind (run row11982Orientation.signs 24 0x327692b5b2637063b37260727632703260322130b276327676323276b2637063607276323276763232767632613053a8))).map Grid.toRows)
private def box11982_9_gram0_run0 : Option (Grid 12) := box11982_9_gram0_run0Rows.map Grid.ofRows
private theorem box11982_9_gram0_run0_eq : (box11982_9_start.bind (run row11982Orientation.signs 24 0x327692b5b2637063b37260727632703260322130b276327676323276b2637063607276323276763232767632613053a8)) = box11982_9_gram0_run0 := by decide +kernel

private theorem box11982_9_gram0_run : box11982_9_start.bind (run row11982Orientation.signs 24 0x327692b5b2637063b37260727632703260322130b276327676323276b2637063607276323276763232767632613053a8) = box11982_9_gram0_run0 :=
  box11982_9_gram0_run0_eq

private def box11982_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram0_run0 0 0 0 5 (110714073349542) false).map Grid.toRows)
private def box11982_9_gram0_left : Option (Grid 12) := box11982_9_gram0_leftRows.map Grid.ofRows
private theorem box11982_9_gram0_left_eq : splitChild? row11982Orientation.signs box11982_9_gram0_run0 0 0 0 5 (110714073349542) false = box11982_9_gram0_left := by decide +kernel

private def box11982_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram0_run0 0 0 0 5 (110714073349542) true).map Grid.toRows)
private def box11982_9_gram0_right : Option (Grid 12) := box11982_9_gram0_rightRows.map Grid.ofRows
private theorem box11982_9_gram0_right_eq : splitChild? row11982Orientation.signs box11982_9_gram0_run0 0 0 0 5 (110714073349542) true = box11982_9_gram0_right := by decide +kernel

private theorem box11982_9_gram1_run : box11982_9_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram0_left

private def box11982_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram0_left 0 0 3 5 (-130003205782059) false).map Grid.toRows)
private def box11982_9_gram1_left : Option (Grid 12) := box11982_9_gram1_leftRows.map Grid.ofRows
private theorem box11982_9_gram1_left_eq : splitChild? row11982Orientation.signs box11982_9_gram0_left 0 0 3 5 (-130003205782059) false = box11982_9_gram1_left := by decide +kernel

private def box11982_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram0_left 0 0 3 5 (-130003205782059) true).map Grid.toRows)
private def box11982_9_gram1_right : Option (Grid 12) := box11982_9_gram1_rightRows.map Grid.ofRows
private theorem box11982_9_gram1_right_eq : splitChild? row11982Orientation.signs box11982_9_gram0_left 0 0 3 5 (-130003205782059) true = box11982_9_gram1_right := by decide +kernel

private theorem box11982_9_gram2_run : box11982_9_gram1_left.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram1_left :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram1_left

private def box11982_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram1_left 0 0 0 5 (67015740105728) false).map Grid.toRows)
private def box11982_9_gram2_left : Option (Grid 12) := box11982_9_gram2_leftRows.map Grid.ofRows
private theorem box11982_9_gram2_left_eq : splitChild? row11982Orientation.signs box11982_9_gram1_left 0 0 0 5 (67015740105728) false = box11982_9_gram2_left := by decide +kernel

private def box11982_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram1_left 0 0 0 5 (67015740105728) true).map Grid.toRows)
private def box11982_9_gram2_right : Option (Grid 12) := box11982_9_gram2_rightRows.map Grid.ofRows
private theorem box11982_9_gram2_right_eq : splitChild? row11982Orientation.signs box11982_9_gram1_left 0 0 0 5 (67015740105728) true = box11982_9_gram2_right := by decide +kernel

private theorem box11982_9_gram3_run : box11982_9_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram2_left

private def box11982_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram2_left 0 0 3 5 (-168742723994950) false).map Grid.toRows)
private def box11982_9_gram3_left : Option (Grid 12) := box11982_9_gram3_leftRows.map Grid.ofRows
private theorem box11982_9_gram3_left_eq : splitChild? row11982Orientation.signs box11982_9_gram2_left 0 0 3 5 (-168742723994950) false = box11982_9_gram3_left := by decide +kernel

private def box11982_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram2_left 0 0 3 5 (-168742723994950) true).map Grid.toRows)
private def box11982_9_gram3_right : Option (Grid 12) := box11982_9_gram3_rightRows.map Grid.ofRows
private theorem box11982_9_gram3_right_eq : splitChild? row11982Orientation.signs box11982_9_gram2_left 0 0 3 5 (-168742723994950) true = box11982_9_gram3_right := by decide +kernel

private def box11982_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram3_left.bind (run row11982Orientation.signs 29 0x657272a5a2535310327551a4a183513250328150213072a532755183a25351328170325096b572a5a3757083508380738753a253705365323250))).map Grid.toRows)
private def box11982_9_gram4_run0 : Option (Grid 12) := box11982_9_gram4_run0Rows.map Grid.ofRows
private theorem box11982_9_gram4_run0_eq : (box11982_9_gram3_left.bind (run row11982Orientation.signs 29 0x657272a5a2535310327551a4a183513250328150213072a532755183a25351328170325096b572a5a3757083508380738753a253705365323250)) = box11982_9_gram4_run0 := by decide +kernel

private theorem box11982_9_gram4_run : box11982_9_gram3_left.bind (run row11982Orientation.signs 29 0x657272a5a2535310327551a4a183513250328150213072a532755183a25351328170325096b572a5a3757083508380738753a253705365323250) = box11982_9_gram4_run0 :=
  box11982_9_gram4_run0_eq

private def box11982_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram4_run0 0 0 3 5 (-186805538015561) false).map Grid.toRows)
private def box11982_9_gram4_left : Option (Grid 12) := box11982_9_gram4_leftRows.map Grid.ofRows
private theorem box11982_9_gram4_left_eq : splitChild? row11982Orientation.signs box11982_9_gram4_run0 0 0 3 5 (-186805538015561) false = box11982_9_gram4_left := by decide +kernel

private def box11982_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram4_run0 0 0 3 5 (-186805538015561) true).map Grid.toRows)
private def box11982_9_gram4_right : Option (Grid 12) := box11982_9_gram4_rightRows.map Grid.ofRows
private theorem box11982_9_gram4_right_eq : splitChild? row11982Orientation.signs box11982_9_gram4_run0 0 0 3 5 (-186805538015561) true = box11982_9_gram4_right := by decide +kernel

private def box11982_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram4_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_9_gram5_run0 : Option (Grid 12) := box11982_9_gram5_run0Rows.map Grid.ofRows
private theorem box11982_9_gram5_run0_eq : (box11982_9_gram4_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_9_gram5_run0 := by decide +kernel

private theorem box11982_9_gram5_run : box11982_9_gram4_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_9_gram5_run0 :=
  box11982_9_gram5_run0_eq

def box11982_9_gram5 : Tree 12 := .close 1 0x5130
private theorem box11982_9_gram5_checked : box11982_9_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box11982_9_gram5_run (by decide +kernel)

private def box11982_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram4_right.bind (run row11982Orientation.signs 29 0x9231932191502130928691a451a490a4a18382532153a05340a13250a9869085a875a3758275a075a15451837083508380738753a0537053a652))).map Grid.toRows)
private def box11982_9_gram6_run0 : Option (Grid 12) := box11982_9_gram6_run0Rows.map Grid.ofRows
private theorem box11982_9_gram6_run0_eq : (box11982_9_gram4_right.bind (run row11982Orientation.signs 29 0x9231932191502130928691a451a490a4a18382532153a05340a13250a9869085a875a3758275a075a15451837083508380738753a0537053a652)) = box11982_9_gram6_run0 := by decide +kernel

private theorem box11982_9_gram6_run : box11982_9_gram4_right.bind (run row11982Orientation.signs 29 0x9231932191502130928691a451a490a4a18382532153a05340a13250a9869085a875a3758275a075a15451837083508380738753a0537053a652) = box11982_9_gram6_run0 :=
  box11982_9_gram6_run0_eq

def box11982_9_gram6 : Tree 12 := .close 29 0x9231932191502130928691a451a490a4a18382532153a05340a13250a9869085a875a3758275a075a15451837083508380738753a0537053a652
private theorem box11982_9_gram6_checked : box11982_9_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram6_run (by decide +kernel)

def box11982_9_gram4 : Tree 12 := .split 29 0x657272a5a2535310327551a4a183513250328150213072a532755183a25351328170325096b572a5a3757083508380738753a253705365323250 3 5 (-186805538015561) box11982_9_gram5 box11982_9_gram6
private theorem box11982_9_gram4_checked : box11982_9_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram4_run box11982_9_gram4_left_eq box11982_9_gram4_right_eq box11982_9_gram5_checked box11982_9_gram6_checked

private theorem box11982_9_gram7_run : box11982_9_gram3_right.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram3_right :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram3_right

private def box11982_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram3_right 0 0 0 5 (45166573483821) false).map Grid.toRows)
private def box11982_9_gram7_left : Option (Grid 12) := box11982_9_gram7_leftRows.map Grid.ofRows
private theorem box11982_9_gram7_left_eq : splitChild? row11982Orientation.signs box11982_9_gram3_right 0 0 0 5 (45166573483821) false = box11982_9_gram7_left := by decide +kernel

private def box11982_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram3_right 0 0 0 5 (45166573483821) true).map Grid.toRows)
private def box11982_9_gram7_right : Option (Grid 12) := box11982_9_gram7_rightRows.map Grid.ofRows
private theorem box11982_9_gram7_right_eq : splitChild? row11982Orientation.signs box11982_9_gram3_right 0 0 0 5 (45166573483821) true = box11982_9_gram7_right := by decide +kernel

private theorem box11982_9_gram8_run : box11982_9_gram7_left.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram7_left :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram7_left

private def box11982_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram7_left 0 0 3 5 (-149372964888505) false).map Grid.toRows)
private def box11982_9_gram8_left : Option (Grid 12) := box11982_9_gram8_leftRows.map Grid.ofRows
private theorem box11982_9_gram8_left_eq : splitChild? row11982Orientation.signs box11982_9_gram7_left 0 0 3 5 (-149372964888505) false = box11982_9_gram8_left := by decide +kernel

private def box11982_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram7_left 0 0 3 5 (-149372964888505) true).map Grid.toRows)
private def box11982_9_gram8_right : Option (Grid 12) := box11982_9_gram8_rightRows.map Grid.ofRows
private theorem box11982_9_gram8_right_eq : splitChild? row11982Orientation.signs box11982_9_gram7_left 0 0 3 5 (-149372964888505) true = box11982_9_gram8_right := by decide +kernel

private def box11982_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram8_left.bind (run row11982Orientation.signs 25 0x617251a4a1838150215051a4a183815051a4a183a05381502130a875a3758275518382738173807387537632703232505130))).map Grid.toRows)
private def box11982_9_gram9_run0 : Option (Grid 12) := box11982_9_gram9_run0Rows.map Grid.ofRows
private theorem box11982_9_gram9_run0_eq : (box11982_9_gram8_left.bind (run row11982Orientation.signs 25 0x617251a4a1838150215051a4a183815051a4a183a05381502130a875a3758275518382738173807387537632703232505130)) = box11982_9_gram9_run0 := by decide +kernel

private theorem box11982_9_gram9_run : box11982_9_gram8_left.bind (run row11982Orientation.signs 25 0x617251a4a1838150215051a4a183815051a4a183a05381502130a875a3758275518382738173807387537632703232505130) = box11982_9_gram9_run0 :=
  box11982_9_gram9_run0_eq

private def box11982_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram9_run0 0 0 0 5 (34241990172867) false).map Grid.toRows)
private def box11982_9_gram9_left : Option (Grid 12) := box11982_9_gram9_leftRows.map Grid.ofRows
private theorem box11982_9_gram9_left_eq : splitChild? row11982Orientation.signs box11982_9_gram9_run0 0 0 0 5 (34241990172867) false = box11982_9_gram9_left := by decide +kernel

private def box11982_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram9_run0 0 0 0 5 (34241990172867) true).map Grid.toRows)
private def box11982_9_gram9_right : Option (Grid 12) := box11982_9_gram9_rightRows.map Grid.ofRows
private theorem box11982_9_gram9_right_eq : splitChild? row11982Orientation.signs box11982_9_gram9_run0 0 0 0 5 (34241990172867) true = box11982_9_gram9_right := by decide +kernel

private def box11982_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram9_left.bind (run row11982Orientation.signs 32 0x9164915464a354a3a6936493a673a9434392937296529152934242a192514251a9419231432154a0958097609350a25021305120321063a864986198928690856085a075a15484a3a6738073a632763265327032603265719651425190517051904182314031432154a042508150213051204310421032108073a2536172915271326132703240a16571215021303210928696b5a07591a451a4a154a183617265326132703270513250815021505120))).map Grid.toRows)
private def box11982_9_gram10_run0 : Option (Grid 12) := box11982_9_gram10_run0Rows.map Grid.ofRows
private theorem box11982_9_gram10_run0_eq : (box11982_9_gram9_left.bind (run row11982Orientation.signs 32 0x9164915464a354a3a6936493a673a9434392937296529152934242a192514251a9419231432154a0958097609350a25021305120321063a864986198928690856085a075a15484a3a6738073a632763265327032603265719651425190517051904182314031432154a042508150213051204310421032108073a2536172915271326132703240a16571215021303210928696b5a07591a451a4a154a183617265326132703270513250815021505120)) = box11982_9_gram10_run0 := by decide +kernel

private def box11982_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram10_run0.bind (run row11982Orientation.signs 32 0x9164915464a354a3a6936493a673a9434392937296529152934242a192514251a9419231432154a0958097609350a25021305120321063a864986198928690856085a075a15484a3a6738073a632763265327032603265719651425190517051904182314031432154a0425081502130))).map Grid.toRows)
private def box11982_9_gram10_run32 : Option (Grid 12) := box11982_9_gram10_run32Rows.map Grid.ofRows
private theorem box11982_9_gram10_run32_eq : (box11982_9_gram10_run0.bind (run row11982Orientation.signs 32 0x9164915464a354a3a6936493a673a9434392937296529152934242a192514251a9419231432154a0958097609350a25021305120321063a864986198928690856085a075a15484a3a6738073a632763265327032603265719651425190517051904182314031432154a0425081502130)) = box11982_9_gram10_run32 := by decide +kernel

private def box11982_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram10_run32.bind (run row11982Orientation.signs 24 0x9164915464a354a3a6936493a673a9434392937296529152934242a192514251a9419231432154a0958097609350a250))).map Grid.toRows)
private def box11982_9_gram10_run64 : Option (Grid 12) := box11982_9_gram10_run64Rows.map Grid.ofRows
private theorem box11982_9_gram10_run64_eq : (box11982_9_gram10_run32.bind (run row11982Orientation.signs 24 0x9164915464a354a3a6936493a673a9434392937296529152934242a192514251a9419231432154a0958097609350a250)) = box11982_9_gram10_run64 := by decide +kernel

private theorem box11982_9_gram10_run : box11982_9_gram9_left.bind (run row11982Orientation.signs 88 0x9164915464a354a3a6936493a673a9434392937296529152934242a192514251a9419231432154a0958097609350a25021305120321063a864986198928690856085a075a15484a3a6738073a632763265327032603265719651425190517051904182314031432154a042508150213051204310421032108073a2536172915271326132703240a16571215021303210928696b5a07591a451a4a154a183617265326132703270513250815021505120) = box11982_9_gram10_run64 :=
  run_from_eq row11982Orientation.signs 32 56 0x9164915464a354a3a6936493a673a9434392937296529152934242a192514251a9419231432154a0958097609350a25021305120321063a864986198928690856085a075a15484a3a6738073a632763265327032603265719651425190517051904182314031432154a042508150213051204310421032108073a2536172915271326132703240a16571215021303210928696b5a07591a451a4a154a183617265326132703270513250815021505120 box11982_9_gram10_run0_eq (run_from_eq row11982Orientation.signs 32 24 0x9164915464a354a3a6936493a673a9434392937296529152934242a192514251a9419231432154a0958097609350a25021305120321063a864986198928690856085a075a15484a3a6738073a632763265327032603265719651425190517051904182314031432154a0425081502130 box11982_9_gram10_run32_eq (box11982_9_gram10_run64_eq))

def box11982_9_gram10 : Tree 12 := .close 88 0x9164915464a354a3a6936493a673a9434392937296529152934242a192514251a9419231432154a0958097609350a25021305120321063a864986198928690856085a075a15484a3a6738073a632763265327032603265719651425190517051904182314031432154a042508150213051204310421032108073a2536172915271326132703240a16571215021303210928696b5a07591a451a4a154a183617265326132703270513250815021505120
private theorem box11982_9_gram10_checked : box11982_9_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box11982_9_gram10_run (by decide +kernel)

private def box11982_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram9_right.bind (run row11982Orientation.signs 32 0x932121309286219591a4a963a652923196509350a253657190519041321063a86172a6529152613240a121502130928696b59085a07591a451a4a154a183a673a253a053617276326532325081505130))).map Grid.toRows)
private def box11982_9_gram11_run0 : Option (Grid 12) := box11982_9_gram11_run0Rows.map Grid.ofRows
private theorem box11982_9_gram11_run0_eq : (box11982_9_gram9_right.bind (run row11982Orientation.signs 32 0x932121309286219591a4a963a652923196509350a253657190519041321063a86172a6529152613240a121502130928696b59085a07591a451a4a154a183a673a253a053617276326532325081505130)) = box11982_9_gram11_run0 := by decide +kernel

private def box11982_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram11_run0.bind (run row11982Orientation.signs 8 0x932121309286219591a4a963a6529231))).map Grid.toRows)
private def box11982_9_gram11_run32 : Option (Grid 12) := box11982_9_gram11_run32Rows.map Grid.ofRows
private theorem box11982_9_gram11_run32_eq : (box11982_9_gram11_run0.bind (run row11982Orientation.signs 8 0x932121309286219591a4a963a6529231)) = box11982_9_gram11_run32 := by decide +kernel

private theorem box11982_9_gram11_run : box11982_9_gram9_right.bind (run row11982Orientation.signs 40 0x932121309286219591a4a963a652923196509350a253657190519041321063a86172a6529152613240a121502130928696b59085a07591a451a4a154a183a673a253a053617276326532325081505130) = box11982_9_gram11_run32 :=
  run_from_eq row11982Orientation.signs 32 8 0x932121309286219591a4a963a652923196509350a253657190519041321063a86172a6529152613240a121502130928696b59085a07591a451a4a154a183a673a253a053617276326532325081505130 box11982_9_gram11_run0_eq (box11982_9_gram11_run32_eq)

def box11982_9_gram11 : Tree 12 := .close 40 0x932121309286219591a4a963a652923196509350a253657190519041321063a86172a6529152613240a121502130928696b59085a07591a451a4a154a183a673a253a053617276326532325081505130
private theorem box11982_9_gram11_checked : box11982_9_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram11_run (by decide +kernel)

def box11982_9_gram9 : Tree 12 := .split 25 0x617251a4a1838150215051a4a183815051a4a183a05381502130a875a3758275518382738173807387537632703232505130 0 5 (34241990172867) box11982_9_gram10 box11982_9_gram11
private theorem box11982_9_gram9_checked : box11982_9_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram9_run box11982_9_gram9_left_eq box11982_9_gram9_right_eq box11982_9_gram10_checked box11982_9_gram11_checked

private def box11982_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram8_right.bind (run row11982Orientation.signs 32 0xa194a183a95381535192937291529251923192868276937591a4a18397609650815060326571905190315120908591a4a18380739152763265326132703281502130512032102130321081756172215051309286518360728170968782767085a875a375937582738753))).map Grid.toRows)
private def box11982_9_gram12_run0 : Option (Grid 12) := box11982_9_gram12_run0Rows.map Grid.ofRows
private theorem box11982_9_gram12_run0_eq : (box11982_9_gram8_right.bind (run row11982Orientation.signs 32 0xa194a183a95381535192937291529251923192868276937591a4a18397609650815060326571905190315120908591a4a18380739152763265326132703281502130512032102130321081756172215051309286518360728170968782767085a875a375937582738753)) = box11982_9_gram12_run0 := by decide +kernel

private def box11982_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram12_run0.bind (run row11982Orientation.signs 21 0xa194a183a95381535192937291529251923192868276937591a4a1839760965081506032657190519031))).map Grid.toRows)
private def box11982_9_gram12_run32 : Option (Grid 12) := box11982_9_gram12_run32Rows.map Grid.ofRows
private theorem box11982_9_gram12_run32_eq : (box11982_9_gram12_run0.bind (run row11982Orientation.signs 21 0xa194a183a95381535192937291529251923192868276937591a4a1839760965081506032657190519031)) = box11982_9_gram12_run32 := by decide +kernel

private theorem box11982_9_gram12_run : box11982_9_gram8_right.bind (run row11982Orientation.signs 53 0xa194a183a95381535192937291529251923192868276937591a4a18397609650815060326571905190315120908591a4a18380739152763265326132703281502130512032102130321081756172215051309286518360728170968782767085a875a375937582738753) = box11982_9_gram12_run32 :=
  run_from_eq row11982Orientation.signs 32 21 0xa194a183a95381535192937291529251923192868276937591a4a18397609650815060326571905190315120908591a4a18380739152763265326132703281502130512032102130321081756172215051309286518360728170968782767085a875a375937582738753 box11982_9_gram12_run0_eq (box11982_9_gram12_run32_eq)

def box11982_9_gram12 : Tree 12 := .close 53 0xa194a183a95381535192937291529251923192868276937591a4a18397609650815060326571905190315120908591a4a18380739152763265326132703281502130512032102130321081756172215051309286518360728170968782767085a875a375937582738753
private theorem box11982_9_gram12_checked : box11982_9_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram12_run (by decide +kernel)

def box11982_9_gram8 : Tree 12 := .split 0 0x0 3 5 (-149372964888505) box11982_9_gram9 box11982_9_gram12
private theorem box11982_9_gram8_checked : box11982_9_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram8_run box11982_9_gram8_left_eq box11982_9_gram8_right_eq box11982_9_gram9_checked box11982_9_gram12_checked

private theorem box11982_9_gram13_run : box11982_9_gram7_right.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram7_right :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram7_right

private def box11982_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram7_right 0 0 3 5 (-149372964888505) false).map Grid.toRows)
private def box11982_9_gram13_left : Option (Grid 12) := box11982_9_gram13_leftRows.map Grid.ofRows
private theorem box11982_9_gram13_left_eq : splitChild? row11982Orientation.signs box11982_9_gram7_right 0 0 3 5 (-149372964888505) false = box11982_9_gram13_left := by decide +kernel

private def box11982_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram7_right 0 0 3 5 (-149372964888505) true).map Grid.toRows)
private def box11982_9_gram13_right : Option (Grid 12) := box11982_9_gram13_rightRows.map Grid.ofRows
private theorem box11982_9_gram13_right_eq : splitChild? row11982Orientation.signs box11982_9_gram7_right 0 0 3 5 (-149372964888505) true = box11982_9_gram13_right := by decide +kernel

private def box11982_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram13_left.bind (run row11982Orientation.signs 32 0x6194915464a354a3a6939152436192316450935063a864986198928684a3a6736452605254a1657196519051a9419041432184a061704350421063a861982153a6529152605240a1215042a591a451a4a154a183a2538130928696b5a875a37582758175a075518370838273817380738753a05370537632653232505130))).map Grid.toRows)
private def box11982_9_gram14_run0 : Option (Grid 12) := box11982_9_gram14_run0Rows.map Grid.ofRows
private theorem box11982_9_gram14_run0_eq : (box11982_9_gram13_left.bind (run row11982Orientation.signs 32 0x6194915464a354a3a6939152436192316450935063a864986198928684a3a6736452605254a1657196519051a9419041432184a061704350421063a861982153a6529152605240a1215042a591a451a4a154a183a2538130928696b5a875a37582758175a075518370838273817380738753a05370537632653232505130)) = box11982_9_gram14_run0 := by decide +kernel

private def box11982_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram14_run0.bind (run row11982Orientation.signs 31 0x6194915464a354a3a6939152436192316450935063a864986198928684a3a6736452605254a1657196519051a9419041432184a061704350421063a86198))).map Grid.toRows)
private def box11982_9_gram14_run32 : Option (Grid 12) := box11982_9_gram14_run32Rows.map Grid.ofRows
private theorem box11982_9_gram14_run32_eq : (box11982_9_gram14_run0.bind (run row11982Orientation.signs 31 0x6194915464a354a3a6939152436192316450935063a864986198928684a3a6736452605254a1657196519051a9419041432184a061704350421063a86198)) = box11982_9_gram14_run32 := by decide +kernel

private theorem box11982_9_gram14_run : box11982_9_gram13_left.bind (run row11982Orientation.signs 63 0x6194915464a354a3a6939152436192316450935063a864986198928684a3a6736452605254a1657196519051a9419041432184a061704350421063a861982153a6529152605240a1215042a591a451a4a154a183a2538130928696b5a875a37582758175a075518370838273817380738753a05370537632653232505130) = box11982_9_gram14_run32 :=
  run_from_eq row11982Orientation.signs 32 31 0x6194915464a354a3a6939152436192316450935063a864986198928684a3a6736452605254a1657196519051a9419041432184a061704350421063a861982153a6529152605240a1215042a591a451a4a154a183a2538130928696b5a875a37582758175a075518370838273817380738753a05370537632653232505130 box11982_9_gram14_run0_eq (box11982_9_gram14_run32_eq)

def box11982_9_gram14 : Tree 12 := .close 63 0x6194915464a354a3a6939152436192316450935063a864986198928684a3a6736452605254a1657196519051a9419041432184a061704350421063a861982153a6529152605240a1215042a591a451a4a154a183a2538130928696b5a875a37582758175a075518370838273817380738753a05370537632653232505130
private theorem box11982_9_gram14_checked : box11982_9_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box11982_9_gram14_run (by decide +kernel)

private def box11982_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram13_right.bind (run row11982Orientation.signs 9 0x5183817096877085a875a375937582738753))).map Grid.toRows)
private def box11982_9_gram15_run0 : Option (Grid 12) := box11982_9_gram15_run0Rows.map Grid.ofRows
private theorem box11982_9_gram15_run0_eq : (box11982_9_gram13_right.bind (run row11982Orientation.signs 9 0x5183817096877085a875a375937582738753)) = box11982_9_gram15_run0 := by decide +kernel

private theorem box11982_9_gram15_run : box11982_9_gram13_right.bind (run row11982Orientation.signs 9 0x5183817096877085a875a375937582738753) = box11982_9_gram15_run0 :=
  box11982_9_gram15_run0_eq

private def box11982_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram15_run0 0 0 0 5 (56091156794774) false).map Grid.toRows)
private def box11982_9_gram15_left : Option (Grid 12) := box11982_9_gram15_leftRows.map Grid.ofRows
private theorem box11982_9_gram15_left_eq : splitChild? row11982Orientation.signs box11982_9_gram15_run0 0 0 0 5 (56091156794774) false = box11982_9_gram15_left := by decide +kernel

private def box11982_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram15_run0 0 0 0 5 (56091156794774) true).map Grid.toRows)
private def box11982_9_gram15_right : Option (Grid 12) := box11982_9_gram15_rightRows.map Grid.ofRows
private theorem box11982_9_gram15_right_eq : splitChild? row11982Orientation.signs box11982_9_gram15_run0 0 0 0 5 (56091156794774) true = box11982_9_gram15_right := by decide +kernel

private theorem box11982_9_gram16_run : box11982_9_gram15_left.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram15_left :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram15_left

private def box11982_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram15_left 0 0 3 5 (-139688085335282) false).map Grid.toRows)
private def box11982_9_gram16_left : Option (Grid 12) := box11982_9_gram16_leftRows.map Grid.ofRows
private theorem box11982_9_gram16_left_eq : splitChild? row11982Orientation.signs box11982_9_gram15_left 0 0 3 5 (-139688085335282) false = box11982_9_gram16_left := by decide +kernel

private def box11982_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram15_left 0 0 3 5 (-139688085335282) true).map Grid.toRows)
private def box11982_9_gram16_right : Option (Grid 12) := box11982_9_gram16_rightRows.map Grid.ofRows
private theorem box11982_9_gram16_right_eq : splitChild? row11982Orientation.signs box11982_9_gram15_left 0 0 3 5 (-139688085335282) true = box11982_9_gram16_right := by decide +kernel

private def box11982_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram16_left.bind (run row11982Orientation.signs 19 0xa194a18391529271215092868276a9859785a87591a451a4a183718382738753815381505130))).map Grid.toRows)
private def box11982_9_gram17_run0 : Option (Grid 12) := box11982_9_gram17_run0Rows.map Grid.ofRows
private theorem box11982_9_gram17_run0_eq : (box11982_9_gram16_left.bind (run row11982Orientation.signs 19 0xa194a18391529271215092868276a9859785a87591a451a4a183718382738753815381505130)) = box11982_9_gram17_run0 := by decide +kernel

private theorem box11982_9_gram17_run : box11982_9_gram16_left.bind (run row11982Orientation.signs 19 0xa194a18391529271215092868276a9859785a87591a451a4a183718382738753815381505130) = box11982_9_gram17_run0 :=
  box11982_9_gram17_run0_eq

def box11982_9_gram17 : Tree 12 := .close 19 0xa194a18391529271215092868276a9859785a87591a451a4a183718382738753815381505130
private theorem box11982_9_gram17_checked : box11982_9_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box11982_9_gram17_run (by decide +kernel)

private def box11982_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram16_right.bind (run row11982Orientation.signs 14 0xa194a18391522130321092868276a985a875a3758753815021505130))).map Grid.toRows)
private def box11982_9_gram18_run0 : Option (Grid 12) := box11982_9_gram18_run0Rows.map Grid.ofRows
private theorem box11982_9_gram18_run0_eq : (box11982_9_gram16_right.bind (run row11982Orientation.signs 14 0xa194a18391522130321092868276a985a875a3758753815021505130)) = box11982_9_gram18_run0 := by decide +kernel

private theorem box11982_9_gram18_run : box11982_9_gram16_right.bind (run row11982Orientation.signs 14 0xa194a18391522130321092868276a985a875a3758753815021505130) = box11982_9_gram18_run0 :=
  box11982_9_gram18_run0_eq

def box11982_9_gram18 : Tree 12 := .close 14 0xa194a18391522130321092868276a985a875a3758753815021505130
private theorem box11982_9_gram18_checked : box11982_9_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram18_run (by decide +kernel)

def box11982_9_gram16 : Tree 12 := .split 0 0x0 3 5 (-139688085335282) box11982_9_gram17 box11982_9_gram18
private theorem box11982_9_gram16_checked : box11982_9_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram16_run box11982_9_gram16_left_eq box11982_9_gram16_right_eq box11982_9_gram17_checked box11982_9_gram18_checked

private def box11982_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram15_right.bind (run row11982Orientation.signs 20 0x9052925192319580935090859051903191a451a4a1839152815021509286827651a4a18381505130))).map Grid.toRows)
private def box11982_9_gram19_run0 : Option (Grid 12) := box11982_9_gram19_run0Rows.map Grid.ofRows
private theorem box11982_9_gram19_run0_eq : (box11982_9_gram15_right.bind (run row11982Orientation.signs 20 0x9052925192319580935090859051903191a451a4a1839152815021509286827651a4a18381505130)) = box11982_9_gram19_run0 := by decide +kernel

private theorem box11982_9_gram19_run : box11982_9_gram15_right.bind (run row11982Orientation.signs 20 0x9052925192319580935090859051903191a451a4a1839152815021509286827651a4a18381505130) = box11982_9_gram19_run0 :=
  box11982_9_gram19_run0_eq

def box11982_9_gram19 : Tree 12 := .close 20 0x9052925192319580935090859051903191a451a4a1839152815021509286827651a4a18381505130
private theorem box11982_9_gram19_checked : box11982_9_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram19_run (by decide +kernel)

def box11982_9_gram15 : Tree 12 := .split 9 0x5183817096877085a875a375937582738753 0 5 (56091156794774) box11982_9_gram16 box11982_9_gram19
private theorem box11982_9_gram15_checked : box11982_9_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box11982_9_gram15_run box11982_9_gram15_left_eq box11982_9_gram15_right_eq box11982_9_gram16_checked box11982_9_gram19_checked

def box11982_9_gram13 : Tree 12 := .split 0 0x0 3 5 (-149372964888505) box11982_9_gram14 box11982_9_gram15
private theorem box11982_9_gram13_checked : box11982_9_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box11982_9_gram13_run box11982_9_gram13_left_eq box11982_9_gram13_right_eq box11982_9_gram14_checked box11982_9_gram15_checked

def box11982_9_gram7 : Tree 12 := .split 0 0x0 0 5 (45166573483821) box11982_9_gram8 box11982_9_gram13
private theorem box11982_9_gram7_checked : box11982_9_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_9_gram7_run box11982_9_gram7_left_eq box11982_9_gram7_right_eq box11982_9_gram8_checked box11982_9_gram13_checked

def box11982_9_gram3 : Tree 12 := .split 0 0x0 3 5 (-168742723994950) box11982_9_gram4 box11982_9_gram7
private theorem box11982_9_gram3_checked : box11982_9_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram3_run box11982_9_gram3_left_eq box11982_9_gram3_right_eq box11982_9_gram4_checked box11982_9_gram7_checked

private theorem box11982_9_gram20_run : box11982_9_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram2_right

private def box11982_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram2_right 0 0 3 5 (-160700985388047) false).map Grid.toRows)
private def box11982_9_gram20_left : Option (Grid 12) := box11982_9_gram20_leftRows.map Grid.ofRows
private theorem box11982_9_gram20_left_eq : splitChild? row11982Orientation.signs box11982_9_gram2_right 0 0 3 5 (-160700985388047) false = box11982_9_gram20_left := by decide +kernel

private def box11982_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram2_right 0 0 3 5 (-160700985388047) true).map Grid.toRows)
private def box11982_9_gram20_right : Option (Grid 12) := box11982_9_gram20_rightRows.map Grid.ofRows
private theorem box11982_9_gram20_right_eq : splitChild? row11982Orientation.signs box11982_9_gram2_right 0 0 3 5 (-160700985388047) true = box11982_9_gram20_right := by decide +kernel

private def box11982_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram20_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_9_gram21_run0 : Option (Grid 12) := box11982_9_gram21_run0Rows.map Grid.ofRows
private theorem box11982_9_gram21_run0_eq : (box11982_9_gram20_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_9_gram21_run0 := by decide +kernel

private theorem box11982_9_gram21_run : box11982_9_gram20_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_9_gram21_run0 :=
  box11982_9_gram21_run0_eq

def box11982_9_gram21 : Tree 12 := .close 1 0x5130
private theorem box11982_9_gram21_checked : box11982_9_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box11982_9_gram21_run (by decide +kernel)

private def box11982_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram20_right.bind (run row11982Orientation.signs 4 0x8170968787537053))).map Grid.toRows)
private def box11982_9_gram22_run0 : Option (Grid 12) := box11982_9_gram22_run0Rows.map Grid.ofRows
private theorem box11982_9_gram22_run0_eq : (box11982_9_gram20_right.bind (run row11982Orientation.signs 4 0x8170968787537053)) = box11982_9_gram22_run0 := by decide +kernel

private theorem box11982_9_gram22_run : box11982_9_gram20_right.bind (run row11982Orientation.signs 4 0x8170968787537053) = box11982_9_gram22_run0 :=
  box11982_9_gram22_run0_eq

private def box11982_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram22_run0 0 0 0 5 (88864906727635) false).map Grid.toRows)
private def box11982_9_gram22_left : Option (Grid 12) := box11982_9_gram22_leftRows.map Grid.ofRows
private theorem box11982_9_gram22_left_eq : splitChild? row11982Orientation.signs box11982_9_gram22_run0 0 0 0 5 (88864906727635) false = box11982_9_gram22_left := by decide +kernel

private def box11982_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram22_run0 0 0 0 5 (88864906727635) true).map Grid.toRows)
private def box11982_9_gram22_right : Option (Grid 12) := box11982_9_gram22_rightRows.map Grid.ofRows
private theorem box11982_9_gram22_right_eq : splitChild? row11982Orientation.signs box11982_9_gram22_run0 0 0 0 5 (88864906727635) true = box11982_9_gram22_right := by decide +kernel

private def box11982_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram22_left.bind (run row11982Orientation.signs 4 0x6052763265323250))).map Grid.toRows)
private def box11982_9_gram23_run0 : Option (Grid 12) := box11982_9_gram23_run0Rows.map Grid.ofRows
private theorem box11982_9_gram23_run0_eq : (box11982_9_gram22_left.bind (run row11982Orientation.signs 4 0x6052763265323250)) = box11982_9_gram23_run0 := by decide +kernel

private theorem box11982_9_gram23_run : box11982_9_gram22_left.bind (run row11982Orientation.signs 4 0x6052763265323250) = box11982_9_gram23_run0 :=
  box11982_9_gram23_run0_eq

private def box11982_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram23_run0 0 0 3 5 (-145352095585053) false).map Grid.toRows)
private def box11982_9_gram23_left : Option (Grid 12) := box11982_9_gram23_leftRows.map Grid.ofRows
private theorem box11982_9_gram23_left_eq : splitChild? row11982Orientation.signs box11982_9_gram23_run0 0 0 3 5 (-145352095585053) false = box11982_9_gram23_left := by decide +kernel

private def box11982_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram23_run0 0 0 3 5 (-145352095585053) true).map Grid.toRows)
private def box11982_9_gram23_right : Option (Grid 12) := box11982_9_gram23_rightRows.map Grid.ofRows
private theorem box11982_9_gram23_right_eq : splitChild? row11982Orientation.signs box11982_9_gram23_run0 0 0 3 5 (-145352095585053) true = box11982_9_gram23_right := by decide +kernel

private def box11982_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram23_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_9_gram24_run0 : Option (Grid 12) := box11982_9_gram24_run0Rows.map Grid.ofRows
private theorem box11982_9_gram24_run0_eq : (box11982_9_gram23_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_9_gram24_run0 := by decide +kernel

private theorem box11982_9_gram24_run : box11982_9_gram23_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_9_gram24_run0 :=
  box11982_9_gram24_run0_eq

def box11982_9_gram24 : Tree 12 := .close 1 0x5130
private theorem box11982_9_gram24_checked : box11982_9_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box11982_9_gram24_run (by decide +kernel)

private def box11982_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram23_right.bind (run row11982Orientation.signs 25 0x61986197817591a451a4a18371839172617021508130968792868276a9859785a875a3757183518370838273807387537053))).map Grid.toRows)
private def box11982_9_gram25_run0 : Option (Grid 12) := box11982_9_gram25_run0Rows.map Grid.ofRows
private theorem box11982_9_gram25_run0_eq : (box11982_9_gram23_right.bind (run row11982Orientation.signs 25 0x61986197817591a451a4a18371839172617021508130968792868276a9859785a875a3757183518370838273807387537053)) = box11982_9_gram25_run0 := by decide +kernel

private theorem box11982_9_gram25_run : box11982_9_gram23_right.bind (run row11982Orientation.signs 25 0x61986197817591a451a4a18371839172617021508130968792868276a9859785a875a3757183518370838273807387537053) = box11982_9_gram25_run0 :=
  box11982_9_gram25_run0_eq

def box11982_9_gram25 : Tree 12 := .close 25 0x61986197817591a451a4a18371839172617021508130968792868276a9859785a875a3757183518370838273807387537053
private theorem box11982_9_gram25_checked : box11982_9_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram25_run (by decide +kernel)

def box11982_9_gram23 : Tree 12 := .split 4 0x6052763265323250 3 5 (-145352095585053) box11982_9_gram24 box11982_9_gram25
private theorem box11982_9_gram23_checked : box11982_9_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram23_run box11982_9_gram23_left_eq box11982_9_gram23_right_eq box11982_9_gram24_checked box11982_9_gram25_checked

private def box11982_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram22_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_9_gram26_run0 : Option (Grid 12) := box11982_9_gram26_run0Rows.map Grid.ofRows
private theorem box11982_9_gram26_run0_eq : (box11982_9_gram22_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_9_gram26_run0 := by decide +kernel

private theorem box11982_9_gram26_run : box11982_9_gram22_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_9_gram26_run0 :=
  box11982_9_gram26_run0_eq

def box11982_9_gram26 : Tree 12 := .close 1 0x5130
private theorem box11982_9_gram26_checked : box11982_9_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram26_run (by decide +kernel)

def box11982_9_gram22 : Tree 12 := .split 4 0x8170968787537053 0 5 (88864906727635) box11982_9_gram23 box11982_9_gram26
private theorem box11982_9_gram22_checked : box11982_9_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box11982_9_gram22_run box11982_9_gram22_left_eq box11982_9_gram22_right_eq box11982_9_gram23_checked box11982_9_gram26_checked

def box11982_9_gram20 : Tree 12 := .split 0 0x0 3 5 (-160700985388047) box11982_9_gram21 box11982_9_gram22
private theorem box11982_9_gram20_checked : box11982_9_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_9_gram20_run box11982_9_gram20_left_eq box11982_9_gram20_right_eq box11982_9_gram21_checked box11982_9_gram22_checked

def box11982_9_gram2 : Tree 12 := .split 0 0x0 0 5 (67015740105728) box11982_9_gram3 box11982_9_gram20
private theorem box11982_9_gram2_checked : box11982_9_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram2_run box11982_9_gram2_left_eq box11982_9_gram2_right_eq box11982_9_gram3_checked box11982_9_gram20_checked

private def box11982_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram1_right.bind (run row11982Orientation.signs 3 0x937565735173))).map Grid.toRows)
private def box11982_9_gram27_run0 : Option (Grid 12) := box11982_9_gram27_run0Rows.map Grid.ofRows
private theorem box11982_9_gram27_run0_eq : (box11982_9_gram1_right.bind (run row11982Orientation.signs 3 0x937565735173)) = box11982_9_gram27_run0 := by decide +kernel

private theorem box11982_9_gram27_run : box11982_9_gram1_right.bind (run row11982Orientation.signs 3 0x937565735173) = box11982_9_gram27_run0 :=
  box11982_9_gram27_run0_eq

private def box11982_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram27_run0 0 0 0 5 (67015740105728) false).map Grid.toRows)
private def box11982_9_gram27_left : Option (Grid 12) := box11982_9_gram27_leftRows.map Grid.ofRows
private theorem box11982_9_gram27_left_eq : splitChild? row11982Orientation.signs box11982_9_gram27_run0 0 0 0 5 (67015740105728) false = box11982_9_gram27_left := by decide +kernel

private def box11982_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram27_run0 0 0 0 5 (67015740105728) true).map Grid.toRows)
private def box11982_9_gram27_right : Option (Grid 12) := box11982_9_gram27_rightRows.map Grid.ofRows
private theorem box11982_9_gram27_right_eq : splitChild? row11982Orientation.signs box11982_9_gram27_run0 0 0 0 5 (67015740105728) true = box11982_9_gram27_right := by decide +kernel

private theorem box11982_9_gram28_run : box11982_9_gram27_left.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram27_left :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram27_left

private def box11982_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram27_left 0 0 3 5 (-91263687569168) false).map Grid.toRows)
private def box11982_9_gram28_left : Option (Grid 12) := box11982_9_gram28_leftRows.map Grid.ofRows
private theorem box11982_9_gram28_left_eq : splitChild? row11982Orientation.signs box11982_9_gram27_left 0 0 3 5 (-91263687569168) false = box11982_9_gram28_left := by decide +kernel

private def box11982_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram27_left 0 0 3 5 (-91263687569168) true).map Grid.toRows)
private def box11982_9_gram28_right : Option (Grid 12) := box11982_9_gram28_rightRows.map Grid.ofRows
private theorem box11982_9_gram28_right_eq : splitChild? row11982Orientation.signs box11982_9_gram27_left 0 0 3 5 (-91263687569168) true = box11982_9_gram28_right := by decide +kernel

private def box11982_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram28_left.bind (run row11982Orientation.signs 9 0x92b6a95360729687827693857085a3758753))).map Grid.toRows)
private def box11982_9_gram29_run0 : Option (Grid 12) := box11982_9_gram29_run0Rows.map Grid.ofRows
private theorem box11982_9_gram29_run0_eq : (box11982_9_gram28_left.bind (run row11982Orientation.signs 9 0x92b6a95360729687827693857085a3758753)) = box11982_9_gram29_run0 := by decide +kernel

private theorem box11982_9_gram29_run : box11982_9_gram28_left.bind (run row11982Orientation.signs 9 0x92b6a95360729687827693857085a3758753) = box11982_9_gram29_run0 :=
  box11982_9_gram29_run0_eq

private def box11982_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram29_run0 0 0 0 5 (45166573483821) false).map Grid.toRows)
private def box11982_9_gram29_left : Option (Grid 12) := box11982_9_gram29_leftRows.map Grid.ofRows
private theorem box11982_9_gram29_left_eq : splitChild? row11982Orientation.signs box11982_9_gram29_run0 0 0 0 5 (45166573483821) false = box11982_9_gram29_left := by decide +kernel

private def box11982_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram29_run0 0 0 0 5 (45166573483821) true).map Grid.toRows)
private def box11982_9_gram29_right : Option (Grid 12) := box11982_9_gram29_rightRows.map Grid.ofRows
private theorem box11982_9_gram29_right_eq : splitChild? row11982Orientation.signs box11982_9_gram29_run0 0 0 0 5 (45166573483821) true = box11982_9_gram29_right := by decide +kernel

private def box11982_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram29_left.bind (run row11982Orientation.signs 17 0x6321213061203210619891a4a1839152815021505130518380737053708581755120))).map Grid.toRows)
private def box11982_9_gram30_run0 : Option (Grid 12) := box11982_9_gram30_run0Rows.map Grid.ofRows
private theorem box11982_9_gram30_run0_eq : (box11982_9_gram29_left.bind (run row11982Orientation.signs 17 0x6321213061203210619891a4a1839152815021505130518380737053708581755120)) = box11982_9_gram30_run0 := by decide +kernel

private theorem box11982_9_gram30_run : box11982_9_gram29_left.bind (run row11982Orientation.signs 17 0x6321213061203210619891a4a1839152815021505130518380737053708581755120) = box11982_9_gram30_run0 :=
  box11982_9_gram30_run0_eq

def box11982_9_gram30 : Tree 12 := .close 17 0x6321213061203210619891a4a1839152815021505130518380737053708581755120
private theorem box11982_9_gram30_checked : box11982_9_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box11982_9_gram30_run (by decide +kernel)

private def box11982_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram29_right.bind (run row11982Orientation.signs 1 0x9085))).map Grid.toRows)
private def box11982_9_gram31_run0 : Option (Grid 12) := box11982_9_gram31_run0Rows.map Grid.ofRows
private theorem box11982_9_gram31_run0_eq : (box11982_9_gram29_right.bind (run row11982Orientation.signs 1 0x9085)) = box11982_9_gram31_run0 := by decide +kernel

private theorem box11982_9_gram31_run : box11982_9_gram29_right.bind (run row11982Orientation.signs 1 0x9085) = box11982_9_gram31_run0 :=
  box11982_9_gram31_run0_eq

private def box11982_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram31_run0 0 0 3 5 (-110633446675614) false).map Grid.toRows)
private def box11982_9_gram31_left : Option (Grid 12) := box11982_9_gram31_leftRows.map Grid.ofRows
private theorem box11982_9_gram31_left_eq : splitChild? row11982Orientation.signs box11982_9_gram31_run0 0 0 3 5 (-110633446675614) false = box11982_9_gram31_left := by decide +kernel

private def box11982_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram31_run0 0 0 3 5 (-110633446675614) true).map Grid.toRows)
private def box11982_9_gram31_right : Option (Grid 12) := box11982_9_gram31_rightRows.map Grid.ofRows
private theorem box11982_9_gram31_right_eq : splitChild? row11982Orientation.signs box11982_9_gram31_run0 0 0 3 5 (-110633446675614) true = box11982_9_gram31_right := by decide +kernel

private def box11982_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram31_left.bind (run row11982Orientation.signs 32 0x97309710931091a4a953937290529071923197212197906591a4a183a953937291729051923190318170928691a4a183518382739172607270328170928672858273a95370329687827690769785938572857085a875a375875365325130))).map Grid.toRows)
private def box11982_9_gram32_run0 : Option (Grid 12) := box11982_9_gram32_run0Rows.map Grid.ofRows
private theorem box11982_9_gram32_run0_eq : (box11982_9_gram31_left.bind (run row11982Orientation.signs 32 0x97309710931091a4a953937290529071923197212197906591a4a183a953937291729051923190318170928691a4a183518382739172607270328170928672858273a95370329687827690769785938572857085a875a375875365325130)) = box11982_9_gram32_run0 := by decide +kernel

private def box11982_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram32_run0.bind (run row11982Orientation.signs 15 0x97309710931091a4a953937290529071923197212197906591a4a183a953))).map Grid.toRows)
private def box11982_9_gram32_run32 : Option (Grid 12) := box11982_9_gram32_run32Rows.map Grid.ofRows
private theorem box11982_9_gram32_run32_eq : (box11982_9_gram32_run0.bind (run row11982Orientation.signs 15 0x97309710931091a4a953937290529071923197212197906591a4a183a953)) = box11982_9_gram32_run32 := by decide +kernel

private theorem box11982_9_gram32_run : box11982_9_gram31_left.bind (run row11982Orientation.signs 47 0x97309710931091a4a953937290529071923197212197906591a4a183a953937291729051923190318170928691a4a183518382739172607270328170928672858273a95370329687827690769785938572857085a875a375875365325130) = box11982_9_gram32_run32 :=
  run_from_eq row11982Orientation.signs 32 15 0x97309710931091a4a953937290529071923197212197906591a4a183a953937291729051923190318170928691a4a183518382739172607270328170928672858273a95370329687827690769785938572857085a875a375875365325130 box11982_9_gram32_run0_eq (box11982_9_gram32_run32_eq)

def box11982_9_gram32 : Tree 12 := .close 47 0x97309710931091a4a953937290529071923197212197906591a4a183a953937291729051923190318170928691a4a183518382739172607270328170928672858273a95370329687827690769785938572857085a875a375875365325130
private theorem box11982_9_gram32_checked : box11982_9_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box11982_9_gram32_run (by decide +kernel)

private def box11982_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram31_right.bind (run row11982Orientation.signs 32 0x93219350915021505130213051203210219790879786928690868276906591a4a1738073a9537053607282507698968797867085a375937593656583657387538053))).map Grid.toRows)
private def box11982_9_gram33_run0 : Option (Grid 12) := box11982_9_gram33_run0Rows.map Grid.ofRows
private theorem box11982_9_gram33_run0_eq : (box11982_9_gram31_right.bind (run row11982Orientation.signs 32 0x93219350915021505130213051203210219790879786928690868276906591a4a1738073a9537053607282507698968797867085a375937593656583657387538053)) = box11982_9_gram33_run0 := by decide +kernel

private def box11982_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram33_run0.bind (run row11982Orientation.signs 1 0x9321))).map Grid.toRows)
private def box11982_9_gram33_run32 : Option (Grid 12) := box11982_9_gram33_run32Rows.map Grid.ofRows
private theorem box11982_9_gram33_run32_eq : (box11982_9_gram33_run0.bind (run row11982Orientation.signs 1 0x9321)) = box11982_9_gram33_run32 := by decide +kernel

private theorem box11982_9_gram33_run : box11982_9_gram31_right.bind (run row11982Orientation.signs 33 0x93219350915021505130213051203210219790879786928690868276906591a4a1738073a9537053607282507698968797867085a375937593656583657387538053) = box11982_9_gram33_run32 :=
  run_from_eq row11982Orientation.signs 32 1 0x93219350915021505130213051203210219790879786928690868276906591a4a1738073a9537053607282507698968797867085a375937593656583657387538053 box11982_9_gram33_run0_eq (box11982_9_gram33_run32_eq)

def box11982_9_gram33 : Tree 12 := .close 33 0x93219350915021505130213051203210219790879786928690868276906591a4a1738073a9537053607282507698968797867085a375937593656583657387538053
private theorem box11982_9_gram33_checked : box11982_9_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram33_run (by decide +kernel)

def box11982_9_gram31 : Tree 12 := .split 1 0x9085 3 5 (-110633446675614) box11982_9_gram32 box11982_9_gram33
private theorem box11982_9_gram31_checked : box11982_9_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box11982_9_gram31_run box11982_9_gram31_left_eq box11982_9_gram31_right_eq box11982_9_gram32_checked box11982_9_gram33_checked

def box11982_9_gram29 : Tree 12 := .split 9 0x92b6a95360729687827693857085a3758753 0 5 (45166573483821) box11982_9_gram30 box11982_9_gram31
private theorem box11982_9_gram29_checked : box11982_9_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram29_run box11982_9_gram29_left_eq box11982_9_gram29_right_eq box11982_9_gram30_checked box11982_9_gram31_checked

private def box11982_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram28_right.bind (run row11982Orientation.signs 8 0x73866395768593756583657387539653))).map Grid.toRows)
private def box11982_9_gram34_run0 : Option (Grid 12) := box11982_9_gram34_run0Rows.map Grid.ofRows
private theorem box11982_9_gram34_run0_eq : (box11982_9_gram28_right.bind (run row11982Orientation.signs 8 0x73866395768593756583657387539653)) = box11982_9_gram34_run0 := by decide +kernel

private theorem box11982_9_gram34_run : box11982_9_gram28_right.bind (run row11982Orientation.signs 8 0x73866395768593756583657387539653) = box11982_9_gram34_run0 :=
  box11982_9_gram34_run0_eq

def box11982_9_gram34 : Tree 12 := .close 8 0x73866395768593756583657387539653
private theorem box11982_9_gram34_checked : box11982_9_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram34_run (by decide +kernel)

def box11982_9_gram28 : Tree 12 := .split 0 0x0 3 5 (-91263687569168) box11982_9_gram29 box11982_9_gram34
private theorem box11982_9_gram28_checked : box11982_9_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram28_run box11982_9_gram28_left_eq box11982_9_gram28_right_eq box11982_9_gram29_checked box11982_9_gram34_checked

private theorem box11982_9_gram35_run : box11982_9_gram27_right.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram27_right :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram27_right

private def box11982_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram27_right 0 0 3 5 (-91263687569168) false).map Grid.toRows)
private def box11982_9_gram35_left : Option (Grid 12) := box11982_9_gram35_leftRows.map Grid.ofRows
private theorem box11982_9_gram35_left_eq : splitChild? row11982Orientation.signs box11982_9_gram27_right 0 0 3 5 (-91263687569168) false = box11982_9_gram35_left := by decide +kernel

private def box11982_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram27_right 0 0 3 5 (-91263687569168) true).map Grid.toRows)
private def box11982_9_gram35_right : Option (Grid 12) := box11982_9_gram35_rightRows.map Grid.ofRows
private theorem box11982_9_gram35_right_eq : splitChild? row11982Orientation.signs box11982_9_gram27_right 0 0 3 5 (-91263687569168) true = box11982_9_gram35_right := by decide +kernel

private def box11982_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram35_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753))).map Grid.toRows)
private def box11982_9_gram36_run0 : Option (Grid 12) := box11982_9_gram36_run0Rows.map Grid.ofRows
private theorem box11982_9_gram36_run0_eq : (box11982_9_gram35_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753)) = box11982_9_gram36_run0 := by decide +kernel

private theorem box11982_9_gram36_run : box11982_9_gram35_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753) = box11982_9_gram36_run0 :=
  box11982_9_gram36_run0_eq

private def box11982_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram36_run0 0 0 0 5 (88864906727635) false).map Grid.toRows)
private def box11982_9_gram36_left : Option (Grid 12) := box11982_9_gram36_leftRows.map Grid.ofRows
private theorem box11982_9_gram36_left_eq : splitChild? row11982Orientation.signs box11982_9_gram36_run0 0 0 0 5 (88864906727635) false = box11982_9_gram36_left := by decide +kernel

private def box11982_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram36_run0 0 0 0 5 (88864906727635) true).map Grid.toRows)
private def box11982_9_gram36_right : Option (Grid 12) := box11982_9_gram36_rightRows.map Grid.ofRows
private theorem box11982_9_gram36_right_eq : splitChild? row11982Orientation.signs box11982_9_gram36_run0 0 0 0 5 (88864906727635) true = box11982_9_gram36_right := by decide +kernel

private theorem box11982_9_gram37_run : box11982_9_gram36_left.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram36_left :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram36_left

private def box11982_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram36_left 0 0 3 5 (-110633446675614) false).map Grid.toRows)
private def box11982_9_gram37_left : Option (Grid 12) := box11982_9_gram37_leftRows.map Grid.ofRows
private theorem box11982_9_gram37_left_eq : splitChild? row11982Orientation.signs box11982_9_gram36_left 0 0 3 5 (-110633446675614) false = box11982_9_gram37_left := by decide +kernel

private def box11982_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram36_left 0 0 3 5 (-110633446675614) true).map Grid.toRows)
private def box11982_9_gram37_right : Option (Grid 12) := box11982_9_gram37_rightRows.map Grid.ofRows
private theorem box11982_9_gram37_right_eq : splitChild? row11982Orientation.signs box11982_9_gram36_left 0 0 3 5 (-110633446675614) true = box11982_9_gram37_right := by decide +kernel

private def box11982_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram37_left.bind (run row11982Orientation.signs 17 0x9231932132102197728591a4a183a95391728170827697859385a875a37587537053))).map Grid.toRows)
private def box11982_9_gram38_run0 : Option (Grid 12) := box11982_9_gram38_run0Rows.map Grid.ofRows
private theorem box11982_9_gram38_run0_eq : (box11982_9_gram37_left.bind (run row11982Orientation.signs 17 0x9231932132102197728591a4a183a95391728170827697859385a875a37587537053)) = box11982_9_gram38_run0 := by decide +kernel

private theorem box11982_9_gram38_run : box11982_9_gram37_left.bind (run row11982Orientation.signs 17 0x9231932132102197728591a4a183a95391728170827697859385a875a37587537053) = box11982_9_gram38_run0 :=
  box11982_9_gram38_run0_eq

def box11982_9_gram38 : Tree 12 := .close 17 0x9231932132102197728591a4a183a95391728170827697859385a875a37587537053
private theorem box11982_9_gram38_checked : box11982_9_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box11982_9_gram38_run (by decide +kernel)

private def box11982_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram37_right.bind (run row11982Orientation.signs 32 0xa32121303210219797869286728591a4a19482a3a183a263a953a653a2539172817065b97698a6879687978682767085a875a375937593656583657387537053))).map Grid.toRows)
private def box11982_9_gram39_run0 : Option (Grid 12) := box11982_9_gram39_run0Rows.map Grid.ofRows
private theorem box11982_9_gram39_run0_eq : (box11982_9_gram37_right.bind (run row11982Orientation.signs 32 0xa32121303210219797869286728591a4a19482a3a183a263a953a653a2539172817065b97698a6879687978682767085a875a375937593656583657387537053)) = box11982_9_gram39_run0 := by decide +kernel

private theorem box11982_9_gram39_run : box11982_9_gram37_right.bind (run row11982Orientation.signs 32 0xa32121303210219797869286728591a4a19482a3a183a263a953a653a2539172817065b97698a6879687978682767085a875a375937593656583657387537053) = box11982_9_gram39_run0 :=
  box11982_9_gram39_run0_eq

def box11982_9_gram39 : Tree 12 := .close 32 0xa32121303210219797869286728591a4a19482a3a183a263a953a653a2539172817065b97698a6879687978682767085a875a375937593656583657387537053
private theorem box11982_9_gram39_checked : box11982_9_gram39.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram39_run (by decide +kernel)

def box11982_9_gram37 : Tree 12 := .split 0 0x0 3 5 (-110633446675614) box11982_9_gram38 box11982_9_gram39
private theorem box11982_9_gram37_checked : box11982_9_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram37_run box11982_9_gram37_left_eq box11982_9_gram37_right_eq box11982_9_gram38_checked box11982_9_gram39_checked

private theorem box11982_9_gram40_run : box11982_9_gram36_right.bind (run row11982Orientation.signs 0 0x0) = box11982_9_gram36_right :=
  run_from_zero row11982Orientation.signs 0 box11982_9_gram36_right

private def box11982_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram36_right 0 0 3 5 (-110633446675614) false).map Grid.toRows)
private def box11982_9_gram40_left : Option (Grid 12) := box11982_9_gram40_leftRows.map Grid.ofRows
private theorem box11982_9_gram40_left_eq : splitChild? row11982Orientation.signs box11982_9_gram36_right 0 0 3 5 (-110633446675614) false = box11982_9_gram40_left := by decide +kernel

private def box11982_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_9_gram36_right 0 0 3 5 (-110633446675614) true).map Grid.toRows)
private def box11982_9_gram40_right : Option (Grid 12) := box11982_9_gram40_rightRows.map Grid.ofRows
private theorem box11982_9_gram40_right_eq : splitChild? row11982Orientation.signs box11982_9_gram36_right 0 0 3 5 (-110633446675614) true = box11982_9_gram40_right := by decide +kernel

private def box11982_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram40_left.bind (run row11982Orientation.signs 20 0x21979286728591a4a194a18371838273a95391729687827697859385a875a3758175875321505130))).map Grid.toRows)
private def box11982_9_gram41_run0 : Option (Grid 12) := box11982_9_gram41_run0Rows.map Grid.ofRows
private theorem box11982_9_gram41_run0_eq : (box11982_9_gram40_left.bind (run row11982Orientation.signs 20 0x21979286728591a4a194a18371838273a95391729687827697859385a875a3758175875321505130)) = box11982_9_gram41_run0 := by decide +kernel

private theorem box11982_9_gram41_run : box11982_9_gram40_left.bind (run row11982Orientation.signs 20 0x21979286728591a4a194a18371838273a95391729687827697859385a875a3758175875321505130) = box11982_9_gram41_run0 :=
  box11982_9_gram41_run0_eq

def box11982_9_gram41 : Tree 12 := .close 20 0x21979286728591a4a194a18371838273a95391729687827697859385a875a3758175875321505130
private theorem box11982_9_gram41_checked : box11982_9_gram41.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box11982_9_gram41_run (by decide +kernel)

private def box11982_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram40_right.bind (run row11982Orientation.signs 13 0xa194a183a953917281709786a875a37593759365657387537053))).map Grid.toRows)
private def box11982_9_gram42_run0 : Option (Grid 12) := box11982_9_gram42_run0Rows.map Grid.ofRows
private theorem box11982_9_gram42_run0_eq : (box11982_9_gram40_right.bind (run row11982Orientation.signs 13 0xa194a183a953917281709786a875a37593759365657387537053)) = box11982_9_gram42_run0 := by decide +kernel

private theorem box11982_9_gram42_run : box11982_9_gram40_right.bind (run row11982Orientation.signs 13 0xa194a183a953917281709786a875a37593759365657387537053) = box11982_9_gram42_run0 :=
  box11982_9_gram42_run0_eq

def box11982_9_gram42 : Tree 12 := .close 13 0xa194a183a953917281709786a875a37593759365657387537053
private theorem box11982_9_gram42_checked : box11982_9_gram42.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram42_run (by decide +kernel)

def box11982_9_gram40 : Tree 12 := .split 0 0x0 3 5 (-110633446675614) box11982_9_gram41 box11982_9_gram42
private theorem box11982_9_gram40_checked : box11982_9_gram40.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box11982_9_gram40_run box11982_9_gram40_left_eq box11982_9_gram40_right_eq box11982_9_gram41_checked box11982_9_gram42_checked

def box11982_9_gram36 : Tree 12 := .split 5 0x92b6b2639687b3758753 0 5 (88864906727635) box11982_9_gram37 box11982_9_gram40
private theorem box11982_9_gram36_checked : box11982_9_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram36_run box11982_9_gram36_left_eq box11982_9_gram36_right_eq box11982_9_gram37_checked box11982_9_gram40_checked

private def box11982_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram35_right.bind (run row11982Orientation.signs 8 0x73866395768593756583657387539653))).map Grid.toRows)
private def box11982_9_gram43_run0 : Option (Grid 12) := box11982_9_gram43_run0Rows.map Grid.ofRows
private theorem box11982_9_gram43_run0_eq : (box11982_9_gram35_right.bind (run row11982Orientation.signs 8 0x73866395768593756583657387539653)) = box11982_9_gram43_run0 := by decide +kernel

private theorem box11982_9_gram43_run : box11982_9_gram35_right.bind (run row11982Orientation.signs 8 0x73866395768593756583657387539653) = box11982_9_gram43_run0 :=
  box11982_9_gram43_run0_eq

def box11982_9_gram43 : Tree 12 := .close 8 0x73866395768593756583657387539653
private theorem box11982_9_gram43_checked : box11982_9_gram43.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram43_run (by decide +kernel)

def box11982_9_gram35 : Tree 12 := .split 0 0x0 3 5 (-91263687569168) box11982_9_gram36 box11982_9_gram43
private theorem box11982_9_gram35_checked : box11982_9_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box11982_9_gram35_run box11982_9_gram35_left_eq box11982_9_gram35_right_eq box11982_9_gram36_checked box11982_9_gram43_checked

def box11982_9_gram27 : Tree 12 := .split 3 0x937565735173 0 5 (67015740105728) box11982_9_gram28 box11982_9_gram35
private theorem box11982_9_gram27_checked : box11982_9_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_9_gram27_run box11982_9_gram27_left_eq box11982_9_gram27_right_eq box11982_9_gram28_checked box11982_9_gram35_checked

def box11982_9_gram1 : Tree 12 := .split 0 0x0 3 5 (-130003205782059) box11982_9_gram2 box11982_9_gram27
private theorem box11982_9_gram1_checked : box11982_9_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_9_gram1_run box11982_9_gram1_left_eq box11982_9_gram1_right_eq box11982_9_gram2_checked box11982_9_gram27_checked

private def box11982_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram0_right.bind (run row11982Orientation.signs 32 0x6198619791a4a9839783a1838163937292319680938091702170975061305097908670959172905260529780968792b6907696b59785908593759075706250626052658087505320))).map Grid.toRows)
private def box11982_9_gram44_run0 : Option (Grid 12) := box11982_9_gram44_run0Rows.map Grid.ofRows
private theorem box11982_9_gram44_run0_eq : (box11982_9_gram0_right.bind (run row11982Orientation.signs 32 0x6198619791a4a9839783a1838163937292319680938091702170975061305097908670959172905260529780968792b6907696b59785908593759075706250626052658087505320)) = box11982_9_gram44_run0 := by decide +kernel

private def box11982_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_9_gram44_run0.bind (run row11982Orientation.signs 4 0x6198619791a4a983))).map Grid.toRows)
private def box11982_9_gram44_run32 : Option (Grid 12) := box11982_9_gram44_run32Rows.map Grid.ofRows
private theorem box11982_9_gram44_run32_eq : (box11982_9_gram44_run0.bind (run row11982Orientation.signs 4 0x6198619791a4a983)) = box11982_9_gram44_run32 := by decide +kernel

private theorem box11982_9_gram44_run : box11982_9_gram0_right.bind (run row11982Orientation.signs 36 0x6198619791a4a9839783a1838163937292319680938091702170975061305097908670959172905260529780968792b6907696b59785908593759075706250626052658087505320) = box11982_9_gram44_run32 :=
  run_from_eq row11982Orientation.signs 32 4 0x6198619791a4a9839783a1838163937292319680938091702170975061305097908670959172905260529780968792b6907696b59785908593759075706250626052658087505320 box11982_9_gram44_run0_eq (box11982_9_gram44_run32_eq)

def box11982_9_gram44 : Tree 12 := .close 36 0x6198619791a4a9839783a1838163937292319680938091702170975061305097908670959172905260529780968792b6907696b59785908593759075706250626052658087505320
private theorem box11982_9_gram44_checked : box11982_9_gram44.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box11982_9_gram44_run (by decide +kernel)

def box11982_9_gram0 : Tree 12 := .split 24 0x327692b5b2637063b37260727632703260322130b276327676323276b2637063607276323276763232767632613053a8 0 5 (110714073349542) box11982_9_gram1 box11982_9_gram44
private theorem box11982_9_gram0_checked : box11982_9_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_9_start = true :=
  Tree.checkToFrom_split_eq box11982_9_gram0_run box11982_9_gram0_left_eq box11982_9_gram0_right_eq box11982_9_gram1_checked box11982_9_gram44_checked

def box11982_9 : CoherenceTree 12 := .box box11982_9_gram0

theorem box11982_9_checked : box11982_9.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11982_9_gram0)
    box11982_9_start_eq box11982_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
