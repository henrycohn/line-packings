module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.Bounds

/-! # Gram checks for row 28422 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box28422_15_gram13_run : box28422_15_gram7_right.bind (run row28422Orientation.signs 0 0x0) = box28422_15_gram7_right :=
  run_from_zero row28422Orientation.signs 0 box28422_15_gram7_right

private def box28422_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram7_right 0 0 4 7 (-155351373062169) false).map Grid.toRows)
private def box28422_15_gram13_left : Option (Grid 12) := box28422_15_gram13_leftRows.map Grid.ofRows
private theorem box28422_15_gram13_left_eq : splitChild? row28422Orientation.signs box28422_15_gram7_right 0 0 4 7 (-155351373062169) false = box28422_15_gram13_left := by decide +kernel

private def box28422_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram7_right 0 0 4 7 (-155351373062169) true).map Grid.toRows)
private def box28422_15_gram13_right : Option (Grid 12) := box28422_15_gram13_rightRows.map Grid.ofRows
private theorem box28422_15_gram13_right_eq : splitChild? row28422Orientation.signs box28422_15_gram7_right 0 0 4 7 (-155351373062169) true = box28422_15_gram13_right := by decide +kernel

private def box28422_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram13_left.bind (run row28422Orientation.signs 1 0x8074))).map Grid.toRows)
private def box28422_15_gram14_run0 : Option (Grid 12) := box28422_15_gram14_run0Rows.map Grid.ofRows
private theorem box28422_15_gram14_run0_eq : (box28422_15_gram13_left.bind (run row28422Orientation.signs 1 0x8074)) = box28422_15_gram14_run0 := by decide +kernel

private theorem box28422_15_gram14_run : box28422_15_gram13_left.bind (run row28422Orientation.signs 1 0x8074) = box28422_15_gram14_run0 :=
  box28422_15_gram14_run0_eq

def box28422_15_gram14 : Tree 12 := .close 1 0x8074
private theorem box28422_15_gram14_checked : box28422_15_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram14_run (by decide +kernel)

private def box28422_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram13_right.bind (run row28422Orientation.signs 1 0x7184))).map Grid.toRows)
private def box28422_15_gram15_run0 : Option (Grid 12) := box28422_15_gram15_run0Rows.map Grid.ofRows
private theorem box28422_15_gram15_run0_eq : (box28422_15_gram13_right.bind (run row28422Orientation.signs 1 0x7184)) = box28422_15_gram15_run0 := by decide +kernel

private theorem box28422_15_gram15_run : box28422_15_gram13_right.bind (run row28422Orientation.signs 1 0x7184) = box28422_15_gram15_run0 :=
  box28422_15_gram15_run0_eq

private def box28422_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram15_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box28422_15_gram15_left : Option (Grid 12) := box28422_15_gram15_leftRows.map Grid.ofRows
private theorem box28422_15_gram15_left_eq : splitChild? row28422Orientation.signs box28422_15_gram15_run0 0 0 0 7 (187221046937459) false = box28422_15_gram15_left := by decide +kernel

private def box28422_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram15_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box28422_15_gram15_right : Option (Grid 12) := box28422_15_gram15_rightRows.map Grid.ofRows
private theorem box28422_15_gram15_right_eq : splitChild? row28422Orientation.signs box28422_15_gram15_run0 0 0 0 7 (187221046937459) true = box28422_15_gram15_right := by decide +kernel

private def box28422_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram15_left.bind (run row28422Orientation.signs 22 0xa097a940a09797817190a940a0979781a041a1907190a940a09797817190a940a097a094a974978171909740))).map Grid.toRows)
private def box28422_15_gram16_run0 : Option (Grid 12) := box28422_15_gram16_run0Rows.map Grid.ofRows
private theorem box28422_15_gram16_run0_eq : (box28422_15_gram15_left.bind (run row28422Orientation.signs 22 0xa097a940a09797817190a940a0979781a041a1907190a940a09797817190a940a097a094a974978171909740)) = box28422_15_gram16_run0 := by decide +kernel

private theorem box28422_15_gram16_run : box28422_15_gram15_left.bind (run row28422Orientation.signs 22 0xa097a940a09797817190a940a0979781a041a1907190a940a09797817190a940a097a094a974978171909740) = box28422_15_gram16_run0 :=
  box28422_15_gram16_run0_eq

private def box28422_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram16_run0 0 0 4 7 (-137569493931845) false).map Grid.toRows)
private def box28422_15_gram16_left : Option (Grid 12) := box28422_15_gram16_leftRows.map Grid.ofRows
private theorem box28422_15_gram16_left_eq : splitChild? row28422Orientation.signs box28422_15_gram16_run0 0 0 4 7 (-137569493931845) false = box28422_15_gram16_left := by decide +kernel

private def box28422_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram16_run0 0 0 4 7 (-137569493931845) true).map Grid.toRows)
private def box28422_15_gram16_right : Option (Grid 12) := box28422_15_gram16_rightRows.map Grid.ofRows
private theorem box28422_15_gram16_right_eq : splitChild? row28422Orientation.signs box28422_15_gram16_run0 0 0 4 7 (-137569493931845) true = box28422_15_gram16_right := by decide +kernel

private def box28422_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram16_left.bind (run row28422Orientation.signs 32 0xb05163906072549150919571978171906190a940a097b1a57184a17475a384939283b083978198718270813075a4718480748493827398713270974073407140))).map Grid.toRows)
private def box28422_15_gram17_run0 : Option (Grid 12) := box28422_15_gram17_run0Rows.map Grid.ofRows
private theorem box28422_15_gram17_run0_eq : (box28422_15_gram16_left.bind (run row28422Orientation.signs 32 0xb05163906072549150919571978171906190a940a097b1a57184a17475a384939283b083978198718270813075a4718480748493827398713270974073407140)) = box28422_15_gram17_run0 := by decide +kernel

private theorem box28422_15_gram17_run : box28422_15_gram16_left.bind (run row28422Orientation.signs 32 0xb05163906072549150919571978171906190a940a097b1a57184a17475a384939283b083978198718270813075a4718480748493827398713270974073407140) = box28422_15_gram17_run0 :=
  box28422_15_gram17_run0_eq

private def box28422_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram17_run0 0 0 0 7 (175982141581469) false).map Grid.toRows)
private def box28422_15_gram17_left : Option (Grid 12) := box28422_15_gram17_leftRows.map Grid.ofRows
private theorem box28422_15_gram17_left_eq : splitChild? row28422Orientation.signs box28422_15_gram17_run0 0 0 0 7 (175982141581469) false = box28422_15_gram17_left := by decide +kernel

private def box28422_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram17_run0 0 0 0 7 (175982141581469) true).map Grid.toRows)
private def box28422_15_gram17_right : Option (Grid 12) := box28422_15_gram17_rightRows.map Grid.ofRows
private theorem box28422_15_gram17_right_eq : splitChild? row28422Orientation.signs box28422_15_gram17_run0 0 0 0 7 (175982141581469) true = box28422_15_gram17_right := by decide +kernel

private def box28422_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram17_left.bind (run row28422Orientation.signs 32 0xb1a5b184849398b1b481ba51ba90b490b190b940a1b5b1a5b184b084b091b481ba51ba90b490b940b1a5b08484938193b091b481ba51b451ba90b490b94098a7b1a5b084a89384938193b091b471b451ba90b94098a7b1a5b084a89384935491b7819571b471b451ba90a190a94098a7b1a5b08475a3a893849381935491a091b78198719571b4715371b451b051ba90a190a940b1a5b084a07475a3819354915091b78198719571b4715371b451ba90974073407140))).map Grid.toRows)
private def box28422_15_gram18_run0 : Option (Grid 12) := box28422_15_gram18_run0Rows.map Grid.ofRows
private theorem box28422_15_gram18_run0_eq : (box28422_15_gram17_left.bind (run row28422Orientation.signs 32 0xb1a5b184849398b1b481ba51ba90b490b190b940a1b5b1a5b184b084b091b481ba51ba90b490b940b1a5b08484938193b091b481ba51b451ba90b490b94098a7b1a5b084a89384938193b091b471b451ba90b94098a7b1a5b084a89384935491b7819571b471b451ba90a190a94098a7b1a5b08475a3a893849381935491a091b78198719571b4715371b451b051ba90a190a940b1a5b084a07475a3819354915091b78198719571b4715371b451ba90974073407140)) = box28422_15_gram18_run0 := by decide +kernel

private def box28422_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram18_run0.bind (run row28422Orientation.signs 32 0xb1a5b184849398b1b481ba51ba90b490b190b940a1b5b1a5b184b084b091b481ba51ba90b490b940b1a5b08484938193b091b481ba51b451ba90b490b94098a7b1a5b084a89384938193b091b471b451ba90b94098a7b1a5b084a89384935491b7819571b471b451ba90a190a94098a7b1a5b08475a3))).map Grid.toRows)
private def box28422_15_gram18_run32 : Option (Grid 12) := box28422_15_gram18_run32Rows.map Grid.ofRows
private theorem box28422_15_gram18_run32_eq : (box28422_15_gram18_run0.bind (run row28422Orientation.signs 32 0xb1a5b184849398b1b481ba51ba90b490b190b940a1b5b1a5b184b084b091b481ba51ba90b490b940b1a5b08484938193b091b481ba51b451ba90b490b94098a7b1a5b084a89384938193b091b471b451ba90b94098a7b1a5b084a89384935491b7819571b471b451ba90a190a94098a7b1a5b08475a3)) = box28422_15_gram18_run32 := by decide +kernel

private def box28422_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram18_run32.bind (run row28422Orientation.signs 27 0xb1a5b184849398b1b481ba51ba90b490b190b940a1b5b1a5b184b084b091b481ba51ba90b490b940b1a5b08484938193b091b481ba51))).map Grid.toRows)
private def box28422_15_gram18_run64 : Option (Grid 12) := box28422_15_gram18_run64Rows.map Grid.ofRows
private theorem box28422_15_gram18_run64_eq : (box28422_15_gram18_run32.bind (run row28422Orientation.signs 27 0xb1a5b184849398b1b481ba51ba90b490b190b940a1b5b1a5b184b084b091b481ba51ba90b490b940b1a5b08484938193b091b481ba51)) = box28422_15_gram18_run64 := by decide +kernel

private theorem box28422_15_gram18_run : box28422_15_gram17_left.bind (run row28422Orientation.signs 91 0xb1a5b184849398b1b481ba51ba90b490b190b940a1b5b1a5b184b084b091b481ba51ba90b490b940b1a5b08484938193b091b481ba51b451ba90b490b94098a7b1a5b084a89384938193b091b471b451ba90b94098a7b1a5b084a89384935491b7819571b471b451ba90a190a94098a7b1a5b08475a3a893849381935491a091b78198719571b4715371b451b051ba90a190a940b1a5b084a07475a3819354915091b78198719571b4715371b451ba90974073407140) = box28422_15_gram18_run64 :=
  run_from_eq row28422Orientation.signs 32 59 0xb1a5b184849398b1b481ba51ba90b490b190b940a1b5b1a5b184b084b091b481ba51ba90b490b940b1a5b08484938193b091b481ba51b451ba90b490b94098a7b1a5b084a89384938193b091b471b451ba90b94098a7b1a5b084a89384935491b7819571b471b451ba90a190a94098a7b1a5b08475a3a893849381935491a091b78198719571b4715371b451b051ba90a190a940b1a5b084a07475a3819354915091b78198719571b4715371b451ba90974073407140 box28422_15_gram18_run0_eq (run_from_eq row28422Orientation.signs 32 27 0xb1a5b184849398b1b481ba51ba90b490b190b940a1b5b1a5b184b084b091b481ba51ba90b490b940b1a5b08484938193b091b481ba51b451ba90b490b94098a7b1a5b084a89384938193b091b471b451ba90b94098a7b1a5b084a89384935491b7819571b471b451ba90a190a94098a7b1a5b08475a3 box28422_15_gram18_run32_eq (box28422_15_gram18_run64_eq))

def box28422_15_gram18 : Tree 12 := .close 91 0xb1a5b184849398b1b481ba51ba90b490b190b940a1b5b1a5b184b084b091b481ba51ba90b490b940b1a5b08484938193b091b481ba51b451ba90b490b94098a7b1a5b084a89384938193b091b471b451ba90b94098a7b1a5b084a89384935491b7819571b471b451ba90a190a94098a7b1a5b08475a3a893849381935491a091b78198719571b4715371b451b051ba90a190a940b1a5b084a07475a3819354915091b78198719571b4715371b451ba90974073407140
private theorem box28422_15_gram18_checked : box28422_15_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram18_run (by decide +kernel)

private def box28422_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram17_right.bind (run row28422Orientation.signs 32 0x42a7429792a6a6b574a5ba7575a3a273a25375325491b78165215321ba9052969576b975b175b08452737632b78195716571b471547163715261b4517190a9402130921032106197a097b1a5718475a384932173b73276325491978195715371b261ba907190a940984081302130b398659763976197a097b1a5ba757184b084a974a074807475a3849381939783987321737692b7819781b4715371b451719092703270974073407320))).map Grid.toRows)
private def box28422_15_gram19_run0 : Option (Grid 12) := box28422_15_gram19_run0Rows.map Grid.ofRows
private theorem box28422_15_gram19_run0_eq : (box28422_15_gram17_right.bind (run row28422Orientation.signs 32 0x42a7429792a6a6b574a5ba7575a3a273a25375325491b78165215321ba9052969576b975b175b08452737632b78195716571b471547163715261b4517190a9402130921032106197a097b1a5718475a384932173b73276325491978195715371b261ba907190a940984081302130b398659763976197a097b1a5ba757184b084a974a074807475a3849381939783987321737692b7819781b4715371b451719092703270974073407320)) = box28422_15_gram19_run0 := by decide +kernel

private def box28422_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram19_run0.bind (run row28422Orientation.signs 32 0x42a7429792a6a6b574a5ba7575a3a273a25375325491b78165215321ba9052969576b975b175b08452737632b78195716571b471547163715261b4517190a9402130921032106197a097b1a5718475a384932173b73276325491978195715371b261ba907190a9409840))).map Grid.toRows)
private def box28422_15_gram19_run32 : Option (Grid 12) := box28422_15_gram19_run32Rows.map Grid.ofRows
private theorem box28422_15_gram19_run32_eq : (box28422_15_gram19_run0.bind (run row28422Orientation.signs 32 0x42a7429792a6a6b574a5ba7575a3a273a25375325491b78165215321ba9052969576b975b175b08452737632b78195716571b471547163715261b4517190a9402130921032106197a097b1a5718475a384932173b73276325491978195715371b261ba907190a9409840)) = box28422_15_gram19_run32 := by decide +kernel

private def box28422_15_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram19_run32.bind (run row28422Orientation.signs 21 0x42a7429792a6a6b574a5ba7575a3a273a25375325491b78165215321ba9052969576b975b175b0845273))).map Grid.toRows)
private def box28422_15_gram19_run64 : Option (Grid 12) := box28422_15_gram19_run64Rows.map Grid.ofRows
private theorem box28422_15_gram19_run64_eq : (box28422_15_gram19_run32.bind (run row28422Orientation.signs 21 0x42a7429792a6a6b574a5ba7575a3a273a25375325491b78165215321ba9052969576b975b175b0845273)) = box28422_15_gram19_run64 := by decide +kernel

private theorem box28422_15_gram19_run : box28422_15_gram17_right.bind (run row28422Orientation.signs 85 0x42a7429792a6a6b574a5ba7575a3a273a25375325491b78165215321ba9052969576b975b175b08452737632b78195716571b471547163715261b4517190a9402130921032106197a097b1a5718475a384932173b73276325491978195715371b261ba907190a940984081302130b398659763976197a097b1a5ba757184b084a974a074807475a3849381939783987321737692b7819781b4715371b451719092703270974073407320) = box28422_15_gram19_run64 :=
  run_from_eq row28422Orientation.signs 32 53 0x42a7429792a6a6b574a5ba7575a3a273a25375325491b78165215321ba9052969576b975b175b08452737632b78195716571b471547163715261b4517190a9402130921032106197a097b1a5718475a384932173b73276325491978195715371b261ba907190a940984081302130b398659763976197a097b1a5ba757184b084a974a074807475a3849381939783987321737692b7819781b4715371b451719092703270974073407320 box28422_15_gram19_run0_eq (run_from_eq row28422Orientation.signs 32 21 0x42a7429792a6a6b574a5ba7575a3a273a25375325491b78165215321ba9052969576b975b175b08452737632b78195716571b471547163715261b4517190a9402130921032106197a097b1a5718475a384932173b73276325491978195715371b261ba907190a9409840 box28422_15_gram19_run32_eq (box28422_15_gram19_run64_eq))

def box28422_15_gram19 : Tree 12 := .close 85 0x42a7429792a6a6b574a5ba7575a3a273a25375325491b78165215321ba9052969576b975b175b08452737632b78195716571b471547163715261b4517190a9402130921032106197a097b1a5718475a384932173b73276325491978195715371b261ba907190a940984081302130b398659763976197a097b1a5ba757184b084a974a074807475a3849381939783987321737692b7819781b4715371b451719092703270974073407320
private theorem box28422_15_gram19_checked : box28422_15_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram19_run (by decide +kernel)

def box28422_15_gram17 : Tree 12 := .split 32 0xb05163906072549150919571978171906190a940a097b1a57184a17475a384939283b083978198718270813075a4718480748493827398713270974073407140 0 7 (175982141581469) box28422_15_gram18 box28422_15_gram19
private theorem box28422_15_gram17_checked : box28422_15_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram17_run box28422_15_gram17_left_eq box28422_15_gram17_right_eq box28422_15_gram18_checked box28422_15_gram19_checked

private def box28422_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram16_right.bind (run row28422Orientation.signs 9 0x75a4549195a3b05163906190a94050a3a074))).map Grid.toRows)
private def box28422_15_gram20_run0 : Option (Grid 12) := box28422_15_gram20_run0Rows.map Grid.ofRows
private theorem box28422_15_gram20_run0_eq : (box28422_15_gram16_right.bind (run row28422Orientation.signs 9 0x75a4549195a3b05163906190a94050a3a074)) = box28422_15_gram20_run0 := by decide +kernel

private theorem box28422_15_gram20_run : box28422_15_gram16_right.bind (run row28422Orientation.signs 9 0x75a4549195a3b05163906190a94050a3a074) = box28422_15_gram20_run0 :=
  box28422_15_gram20_run0_eq

private def box28422_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram20_run0 0 0 0 7 (175982141581469) false).map Grid.toRows)
private def box28422_15_gram20_left : Option (Grid 12) := box28422_15_gram20_leftRows.map Grid.ofRows
private theorem box28422_15_gram20_left_eq : splitChild? row28422Orientation.signs box28422_15_gram20_run0 0 0 0 7 (175982141581469) false = box28422_15_gram20_left := by decide +kernel

private def box28422_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram20_run0 0 0 0 7 (175982141581469) true).map Grid.toRows)
private def box28422_15_gram20_right : Option (Grid 12) := box28422_15_gram20_rightRows.map Grid.ofRows
private theorem box28422_15_gram20_right_eq : splitChild? row28422Orientation.signs box28422_15_gram20_run0 0 0 0 7 (175982141581469) true = box28422_15_gram20_right := by decide +kernel

private def box28422_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram20_left.bind (run row28422Orientation.signs 32 0x951050a995b6a0955091b9719571657175a995b6b796b1a576326571b9a0ba90a94063a9a6976197a09775a37632b061b051a940a34063a9a6976197a097b1a550a360727632a091ba90a190a940a34063a9a697a097b0877692b78171909270327097407340))).map Grid.toRows)
private def box28422_15_gram21_run0 : Option (Grid 12) := box28422_15_gram21_run0Rows.map Grid.ofRows
private theorem box28422_15_gram21_run0_eq : (box28422_15_gram20_left.bind (run row28422Orientation.signs 32 0x951050a995b6a0955091b9719571657175a995b6b796b1a576326571b9a0ba90a94063a9a6976197a09775a37632b061b051a940a34063a9a6976197a097b1a550a360727632a091ba90a190a940a34063a9a697a097b0877692b78171909270327097407340)) = box28422_15_gram21_run0 := by decide +kernel

private def box28422_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram21_run0.bind (run row28422Orientation.signs 19 0x951050a995b6a0955091b9719571657175a995b6b796b1a576326571b9a0ba90a94063a9a697))).map Grid.toRows)
private def box28422_15_gram21_run32 : Option (Grid 12) := box28422_15_gram21_run32Rows.map Grid.ofRows
private theorem box28422_15_gram21_run32_eq : (box28422_15_gram21_run0.bind (run row28422Orientation.signs 19 0x951050a995b6a0955091b9719571657175a995b6b796b1a576326571b9a0ba90a94063a9a697)) = box28422_15_gram21_run32 := by decide +kernel

private theorem box28422_15_gram21_run : box28422_15_gram20_left.bind (run row28422Orientation.signs 51 0x951050a995b6a0955091b9719571657175a995b6b796b1a576326571b9a0ba90a94063a9a6976197a09775a37632b061b051a940a34063a9a6976197a097b1a550a360727632a091ba90a190a940a34063a9a697a097b0877692b78171909270327097407340) = box28422_15_gram21_run32 :=
  run_from_eq row28422Orientation.signs 32 19 0x951050a995b6a0955091b9719571657175a995b6b796b1a576326571b9a0ba90a94063a9a6976197a09775a37632b061b051a940a34063a9a6976197a097b1a550a360727632a091ba90a190a940a34063a9a697a097b0877692b78171909270327097407340 box28422_15_gram21_run0_eq (box28422_15_gram21_run32_eq)

def box28422_15_gram21 : Tree 12 := .close 51 0x951050a995b6a0955091b9719571657175a995b6b796b1a576326571b9a0ba90a94063a9a6976197a09775a37632b061b051a940a34063a9a6976197a097b1a550a360727632a091ba90a190a940a34063a9a697a097b0877692b78171909270327097407340
private theorem box28422_15_gram21_checked : box28422_15_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram21_run (by decide +kernel)

private def box28422_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram20_right.bind (run row28422Orientation.signs 32 0xb1a5ba90b084b451b1a5ba90b084b451b1a5ba90b084b4716371b451b0516197b1a57692549150919571ba90a1902130a07475a384939283b0838273217380739871719092703270974073407320))).map Grid.toRows)
private def box28422_15_gram22_run0 : Option (Grid 12) := box28422_15_gram22_run0Rows.map Grid.ofRows
private theorem box28422_15_gram22_run0_eq : (box28422_15_gram20_right.bind (run row28422Orientation.signs 32 0xb1a5ba90b084b451b1a5ba90b084b451b1a5ba90b084b4716371b451b0516197b1a57692549150919571ba90a1902130a07475a384939283b0838273217380739871719092703270974073407320)) = box28422_15_gram22_run0 := by decide +kernel

private def box28422_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram22_run0.bind (run row28422Orientation.signs 7 0xb1a5ba90b084b451b1a5ba90b084))).map Grid.toRows)
private def box28422_15_gram22_run32 : Option (Grid 12) := box28422_15_gram22_run32Rows.map Grid.ofRows
private theorem box28422_15_gram22_run32_eq : (box28422_15_gram22_run0.bind (run row28422Orientation.signs 7 0xb1a5ba90b084b451b1a5ba90b084)) = box28422_15_gram22_run32 := by decide +kernel

private theorem box28422_15_gram22_run : box28422_15_gram20_right.bind (run row28422Orientation.signs 39 0xb1a5ba90b084b451b1a5ba90b084b451b1a5ba90b084b4716371b451b0516197b1a57692549150919571ba90a1902130a07475a384939283b0838273217380739871719092703270974073407320) = box28422_15_gram22_run32 :=
  run_from_eq row28422Orientation.signs 32 7 0xb1a5ba90b084b451b1a5ba90b084b451b1a5ba90b084b4716371b451b0516197b1a57692549150919571ba90a1902130a07475a384939283b0838273217380739871719092703270974073407320 box28422_15_gram22_run0_eq (box28422_15_gram22_run32_eq)

private def box28422_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram22_run32 0 0 4 7 (-128678554366683) false).map Grid.toRows)
private def box28422_15_gram22_left : Option (Grid 12) := box28422_15_gram22_leftRows.map Grid.ofRows
private theorem box28422_15_gram22_left_eq : splitChild? row28422Orientation.signs box28422_15_gram22_run32 0 0 4 7 (-128678554366683) false = box28422_15_gram22_left := by decide +kernel

private def box28422_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram22_run32 0 0 4 7 (-128678554366683) true).map Grid.toRows)
private def box28422_15_gram22_right : Option (Grid 12) := box28422_15_gram22_rightRows.map Grid.ofRows
private theorem box28422_15_gram22_right_eq : splitChild? row28422Orientation.signs box28422_15_gram22_run32 0 0 4 7 (-128678554366683) true = box28422_15_gram22_right := by decide +kernel

private def box28422_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram22_left.bind (run row28422Orientation.signs 32 0x706276b1b781b190b91060a96197a6b5b1a5a195617575a4b0848493b072b73276325491b781b48195716571ba51ba90b49075a963a995b6b296a6b5b1a5b084b091b981b481b97195716571b471ba51b451ba9098a7a6976197b796b1a5b08475a3a8938493819392837632987154715371b451b9a0ba90a1908270a940a3406397b084a074807475a38493819376925491b97198719571b471b45192703270974073407140))).map Grid.toRows)
private def box28422_15_gram23_run0 : Option (Grid 12) := box28422_15_gram23_run0Rows.map Grid.ofRows
private theorem box28422_15_gram23_run0_eq : (box28422_15_gram22_left.bind (run row28422Orientation.signs 32 0x706276b1b781b190b91060a96197a6b5b1a5a195617575a4b0848493b072b73276325491b781b48195716571ba51ba90b49075a963a995b6b296a6b5b1a5b084b091b981b481b97195716571b471ba51b451ba9098a7a6976197b796b1a5b08475a3a8938493819392837632987154715371b451b9a0ba90a1908270a940a3406397b084a074807475a38493819376925491b97198719571b471b45192703270974073407140)) = box28422_15_gram23_run0 := by decide +kernel

private def box28422_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram23_run0.bind (run row28422Orientation.signs 32 0x706276b1b781b190b91060a96197a6b5b1a5a195617575a4b0848493b072b73276325491b781b48195716571ba51ba90b49075a963a995b6b296a6b5b1a5b084b091b981b481b97195716571b471ba51b451ba9098a7a6976197b796b1a5b08475a3a8938493))).map Grid.toRows)
private def box28422_15_gram23_run32 : Option (Grid 12) := box28422_15_gram23_run32Rows.map Grid.ofRows
private theorem box28422_15_gram23_run32_eq : (box28422_15_gram23_run0.bind (run row28422Orientation.signs 32 0x706276b1b781b190b91060a96197a6b5b1a5a195617575a4b0848493b072b73276325491b781b48195716571ba51ba90b49075a963a995b6b296a6b5b1a5b084b091b981b481b97195716571b471ba51b451ba9098a7a6976197b796b1a5b08475a3a8938493)) = box28422_15_gram23_run32 := by decide +kernel

private def box28422_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram23_run32.bind (run row28422Orientation.signs 19 0x706276b1b781b190b91060a96197a6b5b1a5a195617575a4b0848493b072b73276325491b781))).map Grid.toRows)
private def box28422_15_gram23_run64 : Option (Grid 12) := box28422_15_gram23_run64Rows.map Grid.ofRows
private theorem box28422_15_gram23_run64_eq : (box28422_15_gram23_run32.bind (run row28422Orientation.signs 19 0x706276b1b781b190b91060a96197a6b5b1a5a195617575a4b0848493b072b73276325491b781)) = box28422_15_gram23_run64 := by decide +kernel

private theorem box28422_15_gram23_run : box28422_15_gram22_left.bind (run row28422Orientation.signs 83 0x706276b1b781b190b91060a96197a6b5b1a5a195617575a4b0848493b072b73276325491b781b48195716571ba51ba90b49075a963a995b6b296a6b5b1a5b084b091b981b481b97195716571b471ba51b451ba9098a7a6976197b796b1a5b08475a3a8938493819392837632987154715371b451b9a0ba90a1908270a940a3406397b084a074807475a38493819376925491b97198719571b471b45192703270974073407140) = box28422_15_gram23_run64 :=
  run_from_eq row28422Orientation.signs 32 51 0x706276b1b781b190b91060a96197a6b5b1a5a195617575a4b0848493b072b73276325491b781b48195716571ba51ba90b49075a963a995b6b296a6b5b1a5b084b091b981b481b97195716571b471ba51b451ba9098a7a6976197b796b1a5b08475a3a8938493819392837632987154715371b451b9a0ba90a1908270a940a3406397b084a074807475a38493819376925491b97198719571b471b45192703270974073407140 box28422_15_gram23_run0_eq (run_from_eq row28422Orientation.signs 32 19 0x706276b1b781b190b91060a96197a6b5b1a5a195617575a4b0848493b072b73276325491b781b48195716571ba51ba90b49075a963a995b6b296a6b5b1a5b084b091b981b481b97195716571b471ba51b451ba9098a7a6976197b796b1a5b08475a3a8938493 box28422_15_gram23_run32_eq (box28422_15_gram23_run64_eq))

def box28422_15_gram23 : Tree 12 := .close 83 0x706276b1b781b190b91060a96197a6b5b1a5a195617575a4b0848493b072b73276325491b781b48195716571ba51ba90b49075a963a995b6b296a6b5b1a5b084b091b981b481b97195716571b471ba51b451ba9098a7a6976197b796b1a5b08475a3a8938493819392837632987154715371b451b9a0ba90a1908270a940a3406397b084a074807475a38493819376925491b97198719571b471b45192703270974073407140
private theorem box28422_15_gram23_checked : box28422_15_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram23_run (by decide +kernel)

private def box28422_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram22_right.bind (run row28422Orientation.signs 32 0x21b882a721b6b2969276b1a5ba95a195ba7575a4a2537632753282b154915391b781b9719571ba9075a963a995b6b29652969276b1a552a3b091b981b781b9719571657153715261b061ba51a651ba90a697659761976097b796b1a575a3a893a2737632b971b051ba90a190a940a34021306397a297b084a074849321738073509198719571b4715371b451762192703270974073407140))).map Grid.toRows)
private def box28422_15_gram24_run0 : Option (Grid 12) := box28422_15_gram24_run0Rows.map Grid.ofRows
private theorem box28422_15_gram24_run0_eq : (box28422_15_gram22_right.bind (run row28422Orientation.signs 32 0x21b882a721b6b2969276b1a5ba95a195ba7575a4a2537632753282b154915391b781b9719571ba9075a963a995b6b29652969276b1a552a3b091b981b781b9719571657153715261b061ba51a651ba90a697659761976097b796b1a575a3a893a2737632b971b051ba90a190a940a34021306397a297b084a074849321738073509198719571b4715371b451762192703270974073407140)) = box28422_15_gram24_run0 := by decide +kernel

private def box28422_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram24_run0.bind (run row28422Orientation.signs 32 0x21b882a721b6b2969276b1a5ba95a195ba7575a4a2537632753282b154915391b781b9719571ba9075a963a995b6b29652969276b1a552a3b091b981b781b9719571657153715261b061ba51a651ba90a697659761976097))).map Grid.toRows)
private def box28422_15_gram24_run32 : Option (Grid 12) := box28422_15_gram24_run32Rows.map Grid.ofRows
private theorem box28422_15_gram24_run32_eq : (box28422_15_gram24_run0.bind (run row28422Orientation.signs 32 0x21b882a721b6b2969276b1a5ba95a195ba7575a4a2537632753282b154915391b781b9719571ba9075a963a995b6b29652969276b1a552a3b091b981b781b9719571657153715261b061ba51a651ba90a697659761976097)) = box28422_15_gram24_run32 := by decide +kernel

private def box28422_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram24_run32.bind (run row28422Orientation.signs 12 0x21b882a721b6b2969276b1a5ba95a195ba7575a4a2537632))).map Grid.toRows)
private def box28422_15_gram24_run64 : Option (Grid 12) := box28422_15_gram24_run64Rows.map Grid.ofRows
private theorem box28422_15_gram24_run64_eq : (box28422_15_gram24_run32.bind (run row28422Orientation.signs 12 0x21b882a721b6b2969276b1a5ba95a195ba7575a4a2537632)) = box28422_15_gram24_run64 := by decide +kernel

private theorem box28422_15_gram24_run : box28422_15_gram22_right.bind (run row28422Orientation.signs 76 0x21b882a721b6b2969276b1a5ba95a195ba7575a4a2537632753282b154915391b781b9719571ba9075a963a995b6b29652969276b1a552a3b091b981b781b9719571657153715261b061ba51a651ba90a697659761976097b796b1a575a3a893a2737632b971b051ba90a190a940a34021306397a297b084a074849321738073509198719571b4715371b451762192703270974073407140) = box28422_15_gram24_run64 :=
  run_from_eq row28422Orientation.signs 32 44 0x21b882a721b6b2969276b1a5ba95a195ba7575a4a2537632753282b154915391b781b9719571ba9075a963a995b6b29652969276b1a552a3b091b981b781b9719571657153715261b061ba51a651ba90a697659761976097b796b1a575a3a893a2737632b971b051ba90a190a940a34021306397a297b084a074849321738073509198719571b4715371b451762192703270974073407140 box28422_15_gram24_run0_eq (run_from_eq row28422Orientation.signs 32 12 0x21b882a721b6b2969276b1a5ba95a195ba7575a4a2537632753282b154915391b781b9719571ba9075a963a995b6b29652969276b1a552a3b091b981b781b9719571657153715261b061ba51a651ba90a697659761976097 box28422_15_gram24_run32_eq (box28422_15_gram24_run64_eq))

def box28422_15_gram24 : Tree 12 := .close 76 0x21b882a721b6b2969276b1a5ba95a195ba7575a4a2537632753282b154915391b781b9719571ba9075a963a995b6b29652969276b1a552a3b091b981b781b9719571657153715261b061ba51a651ba90a697659761976097b796b1a575a3a893a2737632b971b051ba90a190a940a34021306397a297b084a074849321738073509198719571b4715371b451762192703270974073407140
private theorem box28422_15_gram24_checked : box28422_15_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram24_run (by decide +kernel)

def box28422_15_gram22 : Tree 12 := .split 39 0xb1a5ba90b084b451b1a5ba90b084b451b1a5ba90b084b4716371b451b0516197b1a57692549150919571ba90a1902130a07475a384939283b0838273217380739871719092703270974073407320 4 7 (-128678554366683) box28422_15_gram23 box28422_15_gram24
private theorem box28422_15_gram22_checked : box28422_15_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram22_run box28422_15_gram22_left_eq box28422_15_gram22_right_eq box28422_15_gram23_checked box28422_15_gram24_checked

def box28422_15_gram20 : Tree 12 := .split 9 0x75a4549195a3b05163906190a94050a3a074 0 7 (175982141581469) box28422_15_gram21 box28422_15_gram22
private theorem box28422_15_gram20_checked : box28422_15_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram20_run box28422_15_gram20_left_eq box28422_15_gram20_right_eq box28422_15_gram21_checked box28422_15_gram22_checked

def box28422_15_gram16 : Tree 12 := .split 22 0xa097a940a09797817190a940a0979781a041a1907190a940a09797817190a940a097a094a974978171909740 4 7 (-137569493931845) box28422_15_gram17 box28422_15_gram20
private theorem box28422_15_gram16_checked : box28422_15_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram16_run box28422_15_gram16_left_eq box28422_15_gram16_right_eq box28422_15_gram17_checked box28422_15_gram20_checked

private def box28422_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram15_right.bind (run row28422Orientation.signs 11 0x61202173719021305210807497833270974073407320))).map Grid.toRows)
private def box28422_15_gram25_run0 : Option (Grid 12) := box28422_15_gram25_run0Rows.map Grid.ofRows
private theorem box28422_15_gram25_run0_eq : (box28422_15_gram15_right.bind (run row28422Orientation.signs 11 0x61202173719021305210807497833270974073407320)) = box28422_15_gram25_run0 := by decide +kernel

private theorem box28422_15_gram25_run : box28422_15_gram15_right.bind (run row28422Orientation.signs 11 0x61202173719021305210807497833270974073407320) = box28422_15_gram25_run0 :=
  box28422_15_gram25_run0_eq

private def box28422_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram25_run0 0 0 4 7 (-137569493931845) false).map Grid.toRows)
private def box28422_15_gram25_left : Option (Grid 12) := box28422_15_gram25_leftRows.map Grid.ofRows
private theorem box28422_15_gram25_left_eq : splitChild? row28422Orientation.signs box28422_15_gram25_run0 0 0 4 7 (-137569493931845) false = box28422_15_gram25_left := by decide +kernel

private def box28422_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram25_run0 0 0 4 7 (-137569493931845) true).map Grid.toRows)
private def box28422_15_gram25_right : Option (Grid 12) := box28422_15_gram25_rightRows.map Grid.ofRows
private theorem box28422_15_gram25_right_eq : splitChild? row28422Orientation.signs box28422_15_gram25_run0 0 0 4 7 (-137569493931845) true = box28422_15_gram25_right := by decide +kernel

private def box28422_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram25_left.bind (run row28422Orientation.signs 1 0x7043))).map Grid.toRows)
private def box28422_15_gram26_run0 : Option (Grid 12) := box28422_15_gram26_run0Rows.map Grid.ofRows
private theorem box28422_15_gram26_run0_eq : (box28422_15_gram25_left.bind (run row28422Orientation.signs 1 0x7043)) = box28422_15_gram26_run0 := by decide +kernel

private theorem box28422_15_gram26_run : box28422_15_gram25_left.bind (run row28422Orientation.signs 1 0x7043) = box28422_15_gram26_run0 :=
  box28422_15_gram26_run0_eq

def box28422_15_gram26 : Tree 12 := .close 1 0x7043
private theorem box28422_15_gram26_checked : box28422_15_gram26.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram26_run (by decide +kernel)

private def box28422_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram25_right.bind (run row28422Orientation.signs 5 0x759095a392838271a974))).map Grid.toRows)
private def box28422_15_gram27_run0 : Option (Grid 12) := box28422_15_gram27_run0Rows.map Grid.ofRows
private theorem box28422_15_gram27_run0_eq : (box28422_15_gram25_right.bind (run row28422Orientation.signs 5 0x759095a392838271a974)) = box28422_15_gram27_run0 := by decide +kernel

private theorem box28422_15_gram27_run : box28422_15_gram25_right.bind (run row28422Orientation.signs 5 0x759095a392838271a974) = box28422_15_gram27_run0 :=
  box28422_15_gram27_run0_eq

private def box28422_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram27_run0 0 0 0 7 (198459952293449) false).map Grid.toRows)
private def box28422_15_gram27_left : Option (Grid 12) := box28422_15_gram27_leftRows.map Grid.ofRows
private theorem box28422_15_gram27_left_eq : splitChild? row28422Orientation.signs box28422_15_gram27_run0 0 0 0 7 (198459952293449) false = box28422_15_gram27_left := by decide +kernel

private def box28422_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram27_run0 0 0 0 7 (198459952293449) true).map Grid.toRows)
private def box28422_15_gram27_right : Option (Grid 12) := box28422_15_gram27_rightRows.map Grid.ofRows
private theorem box28422_15_gram27_right_eq : splitChild? row28422Orientation.signs box28422_15_gram27_run0 0 0 0 7 (198459952293449) true = box28422_15_gram27_right := by decide +kernel

private def box28422_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram27_left.bind (run row28422Orientation.signs 29 0x60727642649064976072b432b05176214210619750919571423176217130213042106197a09775a3978321737692719092703270974073407130))).map Grid.toRows)
private def box28422_15_gram28_run0 : Option (Grid 12) := box28422_15_gram28_run0Rows.map Grid.ofRows
private theorem box28422_15_gram28_run0_eq : (box28422_15_gram27_left.bind (run row28422Orientation.signs 29 0x60727642649064976072b432b05176214210619750919571423176217130213042106197a09775a3978321737692719092703270974073407130)) = box28422_15_gram28_run0 := by decide +kernel

private theorem box28422_15_gram28_run : box28422_15_gram27_left.bind (run row28422Orientation.signs 29 0x60727642649064976072b432b05176214210619750919571423176217130213042106197a09775a3978321737692719092703270974073407130) = box28422_15_gram28_run0 :=
  box28422_15_gram28_run0_eq

private def box28422_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram28_run0 0 0 4 7 (-128678554366683) false).map Grid.toRows)
private def box28422_15_gram28_left : Option (Grid 12) := box28422_15_gram28_leftRows.map Grid.ofRows
private theorem box28422_15_gram28_left_eq : splitChild? row28422Orientation.signs box28422_15_gram28_run0 0 0 4 7 (-128678554366683) false = box28422_15_gram28_left := by decide +kernel

private def box28422_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram28_run0 0 0 4 7 (-128678554366683) true).map Grid.toRows)
private def box28422_15_gram28_right : Option (Grid 12) := box28422_15_gram28_rightRows.map Grid.ofRows
private theorem box28422_15_gram28_right_eq : splitChild? row28422Orientation.signs box28422_15_gram28_run0 0 0 4 7 (-128678554366683) true = box28422_15_gram28_right := by decide +kernel

private def box28422_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram28_left.bind (run row28422Orientation.signs 32 0x21b8b296b1a5a174b98392832173b352537192718271b2615261ba90a190719097407340823021303210b0986197a097b187b7967194b084a974807475a352a3849381939873a27352732173974376427032b4715371649042703270974073407140))).map Grid.toRows)
private def box28422_15_gram29_run0 : Option (Grid 12) := box28422_15_gram29_run0Rows.map Grid.ofRows
private theorem box28422_15_gram29_run0_eq : (box28422_15_gram28_left.bind (run row28422Orientation.signs 32 0x21b8b296b1a5a174b98392832173b352537192718271b2615261ba90a190719097407340823021303210b0986197a097b187b7967194b084a974807475a352a3849381939873a27352732173974376427032b4715371649042703270974073407140)) = box28422_15_gram29_run0 := by decide +kernel

private def box28422_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram29_run0.bind (run row28422Orientation.signs 17 0x21b8b296b1a5a174b98392832173b352537192718271b2615261ba90a19071909740))).map Grid.toRows)
private def box28422_15_gram29_run32 : Option (Grid 12) := box28422_15_gram29_run32Rows.map Grid.ofRows
private theorem box28422_15_gram29_run32_eq : (box28422_15_gram29_run0.bind (run row28422Orientation.signs 17 0x21b8b296b1a5a174b98392832173b352537192718271b2615261ba90a19071909740)) = box28422_15_gram29_run32 := by decide +kernel

private theorem box28422_15_gram29_run : box28422_15_gram28_left.bind (run row28422Orientation.signs 49 0x21b8b296b1a5a174b98392832173b352537192718271b2615261ba90a190719097407340823021303210b0986197a097b187b7967194b084a974807475a352a3849381939873a27352732173974376427032b4715371649042703270974073407140) = box28422_15_gram29_run32 :=
  run_from_eq row28422Orientation.signs 32 17 0x21b8b296b1a5a174b98392832173b352537192718271b2615261ba90a190719097407340823021303210b0986197a097b187b7967194b084a974807475a352a3849381939873a27352732173974376427032b4715371649042703270974073407140 box28422_15_gram29_run0_eq (box28422_15_gram29_run32_eq)

def box28422_15_gram29 : Tree 12 := .close 49 0x21b8b296b1a5a174b98392832173b352537192718271b2615261ba90a190719097407340823021303210b0986197a097b187b7967194b084a974807475a352a3849381939873a27352732173974376427032b4715371649042703270974073407140
private theorem box28422_15_gram29_checked : box28422_15_gram29.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram29_run (by decide +kernel)

private def box28422_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram28_right.bind (run row28422Orientation.signs 32 0xb162b27121b86197b296b1a5928382737632b981b78163718271ba902130921032106197b1a5b084b9837632b091b4716371b761b451b321ba9021306197b296b1a5b08484937632b091b4716371b451b921ba9092103210b1a5b0629871b261b061b9a0ba90213061976097b1a5b08460727632b4326371b051b9a0ba90a190a940421032106197b084a07484938193217376425491509198719571b4716490427097407140))).map Grid.toRows)
private def box28422_15_gram30_run0 : Option (Grid 12) := box28422_15_gram30_run0Rows.map Grid.ofRows
private theorem box28422_15_gram30_run0_eq : (box28422_15_gram28_right.bind (run row28422Orientation.signs 32 0xb162b27121b86197b296b1a5928382737632b981b78163718271ba902130921032106197b1a5b084b9837632b091b4716371b761b451b321ba9021306197b296b1a5b08484937632b091b4716371b451b921ba9092103210b1a5b0629871b261b061b9a0ba90213061976097b1a5b08460727632b4326371b051b9a0ba90a190a940421032106197b084a07484938193217376425491509198719571b4716490427097407140)) = box28422_15_gram30_run0 := by decide +kernel

private def box28422_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram30_run0.bind (run row28422Orientation.signs 32 0xb162b27121b86197b296b1a5928382737632b981b78163718271ba902130921032106197b1a5b084b9837632b091b4716371b761b451b321ba9021306197b296b1a5b08484937632b091b4716371b451b921ba9092103210b1a5b0629871b261b061b9a0ba90))).map Grid.toRows)
private def box28422_15_gram30_run32 : Option (Grid 12) := box28422_15_gram30_run32Rows.map Grid.ofRows
private theorem box28422_15_gram30_run32_eq : (box28422_15_gram30_run0.bind (run row28422Orientation.signs 32 0xb162b27121b86197b296b1a5928382737632b981b78163718271ba902130921032106197b1a5b084b9837632b091b4716371b761b451b321ba9021306197b296b1a5b08484937632b091b4716371b451b921ba9092103210b1a5b0629871b261b061b9a0ba90)) = box28422_15_gram30_run32 := by decide +kernel

private def box28422_15_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram30_run32.bind (run row28422Orientation.signs 19 0xb162b27121b86197b296b1a5928382737632b981b78163718271ba902130921032106197b1a5))).map Grid.toRows)
private def box28422_15_gram30_run64 : Option (Grid 12) := box28422_15_gram30_run64Rows.map Grid.ofRows
private theorem box28422_15_gram30_run64_eq : (box28422_15_gram30_run32.bind (run row28422Orientation.signs 19 0xb162b27121b86197b296b1a5928382737632b981b78163718271ba902130921032106197b1a5)) = box28422_15_gram30_run64 := by decide +kernel

private theorem box28422_15_gram30_run : box28422_15_gram28_right.bind (run row28422Orientation.signs 83 0xb162b27121b86197b296b1a5928382737632b981b78163718271ba902130921032106197b1a5b084b9837632b091b4716371b761b451b321ba9021306197b296b1a5b08484937632b091b4716371b451b921ba9092103210b1a5b0629871b261b061b9a0ba90213061976097b1a5b08460727632b4326371b051b9a0ba90a190a940421032106197b084a07484938193217376425491509198719571b4716490427097407140) = box28422_15_gram30_run64 :=
  run_from_eq row28422Orientation.signs 32 51 0xb162b27121b86197b296b1a5928382737632b981b78163718271ba902130921032106197b1a5b084b9837632b091b4716371b761b451b321ba9021306197b296b1a5b08484937632b091b4716371b451b921ba9092103210b1a5b0629871b261b061b9a0ba90213061976097b1a5b08460727632b4326371b051b9a0ba90a190a940421032106197b084a07484938193217376425491509198719571b4716490427097407140 box28422_15_gram30_run0_eq (run_from_eq row28422Orientation.signs 32 19 0xb162b27121b86197b296b1a5928382737632b981b78163718271ba902130921032106197b1a5b084b9837632b091b4716371b761b451b321ba9021306197b296b1a5b08484937632b091b4716371b451b921ba9092103210b1a5b0629871b261b061b9a0ba90 box28422_15_gram30_run32_eq (box28422_15_gram30_run64_eq))

def box28422_15_gram30 : Tree 12 := .close 83 0xb162b27121b86197b296b1a5928382737632b981b78163718271ba902130921032106197b1a5b084b9837632b091b4716371b761b451b321ba9021306197b296b1a5b08484937632b091b4716371b451b921ba9092103210b1a5b0629871b261b061b9a0ba90213061976097b1a5b08460727632b4326371b051b9a0ba90a190a940421032106197b084a07484938193217376425491509198719571b4716490427097407140
private theorem box28422_15_gram30_checked : box28422_15_gram30.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram30_run (by decide +kernel)

def box28422_15_gram28 : Tree 12 := .split 29 0x60727642649064976072b432b05176214210619750919571423176217130213042106197a09775a3978321737692719092703270974073407130 4 7 (-128678554366683) box28422_15_gram29 box28422_15_gram30
private theorem box28422_15_gram28_checked : box28422_15_gram28.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram28_run box28422_15_gram28_left_eq box28422_15_gram28_right_eq box28422_15_gram29_checked box28422_15_gram30_checked

private def box28422_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram27_right.bind (run row28422Orientation.signs 2 0x70437320))).map Grid.toRows)
private def box28422_15_gram31_run0 : Option (Grid 12) := box28422_15_gram31_run0Rows.map Grid.ofRows
private theorem box28422_15_gram31_run0_eq : (box28422_15_gram27_right.bind (run row28422Orientation.signs 2 0x70437320)) = box28422_15_gram31_run0 := by decide +kernel

private theorem box28422_15_gram31_run : box28422_15_gram27_right.bind (run row28422Orientation.signs 2 0x70437320) = box28422_15_gram31_run0 :=
  box28422_15_gram31_run0_eq

def box28422_15_gram31 : Tree 12 := .close 2 0x70437320
private theorem box28422_15_gram31_checked : box28422_15_gram31.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram31_run (by decide +kernel)

def box28422_15_gram27 : Tree 12 := .split 5 0x759095a392838271a974 0 7 (198459952293449) box28422_15_gram28 box28422_15_gram31
private theorem box28422_15_gram27_checked : box28422_15_gram27.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram27_run box28422_15_gram27_left_eq box28422_15_gram27_right_eq box28422_15_gram28_checked box28422_15_gram31_checked

def box28422_15_gram25 : Tree 12 := .split 11 0x61202173719021305210807497833270974073407320 4 7 (-137569493931845) box28422_15_gram26 box28422_15_gram27
private theorem box28422_15_gram25_checked : box28422_15_gram25.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram25_run box28422_15_gram25_left_eq box28422_15_gram25_right_eq box28422_15_gram26_checked box28422_15_gram27_checked

def box28422_15_gram15 : Tree 12 := .split 1 0x7184 0 7 (187221046937459) box28422_15_gram16 box28422_15_gram25
private theorem box28422_15_gram15_checked : box28422_15_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram15_run box28422_15_gram15_left_eq box28422_15_gram15_right_eq box28422_15_gram16_checked box28422_15_gram25_checked

def box28422_15_gram13 : Tree 12 := .split 0 0x0 4 7 (-155351373062169) box28422_15_gram14 box28422_15_gram15
theorem box28422_15_gram13_checked : box28422_15_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram13_run box28422_15_gram13_left_eq box28422_15_gram13_right_eq box28422_15_gram14_checked box28422_15_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
