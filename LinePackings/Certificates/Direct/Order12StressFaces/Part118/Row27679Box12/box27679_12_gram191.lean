module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram181_right.bind (run row27679Orientation.signs 10 0xb57175a3a387a0877031a8b7a397b78197417341))).map Grid.toRows)
private def box27679_12_gram191_run0 : Option (Grid 12) := box27679_12_gram191_run0Rows.map Grid.ofRows
private theorem box27679_12_gram191_run0_eq : (box27679_12_gram181_right.bind (run row27679Orientation.signs 10 0xb57175a3a387a0877031a8b7a397b78197417341)) = box27679_12_gram191_run0 := by decide +kernel

private theorem box27679_12_gram191_run : box27679_12_gram181_right.bind (run row27679Orientation.signs 10 0xb57175a3a387a0877031a8b7a397b78197417341) = box27679_12_gram191_run0 :=
  box27679_12_gram191_run0_eq

private def box27679_12_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram191_run0 0 0 3 4 (141183589223324) false).map Grid.toRows)
private def box27679_12_gram191_left : Option (Grid 12) := box27679_12_gram191_leftRows.map Grid.ofRows
private theorem box27679_12_gram191_left_eq : splitChild? row27679Orientation.signs box27679_12_gram191_run0 0 0 3 4 (141183589223324) false = box27679_12_gram191_left := by decide +kernel

private def box27679_12_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram191_run0 0 0 3 4 (141183589223324) true).map Grid.toRows)
private def box27679_12_gram191_right : Option (Grid 12) := box27679_12_gram191_rightRows.map Grid.ofRows
private theorem box27679_12_gram191_right_eq : splitChild? row27679Orientation.signs box27679_12_gram191_run0 0 0 3 4 (141183589223324) true = box27679_12_gram191_right := by decide +kernel

private def box27679_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram191_left.bind (run row27679Orientation.signs 32 0xb781b18484a7a471a490a187a073a871a3976197a097a387a187a895a174a9737632957185719741a4903270984085baa097a387b1938173a073984391439043734170414031))).map Grid.toRows)
private def box27679_12_gram192_run0 : Option (Grid 12) := box27679_12_gram192_run0Rows.map Grid.ofRows
private theorem box27679_12_gram192_run0_eq : (box27679_12_gram191_left.bind (run row27679Orientation.signs 32 0xb781b18484a7a471a490a187a073a871a3976197a097a387a187a895a174a9737632957185719741a4903270984085baa097a387b1938173a073984391439043734170414031)) = box27679_12_gram192_run0 := by decide +kernel

private def box27679_12_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram192_run0.bind (run row27679Orientation.signs 3 0xb781b18484a7))).map Grid.toRows)
private def box27679_12_gram192_run32 : Option (Grid 12) := box27679_12_gram192_run32Rows.map Grid.ofRows
private theorem box27679_12_gram192_run32_eq : (box27679_12_gram192_run0.bind (run row27679Orientation.signs 3 0xb781b18484a7)) = box27679_12_gram192_run32 := by decide +kernel

private theorem box27679_12_gram192_run : box27679_12_gram191_left.bind (run row27679Orientation.signs 35 0xb781b18484a7a471a490a187a073a871a3976197a097a387a187a895a174a9737632957185719741a4903270984085baa097a387b1938173a073984391439043734170414031) = box27679_12_gram192_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0xb781b18484a7a471a490a187a073a871a3976197a097a387a187a895a174a9737632957185719741a4903270984085baa097a387b1938173a073984391439043734170414031 box27679_12_gram192_run0_eq (box27679_12_gram192_run32_eq)

private def box27679_12_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram192_run32 0 0 1 7 (-66533260638292) false).map Grid.toRows)
private def box27679_12_gram192_left : Option (Grid 12) := box27679_12_gram192_leftRows.map Grid.ofRows
private theorem box27679_12_gram192_left_eq : splitChild? row27679Orientation.signs box27679_12_gram192_run32 0 0 1 7 (-66533260638292) false = box27679_12_gram192_left := by decide +kernel

private def box27679_12_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram192_run32 0 0 1 7 (-66533260638292) true).map Grid.toRows)
private def box27679_12_gram192_right : Option (Grid 12) := box27679_12_gram192_rightRows.map Grid.ofRows
private theorem box27679_12_gram192_right_eq : splitChild? row27679Orientation.signs box27679_12_gram192_run32 0 0 1 7 (-66533260638292) true = box27679_12_gram192_right := by decide +kernel

private def box27679_12_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram192_left.bind (run row27679Orientation.signs 32 0x208686b480b460b4b084b06480736072706276818671827182616431b690b49064902160b640762060b984a7619761a5b084a174b064a673607276327681b671867164716431b490a490327084a76197a09761a5b084a174a67380737632a4717031b490a490327086b9a397a097a187a087b0848193b0839873817380739871b671974173417041))).map Grid.toRows)
private def box27679_12_gram193_run0 : Option (Grid 12) := box27679_12_gram193_run0Rows.map Grid.ofRows
private theorem box27679_12_gram193_run0_eq : (box27679_12_gram192_left.bind (run row27679Orientation.signs 32 0x208686b480b460b4b084b06480736072706276818671827182616431b690b49064902160b640762060b984a7619761a5b084a174b064a673607276327681b671867164716431b490a490327084a76197a09761a5b084a174a67380737632a4717031b490a490327086b9a397a097a187a087b0848193b0839873817380739871b671974173417041)) = box27679_12_gram193_run0 := by decide +kernel

private def box27679_12_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram193_run0.bind (run row27679Orientation.signs 32 0x208686b480b460b4b084b06480736072706276818671827182616431b690b49064902160b640762060b984a7619761a5b084a174b064a673607276327681b671867164716431b490))).map Grid.toRows)
private def box27679_12_gram193_run32 : Option (Grid 12) := box27679_12_gram193_run32Rows.map Grid.ofRows
private theorem box27679_12_gram193_run32_eq : (box27679_12_gram193_run0.bind (run row27679Orientation.signs 32 0x208686b480b460b4b084b06480736072706276818671827182616431b690b49064902160b640762060b984a7619761a5b084a174b064a673607276327681b671867164716431b490)) = box27679_12_gram193_run32 := by decide +kernel

private def box27679_12_gram193_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram193_run32.bind (run row27679Orientation.signs 4 0x208686b480b460b4))).map Grid.toRows)
private def box27679_12_gram193_run64 : Option (Grid 12) := box27679_12_gram193_run64Rows.map Grid.ofRows
private theorem box27679_12_gram193_run64_eq : (box27679_12_gram193_run32.bind (run row27679Orientation.signs 4 0x208686b480b460b4)) = box27679_12_gram193_run64 := by decide +kernel

private theorem box27679_12_gram193_run : box27679_12_gram192_left.bind (run row27679Orientation.signs 68 0x208686b480b460b4b084b06480736072706276818671827182616431b690b49064902160b640762060b984a7619761a5b084a174b064a673607276327681b671867164716431b490a490327084a76197a09761a5b084a174a67380737632a4717031b490a490327086b9a397a097a187a087b0848193b0839873817380739871b671974173417041) = box27679_12_gram193_run64 :=
  run_from_eq row27679Orientation.signs 32 36 0x208686b480b460b4b084b06480736072706276818671827182616431b690b49064902160b640762060b984a7619761a5b084a174b064a673607276327681b671867164716431b490a490327084a76197a09761a5b084a174a67380737632a4717031b490a490327086b9a397a097a187a087b0848193b0839873817380739871b671974173417041 box27679_12_gram193_run0_eq (run_from_eq row27679Orientation.signs 32 4 0x208686b480b460b4b084b06480736072706276818671827182616431b690b49064902160b640762060b984a7619761a5b084a174b064a673607276327681b671867164716431b490 box27679_12_gram193_run32_eq (box27679_12_gram193_run64_eq))

def box27679_12_gram193 : Tree 12 := .close 68 0x208686b480b460b4b084b06480736072706276818671827182616431b690b49064902160b640762060b984a7619761a5b084a174b064a673607276327681b671867164716431b490a490327084a76197a09761a5b084a174a67380737632a4717031b490a490327086b9a397a097a187a087b0848193b0839873817380739871b671974173417041
private theorem box27679_12_gram193_checked : box27679_12_gram193.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram192_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram193_run (by decide +kernel)

private def box27679_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram192_right.bind (run row27679Orientation.signs 32 0xb281827182b0b2a0b1902160b140813082ba80b960b96197b296b096a09661a5b684b084b0646083a67398436072763276818671647163716431b4909270327084a7619792a661a5b084a174a973a673a2738073a6537632a4715341703192a0b490a490327086b984a7a397a097a387a187a087b0848193b0839873817380739871b671a4715471974173417041))).map Grid.toRows)
private def box27679_12_gram194_run0 : Option (Grid 12) := box27679_12_gram194_run0Rows.map Grid.ofRows
private theorem box27679_12_gram194_run0_eq : (box27679_12_gram192_right.bind (run row27679Orientation.signs 32 0xb281827182b0b2a0b1902160b140813082ba80b960b96197b296b096a09661a5b684b084b0646083a67398436072763276818671647163716431b4909270327084a7619792a661a5b084a174a973a673a2738073a6537632a4715341703192a0b490a490327086b984a7a397a097a387a187a087b0848193b0839873817380739871b671a4715471974173417041)) = box27679_12_gram194_run0 := by decide +kernel

private def box27679_12_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram194_run0.bind (run row27679Orientation.signs 32 0xb281827182b0b2a0b1902160b140813082ba80b960b96197b296b096a09661a5b684b084b0646083a67398436072763276818671647163716431b4909270327084a7619792a661a5b084a174a973))).map Grid.toRows)
private def box27679_12_gram194_run32 : Option (Grid 12) := box27679_12_gram194_run32Rows.map Grid.ofRows
private theorem box27679_12_gram194_run32_eq : (box27679_12_gram194_run0.bind (run row27679Orientation.signs 32 0xb281827182b0b2a0b1902160b140813082ba80b960b96197b296b096a09661a5b684b084b0646083a67398436072763276818671647163716431b4909270327084a7619792a661a5b084a174a973)) = box27679_12_gram194_run32 := by decide +kernel

private def box27679_12_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram194_run32.bind (run row27679Orientation.signs 7 0xb281827182b0b2a0b1902160b140))).map Grid.toRows)
private def box27679_12_gram194_run64 : Option (Grid 12) := box27679_12_gram194_run64Rows.map Grid.ofRows
private theorem box27679_12_gram194_run64_eq : (box27679_12_gram194_run32.bind (run row27679Orientation.signs 7 0xb281827182b0b2a0b1902160b140)) = box27679_12_gram194_run64 := by decide +kernel

private theorem box27679_12_gram194_run : box27679_12_gram192_right.bind (run row27679Orientation.signs 71 0xb281827182b0b2a0b1902160b140813082ba80b960b96197b296b096a09661a5b684b084b0646083a67398436072763276818671647163716431b4909270327084a7619792a661a5b084a174a973a673a2738073a6537632a4715341703192a0b490a490327086b984a7a397a097a387a187a087b0848193b0839873817380739871b671a4715471974173417041) = box27679_12_gram194_run64 :=
  run_from_eq row27679Orientation.signs 32 39 0xb281827182b0b2a0b1902160b140813082ba80b960b96197b296b096a09661a5b684b084b0646083a67398436072763276818671647163716431b4909270327084a7619792a661a5b084a174a973a673a2738073a6537632a4715341703192a0b490a490327086b984a7a397a097a387a187a087b0848193b0839873817380739871b671a4715471974173417041 box27679_12_gram194_run0_eq (run_from_eq row27679Orientation.signs 32 7 0xb281827182b0b2a0b1902160b140813082ba80b960b96197b296b096a09661a5b684b084b0646083a67398436072763276818671647163716431b4909270327084a7619792a661a5b084a174a973 box27679_12_gram194_run32_eq (box27679_12_gram194_run64_eq))

def box27679_12_gram194 : Tree 12 := .close 71 0xb281827182b0b2a0b1902160b140813082ba80b960b96197b296b096a09661a5b684b084b0646083a67398436072763276818671647163716431b4909270327084a7619792a661a5b084a174a973a673a2738073a6537632a4715341703192a0b490a490327086b984a7a397a097a387a187a087b0848193b0839873817380739871b671a4715471974173417041
private theorem box27679_12_gram194_checked : box27679_12_gram194.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram192_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram194_run (by decide +kernel)

def box27679_12_gram192 : Tree 12 := .split 35 0xb781b18484a7a471a490a187a073a871a3976197a097a387a187a895a174a9737632957185719741a4903270984085baa097a387b1938173a073984391439043734170414031 1 7 (-66533260638292) box27679_12_gram193 box27679_12_gram194
private theorem box27679_12_gram192_checked : box27679_12_gram192.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram191_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram192_run box27679_12_gram192_left_eq box27679_12_gram192_right_eq box27679_12_gram193_checked box27679_12_gram194_checked

private def box27679_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram191_right.bind (run row27679Orientation.signs 23 0xa895a174a973a49085baa097a387a187a895a973a0739871957185719741327085ba984391439043734170414031))).map Grid.toRows)
private def box27679_12_gram195_run0 : Option (Grid 12) := box27679_12_gram195_run0Rows.map Grid.ofRows
private theorem box27679_12_gram195_run0_eq : (box27679_12_gram191_right.bind (run row27679Orientation.signs 23 0xa895a174a973a49085baa097a387a187a895a973a0739871957185719741327085ba984391439043734170414031)) = box27679_12_gram195_run0 := by decide +kernel

private theorem box27679_12_gram195_run : box27679_12_gram191_right.bind (run row27679Orientation.signs 23 0xa895a174a973a49085baa097a387a187a895a973a0739871957185719741327085ba984391439043734170414031) = box27679_12_gram195_run0 :=
  box27679_12_gram195_run0_eq

private def box27679_12_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram195_run0 0 0 1 7 (-66533260638292) false).map Grid.toRows)
private def box27679_12_gram195_left : Option (Grid 12) := box27679_12_gram195_leftRows.map Grid.ofRows
private theorem box27679_12_gram195_left_eq : splitChild? row27679Orientation.signs box27679_12_gram195_run0 0 0 1 7 (-66533260638292) false = box27679_12_gram195_left := by decide +kernel

private def box27679_12_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram195_run0 0 0 1 7 (-66533260638292) true).map Grid.toRows)
private def box27679_12_gram195_right : Option (Grid 12) := box27679_12_gram195_rightRows.map Grid.ofRows
private theorem box27679_12_gram195_right_eq : splitChild? row27679Orientation.signs box27679_12_gram195_run0 0 0 1 7 (-66533260638292) true = box27679_12_gram195_right := by decide +kernel

private def box27679_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram195_left.bind (run row27679Orientation.signs 32 0x7062768160b981a761a5a17586b4b684b084b064b490649060b97596b684b084b064a6736072763276818671957164716431b490327086b984a76197957661a5b084a17475a3a6737632b671a47153417031b490a490327084a7a3976197a097a387a187a0878193b0839873817380737632a8719871a4715471974173417041))).map Grid.toRows)
private def box27679_12_gram196_run0 : Option (Grid 12) := box27679_12_gram196_run0Rows.map Grid.ofRows
private theorem box27679_12_gram196_run0_eq : (box27679_12_gram195_left.bind (run row27679Orientation.signs 32 0x7062768160b981a761a5a17586b4b684b084b064b490649060b97596b684b084b064a6736072763276818671957164716431b490327086b984a76197957661a5b084a17475a3a6737632b671a47153417031b490a490327084a7a3976197a097a387a187a0878193b0839873817380737632a8719871a4715471974173417041)) = box27679_12_gram196_run0 := by decide +kernel

private def box27679_12_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram196_run0.bind (run row27679Orientation.signs 32 0x7062768160b981a761a5a17586b4b684b084b064b490649060b97596b684b084b064a6736072763276818671957164716431b490327086b984a76197957661a5))).map Grid.toRows)
private def box27679_12_gram196_run32 : Option (Grid 12) := box27679_12_gram196_run32Rows.map Grid.ofRows
private theorem box27679_12_gram196_run32_eq : (box27679_12_gram196_run0.bind (run row27679Orientation.signs 32 0x7062768160b981a761a5a17586b4b684b084b064b490649060b97596b684b084b064a6736072763276818671957164716431b490327086b984a76197957661a5)) = box27679_12_gram196_run32 := by decide +kernel

private theorem box27679_12_gram196_run : box27679_12_gram195_left.bind (run row27679Orientation.signs 64 0x7062768160b981a761a5a17586b4b684b084b064b490649060b97596b684b084b064a6736072763276818671957164716431b490327086b984a76197957661a5b084a17475a3a6737632b671a47153417031b490a490327084a7a3976197a097a387a187a0878193b0839873817380737632a8719871a4715471974173417041) = box27679_12_gram196_run32 :=
  run_from_eq row27679Orientation.signs 32 32 0x7062768160b981a761a5a17586b4b684b084b064b490649060b97596b684b084b064a6736072763276818671957164716431b490327086b984a76197957661a5b084a17475a3a6737632b671a47153417031b490a490327084a7a3976197a097a387a187a0878193b0839873817380737632a8719871a4715471974173417041 box27679_12_gram196_run0_eq (box27679_12_gram196_run32_eq)

def box27679_12_gram196 : Tree 12 := .close 64 0x7062768160b981a761a5a17586b4b684b084b064b490649060b97596b684b084b064a6736072763276818671957164716431b490327086b984a76197957661a5b084a17475a3a6737632b671a47153417031b490a490327084a7a3976197a097a387a187a0878193b0839873817380737632a8719871a4715471974173417041
private theorem box27679_12_gram196_checked : box27679_12_gram196.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram195_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram196_run (by decide +kernel)

private def box27679_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram195_right.bind (run row27679Orientation.signs 32 0x706276917681867161a5a16586b460946493a6737632b671867163716431b490327084a7619761a5a365a6737632a471534170313270a397a187b084a174b08381738073a8715471974173417041))).map Grid.toRows)
private def box27679_12_gram197_run0 : Option (Grid 12) := box27679_12_gram197_run0Rows.map Grid.ofRows
private theorem box27679_12_gram197_run0_eq : (box27679_12_gram195_right.bind (run row27679Orientation.signs 32 0x706276917681867161a5a16586b460946493a6737632b671867163716431b490327084a7619761a5a365a6737632a471534170313270a397a187b084a174b08381738073a8715471974173417041)) = box27679_12_gram197_run0 := by decide +kernel

private def box27679_12_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram197_run0.bind (run row27679Orientation.signs 7 0x706276917681867161a5a16586b4))).map Grid.toRows)
private def box27679_12_gram197_run32 : Option (Grid 12) := box27679_12_gram197_run32Rows.map Grid.ofRows
private theorem box27679_12_gram197_run32_eq : (box27679_12_gram197_run0.bind (run row27679Orientation.signs 7 0x706276917681867161a5a16586b4)) = box27679_12_gram197_run32 := by decide +kernel

private theorem box27679_12_gram197_run : box27679_12_gram195_right.bind (run row27679Orientation.signs 39 0x706276917681867161a5a16586b460946493a6737632b671867163716431b490327084a7619761a5a365a6737632a471534170313270a397a187b084a174b08381738073a8715471974173417041) = box27679_12_gram197_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x706276917681867161a5a16586b460946493a6737632b671867163716431b490327084a7619761a5a365a6737632a471534170313270a397a187b084a174b08381738073a8715471974173417041 box27679_12_gram197_run0_eq (box27679_12_gram197_run32_eq)

def box27679_12_gram197 : Tree 12 := .close 39 0x706276917681867161a5a16586b460946493a6737632b671867163716431b490327084a7619761a5a365a6737632a471534170313270a397a187b084a174b08381738073a8715471974173417041
private theorem box27679_12_gram197_checked : box27679_12_gram197.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram195_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram197_run (by decide +kernel)

def box27679_12_gram195 : Tree 12 := .split 23 0xa895a174a973a49085baa097a387a187a895a973a0739871957185719741327085ba984391439043734170414031 1 7 (-66533260638292) box27679_12_gram196 box27679_12_gram197
private theorem box27679_12_gram195_checked : box27679_12_gram195.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram191_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram195_run box27679_12_gram195_left_eq box27679_12_gram195_right_eq box27679_12_gram196_checked box27679_12_gram197_checked

def box27679_12_gram191 : Tree 12 := .split 10 0xb57175a3a387a0877031a8b7a397b78197417341 3 4 (141183589223324) box27679_12_gram192 box27679_12_gram195
theorem box27679_12_gram191_checked : box27679_12_gram191.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram181_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram191_run box27679_12_gram191_left_eq box27679_12_gram191_right_eq box27679_12_gram192_checked box27679_12_gram195_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
