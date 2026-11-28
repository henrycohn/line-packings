module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

/-! # Gram checks for row 27679 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_4_gram98_run : box27679_4_gram72_right.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram72_right :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram72_right

private def box27679_4_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram72_right 0 0 3 4 (144928142135798) false).map Grid.toRows)
private def box27679_4_gram98_left : Option (Grid 12) := box27679_4_gram98_leftRows.map Grid.ofRows
private theorem box27679_4_gram98_left_eq : splitChild? row27679Orientation.signs box27679_4_gram72_right 0 0 3 4 (144928142135798) false = box27679_4_gram98_left := by decide +kernel

private def box27679_4_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram72_right 0 0 3 4 (144928142135798) true).map Grid.toRows)
private def box27679_4_gram98_right : Option (Grid 12) := box27679_4_gram98_rightRows.map Grid.ofRows
private theorem box27679_4_gram98_right_eq : splitChild? row27679Orientation.signs box27679_4_gram72_right 0 0 3 4 (144928142135798) true = box27679_4_gram98_right := by decide +kernel

private theorem box27679_4_gram99_run : box27679_4_gram98_left.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram98_left :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram98_left

private def box27679_4_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram98_left 0 0 1 7 (-69842328056359) false).map Grid.toRows)
private def box27679_4_gram99_left : Option (Grid 12) := box27679_4_gram99_leftRows.map Grid.ofRows
private theorem box27679_4_gram99_left_eq : splitChild? row27679Orientation.signs box27679_4_gram98_left 0 0 1 7 (-69842328056359) false = box27679_4_gram99_left := by decide +kernel

private def box27679_4_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram98_left 0 0 1 7 (-69842328056359) true).map Grid.toRows)
private def box27679_4_gram99_right : Option (Grid 12) := box27679_4_gram99_rightRows.map Grid.ofRows
private theorem box27679_4_gram99_right_eq : splitChild? row27679Orientation.signs box27679_4_gram98_left 0 0 1 7 (-69842328056359) true = box27679_4_gram99_right := by decide +kernel

private def box27679_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram99_left.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_4_gram100_run0 : Option (Grid 12) := box27679_4_gram100_run0Rows.map Grid.ofRows
private theorem box27679_4_gram100_run0_eq : (box27679_4_gram99_left.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_4_gram100_run0 := by decide +kernel

private theorem box27679_4_gram100_run : box27679_4_gram99_left.bind (run row27679Orientation.signs 2 0x70317341) = box27679_4_gram100_run0 :=
  box27679_4_gram100_run0_eq

private def box27679_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram100_run0 0 0 3 4 (134810322046235) false).map Grid.toRows)
private def box27679_4_gram100_left : Option (Grid 12) := box27679_4_gram100_leftRows.map Grid.ofRows
private theorem box27679_4_gram100_left_eq : splitChild? row27679Orientation.signs box27679_4_gram100_run0 0 0 3 4 (134810322046235) false = box27679_4_gram100_left := by decide +kernel

private def box27679_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram100_run0 0 0 3 4 (134810322046235) true).map Grid.toRows)
private def box27679_4_gram100_right : Option (Grid 12) := box27679_4_gram100_rightRows.map Grid.ofRows
private theorem box27679_4_gram100_right_eq : splitChild? row27679Orientation.signs box27679_4_gram100_run0 0 0 3 4 (134810322046235) true = box27679_4_gram100_right := by decide +kernel

private def box27679_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram100_left.bind (run row27679Orientation.signs 32 0xb084b064b0548073645360727062534150416490738560947653645360725471705153417385758385737653758154815341504185ba81939843a871b57184715471a8b7a187a175b184b08475a381939843b7818471a8b7a38781939843b7818471a897a3978193987397419840b193b783807375639143904380437341643154314031))).map Grid.toRows)
private def box27679_4_gram101_run0 : Option (Grid 12) := box27679_4_gram101_run0Rows.map Grid.ofRows
private theorem box27679_4_gram101_run0_eq : (box27679_4_gram100_left.bind (run row27679Orientation.signs 32 0xb084b064b0548073645360727062534150416490738560947653645360725471705153417385758385737653758154815341504185ba81939843a871b57184715471a8b7a187a175b184b08475a381939843b7818471a8b7a38781939843b7818471a897a3978193987397419840b193b783807375639143904380437341643154314031)) = box27679_4_gram101_run0 := by decide +kernel

private def box27679_4_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram101_run0.bind (run row27679Orientation.signs 32 0xb084b064b0548073645360727062534150416490738560947653645360725471705153417385758385737653758154815341504185ba81939843a871b57184715471a8b7))).map Grid.toRows)
private def box27679_4_gram101_run32 : Option (Grid 12) := box27679_4_gram101_run32Rows.map Grid.ofRows
private theorem box27679_4_gram101_run32_eq : (box27679_4_gram101_run0.bind (run row27679Orientation.signs 32 0xb084b064b0548073645360727062534150416490738560947653645360725471705153417385758385737653758154815341504185ba81939843a871b57184715471a8b7)) = box27679_4_gram101_run32 := by decide +kernel

private def box27679_4_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram101_run32.bind (run row27679Orientation.signs 2 0xb084b064))).map Grid.toRows)
private def box27679_4_gram101_run64 : Option (Grid 12) := box27679_4_gram101_run64Rows.map Grid.ofRows
private theorem box27679_4_gram101_run64_eq : (box27679_4_gram101_run32.bind (run row27679Orientation.signs 2 0xb084b064)) = box27679_4_gram101_run64 := by decide +kernel

private theorem box27679_4_gram101_run : box27679_4_gram100_left.bind (run row27679Orientation.signs 66 0xb084b064b0548073645360727062534150416490738560947653645360725471705153417385758385737653758154815341504185ba81939843a871b57184715471a8b7a187a175b184b08475a381939843b7818471a8b7a38781939843b7818471a897a3978193987397419840b193b783807375639143904380437341643154314031) = box27679_4_gram101_run64 :=
  run_from_eq row27679Orientation.signs 32 34 0xb084b064b0548073645360727062534150416490738560947653645360725471705153417385758385737653758154815341504185ba81939843a871b57184715471a8b7a187a175b184b08475a381939843b7818471a8b7a38781939843b7818471a897a3978193987397419840b193b783807375639143904380437341643154314031 box27679_4_gram101_run0_eq (run_from_eq row27679Orientation.signs 32 2 0xb084b064b0548073645360727062534150416490738560947653645360725471705153417385758385737653758154815341504185ba81939843a871b57184715471a8b7 box27679_4_gram101_run32_eq (box27679_4_gram101_run64_eq))

def box27679_4_gram101 : Tree 12 := .close 66 0xb084b064b0548073645360727062534150416490738560947653645360725471705153417385758385737653758154815341504185ba81939843a871b57184715471a8b7a187a175b184b08475a381939843b7818471a8b7a38781939843b7818471a897a3978193987397419840b193b783807375639143904380437341643154314031
private theorem box27679_4_gram101_checked : box27679_4_gram101.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram100_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram101_run (by decide +kernel)

private def box27679_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram100_right.bind (run row27679Orientation.signs 17 0x857175a3a387a897a397974132709840807375637653914390438043734170414031))).map Grid.toRows)
private def box27679_4_gram102_run0 : Option (Grid 12) := box27679_4_gram102_run0Rows.map Grid.ofRows
private theorem box27679_4_gram102_run0_eq : (box27679_4_gram100_right.bind (run row27679Orientation.signs 17 0x857175a3a387a897a397974132709840807375637653914390438043734170414031)) = box27679_4_gram102_run0 := by decide +kernel

private theorem box27679_4_gram102_run : box27679_4_gram100_right.bind (run row27679Orientation.signs 17 0x857175a3a387a897a397974132709840807375637653914390438043734170414031) = box27679_4_gram102_run0 :=
  box27679_4_gram102_run0_eq

private def box27679_4_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram102_run0 0 0 1 7 (-75036066869204) false).map Grid.toRows)
private def box27679_4_gram102_left : Option (Grid 12) := box27679_4_gram102_leftRows.map Grid.ofRows
private theorem box27679_4_gram102_left_eq : splitChild? row27679Orientation.signs box27679_4_gram102_run0 0 0 1 7 (-75036066869204) false = box27679_4_gram102_left := by decide +kernel

private def box27679_4_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram102_run0 0 0 1 7 (-75036066869204) true).map Grid.toRows)
private def box27679_4_gram102_right : Option (Grid 12) := box27679_4_gram102_rightRows.map Grid.ofRows
private theorem box27679_4_gram102_right_eq : splitChild? row27679Orientation.signs box27679_4_gram102_run0 0 0 1 7 (-75036066869204) true = box27679_4_gram102_right := by decide +kernel

private def box27679_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram102_left.bind (run row27679Orientation.signs 29 0x53a7a3877596a36575a3a6737632a8719571a851327085a7a897a397a387a187a175a17475a3857381737563a453763298715471974173417041))).map Grid.toRows)
private def box27679_4_gram103_run0 : Option (Grid 12) := box27679_4_gram103_run0Rows.map Grid.ofRows
private theorem box27679_4_gram103_run0_eq : (box27679_4_gram102_left.bind (run row27679Orientation.signs 29 0x53a7a3877596a36575a3a6737632a8719571a851327085a7a897a397a387a187a175a17475a3857381737563a453763298715471974173417041)) = box27679_4_gram103_run0 := by decide +kernel

private theorem box27679_4_gram103_run : box27679_4_gram102_left.bind (run row27679Orientation.signs 29 0x53a7a3877596a36575a3a6737632a8719571a851327085a7a897a397a387a187a175a17475a3857381737563a453763298715471974173417041) = box27679_4_gram103_run0 :=
  box27679_4_gram103_run0_eq

def box27679_4_gram103 : Tree 12 := .close 29 0x53a7a3877596a36575a3a6737632a8719571a851327085a7a897a397a387a187a175a17475a3857381737563a453763298715471974173417041
private theorem box27679_4_gram103_checked : box27679_4_gram103.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram102_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram103_run (by decide +kernel)

private def box27679_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram102_right.bind (run row27679Orientation.signs 25 0x71a676a5a175617575a3a6737563a6537632a3713270a3976197a387a187a175a17481737563a45376325471974173417041))).map Grid.toRows)
private def box27679_4_gram104_run0 : Option (Grid 12) := box27679_4_gram104_run0Rows.map Grid.ofRows
private theorem box27679_4_gram104_run0_eq : (box27679_4_gram102_right.bind (run row27679Orientation.signs 25 0x71a676a5a175617575a3a6737563a6537632a3713270a3976197a387a187a175a17481737563a45376325471974173417041)) = box27679_4_gram104_run0 := by decide +kernel

private theorem box27679_4_gram104_run : box27679_4_gram102_right.bind (run row27679Orientation.signs 25 0x71a676a5a175617575a3a6737563a6537632a3713270a3976197a387a187a175a17481737563a45376325471974173417041) = box27679_4_gram104_run0 :=
  box27679_4_gram104_run0_eq

def box27679_4_gram104 : Tree 12 := .close 25 0x71a676a5a175617575a3a6737563a6537632a3713270a3976197a387a187a175a17481737563a45376325471974173417041
private theorem box27679_4_gram104_checked : box27679_4_gram104.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram102_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram104_run (by decide +kernel)

def box27679_4_gram102 : Tree 12 := .split 17 0x857175a3a387a897a397974132709840807375637653914390438043734170414031 1 7 (-75036066869204) box27679_4_gram103 box27679_4_gram104
private theorem box27679_4_gram102_checked : box27679_4_gram102.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram100_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram102_run box27679_4_gram102_left_eq box27679_4_gram102_right_eq box27679_4_gram103_checked box27679_4_gram104_checked

def box27679_4_gram100 : Tree 12 := .split 2 0x70317341 3 4 (134810322046235) box27679_4_gram101 box27679_4_gram102
private theorem box27679_4_gram100_checked : box27679_4_gram100.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram99_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram100_run box27679_4_gram100_left_eq box27679_4_gram100_right_eq box27679_4_gram101_checked box27679_4_gram102_checked

private def box27679_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram99_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_4_gram105_run0 : Option (Grid 12) := box27679_4_gram105_run0Rows.map Grid.ofRows
private theorem box27679_4_gram105_run0_eq : (box27679_4_gram99_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_4_gram105_run0 := by decide +kernel

private theorem box27679_4_gram105_run : box27679_4_gram99_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_4_gram105_run0 :=
  box27679_4_gram105_run0_eq

private def box27679_4_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram105_run0 0 0 3 4 (134810322046235) false).map Grid.toRows)
private def box27679_4_gram105_left : Option (Grid 12) := box27679_4_gram105_leftRows.map Grid.ofRows
private theorem box27679_4_gram105_left_eq : splitChild? row27679Orientation.signs box27679_4_gram105_run0 0 0 3 4 (134810322046235) false = box27679_4_gram105_left := by decide +kernel

private def box27679_4_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram105_run0 0 0 3 4 (134810322046235) true).map Grid.toRows)
private def box27679_4_gram105_right : Option (Grid 12) := box27679_4_gram105_rightRows.map Grid.ofRows
private theorem box27679_4_gram105_right_eq : splitChild? row27679Orientation.signs box27679_4_gram105_run0 0 0 3 4 (134810322046235) true = box27679_4_gram105_right := by decide +kernel

private def box27679_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram105_left.bind (run row27679Orientation.signs 32 0x972092a69265a67352735263a6537632a9719571a37132707620a387a1877385a175819375838573984385ba84a7a871b571a187a17575a3a471a490a8b7a387a187a087b7818541a8b7a397a074819398436043b78197417031984060946493b193b78381738073756391439043804373417041643154314031))).map Grid.toRows)
private def box27679_4_gram106_run0 : Option (Grid 12) := box27679_4_gram106_run0Rows.map Grid.ofRows
private theorem box27679_4_gram106_run0_eq : (box27679_4_gram105_left.bind (run row27679Orientation.signs 32 0x972092a69265a67352735263a6537632a9719571a37132707620a387a1877385a175819375838573984385ba84a7a871b571a187a17575a3a471a490a8b7a387a187a087b7818541a8b7a397a074819398436043b78197417031984060946493b193b78381738073756391439043804373417041643154314031)) = box27679_4_gram106_run0 := by decide +kernel

private def box27679_4_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram106_run0.bind (run row27679Orientation.signs 29 0x972092a69265a67352735263a6537632a9719571a37132707620a387a1877385a175819375838573984385ba84a7a871b571a187a17575a3a471))).map Grid.toRows)
private def box27679_4_gram106_run32 : Option (Grid 12) := box27679_4_gram106_run32Rows.map Grid.ofRows
private theorem box27679_4_gram106_run32_eq : (box27679_4_gram106_run0.bind (run row27679Orientation.signs 29 0x972092a69265a67352735263a6537632a9719571a37132707620a387a1877385a175819375838573984385ba84a7a871b571a187a17575a3a471)) = box27679_4_gram106_run32 := by decide +kernel

private theorem box27679_4_gram106_run : box27679_4_gram105_left.bind (run row27679Orientation.signs 61 0x972092a69265a67352735263a6537632a9719571a37132707620a387a1877385a175819375838573984385ba84a7a871b571a187a17575a3a471a490a8b7a387a187a087b7818541a8b7a397a074819398436043b78197417031984060946493b193b78381738073756391439043804373417041643154314031) = box27679_4_gram106_run32 :=
  run_from_eq row27679Orientation.signs 32 29 0x972092a69265a67352735263a6537632a9719571a37132707620a387a1877385a175819375838573984385ba84a7a871b571a187a17575a3a471a490a8b7a387a187a087b7818541a8b7a397a074819398436043b78197417031984060946493b193b78381738073756391439043804373417041643154314031 box27679_4_gram106_run0_eq (box27679_4_gram106_run32_eq)

def box27679_4_gram106 : Tree 12 := .close 61 0x972092a69265a67352735263a6537632a9719571a37132707620a387a1877385a175819375838573984385ba84a7a871b571a187a17575a3a471a490a8b7a387a187a087b7818541a8b7a397a074819398436043b78197417031984060946493b193b78381738073756391439043804373417041643154314031
private theorem box27679_4_gram106_checked : box27679_4_gram106.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram105_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram106_run (by decide +kernel)

private def box27679_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram105_right.bind (run row27679Orientation.signs 32 0x972092a69265a973a6735273a6539571957675a3a371a387a187a17575a3a863a65386b9a387b6838673867186b9a8b7a3976197b6737563526386727632b7819571974132709840b193b78380737653984391439043734170414031))).map Grid.toRows)
private def box27679_4_gram107_run0 : Option (Grid 12) := box27679_4_gram107_run0Rows.map Grid.ofRows
private theorem box27679_4_gram107_run0_eq : (box27679_4_gram105_right.bind (run row27679Orientation.signs 32 0x972092a69265a973a6735273a6539571957675a3a371a387a187a17575a3a863a65386b9a387b6838673867186b9a8b7a3976197b6737563526386727632b7819571974132709840b193b78380737653984391439043734170414031)) = box27679_4_gram107_run0 := by decide +kernel

private def box27679_4_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram107_run0.bind (run row27679Orientation.signs 14 0x972092a69265a973a6735273a6539571957675a3a371a387a187a175))).map Grid.toRows)
private def box27679_4_gram107_run32 : Option (Grid 12) := box27679_4_gram107_run32Rows.map Grid.ofRows
private theorem box27679_4_gram107_run32_eq : (box27679_4_gram107_run0.bind (run row27679Orientation.signs 14 0x972092a69265a973a6735273a6539571957675a3a371a387a187a175)) = box27679_4_gram107_run32 := by decide +kernel

private theorem box27679_4_gram107_run : box27679_4_gram105_right.bind (run row27679Orientation.signs 46 0x972092a69265a973a6735273a6539571957675a3a371a387a187a17575a3a863a65386b9a387b6838673867186b9a8b7a3976197b6737563526386727632b7819571974132709840b193b78380737653984391439043734170414031) = box27679_4_gram107_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x972092a69265a973a6735273a6539571957675a3a371a387a187a17575a3a863a65386b9a387b6838673867186b9a8b7a3976197b6737563526386727632b7819571974132709840b193b78380737653984391439043734170414031 box27679_4_gram107_run0_eq (box27679_4_gram107_run32_eq)

def box27679_4_gram107 : Tree 12 := .close 46 0x972092a69265a973a6735273a6539571957675a3a371a387a187a17575a3a863a65386b9a387b6838673867186b9a8b7a3976197b6737563526386727632b7819571974132709840b193b78380737653984391439043734170414031
private theorem box27679_4_gram107_checked : box27679_4_gram107.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram105_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram107_run (by decide +kernel)

def box27679_4_gram105 : Tree 12 := .split 2 0x70317341 3 4 (134810322046235) box27679_4_gram106 box27679_4_gram107
private theorem box27679_4_gram105_checked : box27679_4_gram105.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram99_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram105_run box27679_4_gram105_left_eq box27679_4_gram105_right_eq box27679_4_gram106_checked box27679_4_gram107_checked

def box27679_4_gram99 : Tree 12 := .split 0 0x0 1 7 (-69842328056359) box27679_4_gram100 box27679_4_gram105
private theorem box27679_4_gram99_checked : box27679_4_gram99.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram98_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram99_run box27679_4_gram99_left_eq box27679_4_gram99_right_eq box27679_4_gram100_checked box27679_4_gram105_checked

private def box27679_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram98_right.bind (run row27679Orientation.signs 4 0xb193b38491437341))).map Grid.toRows)
private def box27679_4_gram108_run0 : Option (Grid 12) := box27679_4_gram108_run0Rows.map Grid.ofRows
private theorem box27679_4_gram108_run0_eq : (box27679_4_gram98_right.bind (run row27679Orientation.signs 4 0xb193b38491437341)) = box27679_4_gram108_run0 := by decide +kernel

private theorem box27679_4_gram108_run : box27679_4_gram98_right.bind (run row27679Orientation.signs 4 0xb193b38491437341) = box27679_4_gram108_run0 :=
  box27679_4_gram108_run0_eq

private def box27679_4_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram108_run0 0 0 1 7 (-69842328056359) false).map Grid.toRows)
private def box27679_4_gram108_left : Option (Grid 12) := box27679_4_gram108_leftRows.map Grid.ofRows
private theorem box27679_4_gram108_left_eq : splitChild? row27679Orientation.signs box27679_4_gram108_run0 0 0 1 7 (-69842328056359) false = box27679_4_gram108_left := by decide +kernel

private def box27679_4_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram108_run0 0 0 1 7 (-69842328056359) true).map Grid.toRows)
private def box27679_4_gram108_right : Option (Grid 12) := box27679_4_gram108_rightRows.map Grid.ofRows
private theorem box27679_4_gram108_right_eq : splitChild? row27679Orientation.signs box27679_4_gram108_run0 0 0 1 7 (-69842328056359) true = box27679_4_gram108_right := by decide +kernel

private def box27679_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram108_left.bind (run row27679Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27679_4_gram109_run0 : Option (Grid 12) := box27679_4_gram109_run0Rows.map Grid.ofRows
private theorem box27679_4_gram109_run0_eq : (box27679_4_gram108_left.bind (run row27679Orientation.signs 1 0x7031)) = box27679_4_gram109_run0 := by decide +kernel

private theorem box27679_4_gram109_run : box27679_4_gram108_left.bind (run row27679Orientation.signs 1 0x7031) = box27679_4_gram109_run0 :=
  box27679_4_gram109_run0_eq

private def box27679_4_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram109_run0 0 0 3 4 (155045962225361) false).map Grid.toRows)
private def box27679_4_gram109_left : Option (Grid 12) := box27679_4_gram109_leftRows.map Grid.ofRows
private theorem box27679_4_gram109_left_eq : splitChild? row27679Orientation.signs box27679_4_gram109_run0 0 0 3 4 (155045962225361) false = box27679_4_gram109_left := by decide +kernel

private def box27679_4_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram109_run0 0 0 3 4 (155045962225361) true).map Grid.toRows)
private def box27679_4_gram109_right : Option (Grid 12) := box27679_4_gram109_rightRows.map Grid.ofRows
private theorem box27679_4_gram109_right_eq : splitChild? row27679Orientation.signs box27679_4_gram109_run0 0 0 3 4 (155045962225361) true = box27679_4_gram109_right := by decide +kernel

private def box27679_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram109_left.bind (run row27679Orientation.signs 32 0xa17676a561a5a675a17576a375a3a6737563a653a3715341a387a187a8548571a4715471a82185a7a17575a37563a1325341a3875471a897a39761978273217375637632987197413270914091439043734170414031))).map Grid.toRows)
private def box27679_4_gram110_run0 : Option (Grid 12) := box27679_4_gram110_run0Rows.map Grid.ofRows
private theorem box27679_4_gram110_run0_eq : (box27679_4_gram109_left.bind (run row27679Orientation.signs 32 0xa17676a561a5a675a17576a375a3a6737563a653a3715341a387a187a8548571a4715471a82185a7a17575a37563a1325341a3875471a897a39761978273217375637632987197413270914091439043734170414031)) = box27679_4_gram110_run0 := by decide +kernel

private def box27679_4_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram110_run0.bind (run row27679Orientation.signs 11 0xa17676a561a5a675a17576a375a3a6737563a653a371))).map Grid.toRows)
private def box27679_4_gram110_run32 : Option (Grid 12) := box27679_4_gram110_run32Rows.map Grid.ofRows
private theorem box27679_4_gram110_run32_eq : (box27679_4_gram110_run0.bind (run row27679Orientation.signs 11 0xa17676a561a5a675a17576a375a3a6737563a653a371)) = box27679_4_gram110_run32 := by decide +kernel

private theorem box27679_4_gram110_run : box27679_4_gram109_left.bind (run row27679Orientation.signs 43 0xa17676a561a5a675a17576a375a3a6737563a653a3715341a387a187a8548571a4715471a82185a7a17575a37563a1325341a3875471a897a39761978273217375637632987197413270914091439043734170414031) = box27679_4_gram110_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0xa17676a561a5a675a17576a375a3a6737563a653a3715341a387a187a8548571a4715471a82185a7a17575a37563a1325341a3875471a897a39761978273217375637632987197413270914091439043734170414031 box27679_4_gram110_run0_eq (box27679_4_gram110_run32_eq)

def box27679_4_gram110 : Tree 12 := .close 43 0xa17676a561a5a675a17576a375a3a6737563a653a3715341a387a187a8548571a4715471a82185a7a17575a37563a1325341a3875471a897a39761978273217375637632987197413270914091439043734170414031
private theorem box27679_4_gram110_checked : box27679_4_gram110.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram109_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram110_run (by decide +kernel)

private def box27679_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram109_right.bind (run row27679Orientation.signs 32 0xa581a8718571a1b8b1a885a781a7a187b1a5a17575a3a173a352a871b571a821a321a17575a352a375635263b543534154717563534154717563a1325341a3875471a897a39782732173756376329871974132709140b19391439043734170414031))).map Grid.toRows)
private def box27679_4_gram111_run0 : Option (Grid 12) := box27679_4_gram111_run0Rows.map Grid.ofRows
private theorem box27679_4_gram111_run0_eq : (box27679_4_gram109_right.bind (run row27679Orientation.signs 32 0xa581a8718571a1b8b1a885a781a7a187b1a5a17575a3a173a352a871b571a821a321a17575a352a375635263b543534154717563534154717563a1325341a3875471a897a39782732173756376329871974132709140b19391439043734170414031)) = box27679_4_gram111_run0 := by decide +kernel

private def box27679_4_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram111_run0.bind (run row27679Orientation.signs 17 0xa581a8718571a1b8b1a885a781a7a187b1a5a17575a3a173a352a871b571a821a321))).map Grid.toRows)
private def box27679_4_gram111_run32 : Option (Grid 12) := box27679_4_gram111_run32Rows.map Grid.ofRows
private theorem box27679_4_gram111_run32_eq : (box27679_4_gram111_run0.bind (run row27679Orientation.signs 17 0xa581a8718571a1b8b1a885a781a7a187b1a5a17575a3a173a352a871b571a821a321)) = box27679_4_gram111_run32 := by decide +kernel

private theorem box27679_4_gram111_run : box27679_4_gram109_right.bind (run row27679Orientation.signs 49 0xa581a8718571a1b8b1a885a781a7a187b1a5a17575a3a173a352a871b571a821a321a17575a352a375635263b543534154717563534154717563a1325341a3875471a897a39782732173756376329871974132709140b19391439043734170414031) = box27679_4_gram111_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0xa581a8718571a1b8b1a885a781a7a187b1a5a17575a3a173a352a871b571a821a321a17575a352a375635263b543534154717563534154717563a1325341a3875471a897a39782732173756376329871974132709140b19391439043734170414031 box27679_4_gram111_run0_eq (box27679_4_gram111_run32_eq)

def box27679_4_gram111 : Tree 12 := .close 49 0xa581a8718571a1b8b1a885a781a7a187b1a5a17575a3a173a352a871b571a821a321a17575a352a375635263b543534154717563534154717563a1325341a3875471a897a39782732173756376329871974132709140b19391439043734170414031
private theorem box27679_4_gram111_checked : box27679_4_gram111.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram109_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram111_run (by decide +kernel)

def box27679_4_gram109 : Tree 12 := .split 1 0x7031 3 4 (155045962225361) box27679_4_gram110 box27679_4_gram111
private theorem box27679_4_gram109_checked : box27679_4_gram109.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram108_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram109_run box27679_4_gram109_left_eq box27679_4_gram109_right_eq box27679_4_gram110_checked box27679_4_gram111_checked

private def box27679_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram108_right.bind (run row27679Orientation.signs 4 0xa8b7b781b7417031))).map Grid.toRows)
private def box27679_4_gram112_run0 : Option (Grid 12) := box27679_4_gram112_run0Rows.map Grid.ofRows
private theorem box27679_4_gram112_run0_eq : (box27679_4_gram108_right.bind (run row27679Orientation.signs 4 0xa8b7b781b7417031)) = box27679_4_gram112_run0 := by decide +kernel

private theorem box27679_4_gram112_run : box27679_4_gram108_right.bind (run row27679Orientation.signs 4 0xa8b7b781b7417031) = box27679_4_gram112_run0 :=
  box27679_4_gram112_run0_eq

private def box27679_4_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram112_run0 0 0 3 4 (155045962225361) false).map Grid.toRows)
private def box27679_4_gram112_left : Option (Grid 12) := box27679_4_gram112_leftRows.map Grid.ofRows
private theorem box27679_4_gram112_left_eq : splitChild? row27679Orientation.signs box27679_4_gram112_run0 0 0 3 4 (155045962225361) false = box27679_4_gram112_left := by decide +kernel

private def box27679_4_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram112_run0 0 0 3 4 (155045962225361) true).map Grid.toRows)
private def box27679_4_gram112_right : Option (Grid 12) := box27679_4_gram112_rightRows.map Grid.ofRows
private theorem box27679_4_gram112_right_eq : splitChild? row27679Orientation.signs box27679_4_gram112_run0 0 0 3 4 (155045962225361) true = box27679_4_gram112_right := by decide +kernel

private def box27679_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram112_left.bind (run row27679Orientation.signs 25 0xa17661a5a17575a3a6737563a653a3715341a187a17575a3a13254712130a3977563763297413270a3879143734170414031))).map Grid.toRows)
private def box27679_4_gram113_run0 : Option (Grid 12) := box27679_4_gram113_run0Rows.map Grid.ofRows
private theorem box27679_4_gram113_run0_eq : (box27679_4_gram112_left.bind (run row27679Orientation.signs 25 0xa17661a5a17575a3a6737563a653a3715341a187a17575a3a13254712130a3977563763297413270a3879143734170414031)) = box27679_4_gram113_run0 := by decide +kernel

private theorem box27679_4_gram113_run : box27679_4_gram112_left.bind (run row27679Orientation.signs 25 0xa17661a5a17575a3a6737563a653a3715341a187a17575a3a13254712130a3977563763297413270a3879143734170414031) = box27679_4_gram113_run0 :=
  box27679_4_gram113_run0_eq

def box27679_4_gram113 : Tree 12 := .close 25 0xa17661a5a17575a3a6737563a653a3715341a187a17575a3a13254712130a3977563763297413270a3879143734170414031
private theorem box27679_4_gram113_checked : box27679_4_gram113.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram112_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram113_run (by decide +kernel)

private def box27679_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram112_right.bind (run row27679Orientation.signs 23 0xa781a871a85185a781a7a17575a3a17375635341a365a6735471a3977563763297413270a3879143734170414031))).map Grid.toRows)
private def box27679_4_gram114_run0 : Option (Grid 12) := box27679_4_gram114_run0Rows.map Grid.ofRows
private theorem box27679_4_gram114_run0_eq : (box27679_4_gram112_right.bind (run row27679Orientation.signs 23 0xa781a871a85185a781a7a17575a3a17375635341a365a6735471a3977563763297413270a3879143734170414031)) = box27679_4_gram114_run0 := by decide +kernel

private theorem box27679_4_gram114_run : box27679_4_gram112_right.bind (run row27679Orientation.signs 23 0xa781a871a85185a781a7a17575a3a17375635341a365a6735471a3977563763297413270a3879143734170414031) = box27679_4_gram114_run0 :=
  box27679_4_gram114_run0_eq

def box27679_4_gram114 : Tree 12 := .close 23 0xa781a871a85185a781a7a17575a3a17375635341a365a6735471a3977563763297413270a3879143734170414031
private theorem box27679_4_gram114_checked : box27679_4_gram114.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram112_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram114_run (by decide +kernel)

def box27679_4_gram112 : Tree 12 := .split 4 0xa8b7b781b7417031 3 4 (155045962225361) box27679_4_gram113 box27679_4_gram114
private theorem box27679_4_gram112_checked : box27679_4_gram112.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram108_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram112_run box27679_4_gram112_left_eq box27679_4_gram112_right_eq box27679_4_gram113_checked box27679_4_gram114_checked

def box27679_4_gram108 : Tree 12 := .split 4 0xb193b38491437341 1 7 (-69842328056359) box27679_4_gram109 box27679_4_gram112
private theorem box27679_4_gram108_checked : box27679_4_gram108.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram98_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram108_run box27679_4_gram108_left_eq box27679_4_gram108_right_eq box27679_4_gram109_checked box27679_4_gram112_checked

def box27679_4_gram98 : Tree 12 := .split 0 0x0 3 4 (144928142135798) box27679_4_gram99 box27679_4_gram108
theorem box27679_4_gram98_checked : box27679_4_gram98.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram72_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram98_run box27679_4_gram98_left_eq box27679_4_gram98_right_eq box27679_4_gram99_checked box27679_4_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
