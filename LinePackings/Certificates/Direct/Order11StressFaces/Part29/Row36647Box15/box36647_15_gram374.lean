module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram373_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_15_gram374_run0 : Option (Grid 11) := box36647_15_gram374_run0Rows.map Grid.ofRows
private theorem box36647_15_gram374_run0_eq : (box36647_15_gram373_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_15_gram374_run0 := by decide +kernel

private theorem box36647_15_gram374_run : box36647_15_gram373_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_15_gram374_run0 :=
  box36647_15_gram374_run0_eq

private def box36647_15_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram374_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram374_left : Option (Grid 11) := box36647_15_gram374_leftRows.map Grid.ofRows
private theorem box36647_15_gram374_left_eq : splitChild? row36647Orientation.signs box36647_15_gram374_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram374_left := by decide +kernel

private def box36647_15_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram374_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram374_right : Option (Grid 11) := box36647_15_gram374_rightRows.map Grid.ofRows
private theorem box36647_15_gram374_right_eq : splitChild? row36647Orientation.signs box36647_15_gram374_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram374_right := by decide +kernel

private def box36647_15_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram374_left.bind (run row36647Orientation.signs 8 0x91542154425142a621a6a46561949564))).map Grid.toRows)
private def box36647_15_gram375_run0 : Option (Grid 11) := box36647_15_gram375_run0Rows.map Grid.ofRows
private theorem box36647_15_gram375_run0_eq : (box36647_15_gram374_left.bind (run row36647Orientation.signs 8 0x91542154425142a621a6a46561949564)) = box36647_15_gram375_run0 := by decide +kernel

private theorem box36647_15_gram375_run : box36647_15_gram374_left.bind (run row36647Orientation.signs 8 0x91542154425142a621a6a46561949564) = box36647_15_gram375_run0 :=
  box36647_15_gram375_run0_eq

private def box36647_15_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram375_run0 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram375_left : Option (Grid 11) := box36647_15_gram375_leftRows.map Grid.ofRows
private theorem box36647_15_gram375_left_eq : splitChild? row36647Orientation.signs box36647_15_gram375_run0 0 0 5 6 (90587810997658) false = box36647_15_gram375_left := by decide +kernel

private def box36647_15_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram375_run0 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram375_right : Option (Grid 11) := box36647_15_gram375_rightRows.map Grid.ofRows
private theorem box36647_15_gram375_right_eq : splitChild? row36647Orientation.signs box36647_15_gram375_run0 0 0 5 6 (90587810997658) true = box36647_15_gram375_right := by decide +kernel

private def box36647_15_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram375_left.bind (run row36647Orientation.signs 3 0x9051a2656152))).map Grid.toRows)
private def box36647_15_gram376_run0 : Option (Grid 11) := box36647_15_gram376_run0Rows.map Grid.ofRows
private theorem box36647_15_gram376_run0_eq : (box36647_15_gram375_left.bind (run row36647Orientation.signs 3 0x9051a2656152)) = box36647_15_gram376_run0 := by decide +kernel

private theorem box36647_15_gram376_run : box36647_15_gram375_left.bind (run row36647Orientation.signs 3 0x9051a2656152) = box36647_15_gram376_run0 :=
  box36647_15_gram376_run0_eq

private def box36647_15_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram376_run0 0 0 4 5 (84448490776068) false).map Grid.toRows)
private def box36647_15_gram376_left : Option (Grid 11) := box36647_15_gram376_leftRows.map Grid.ofRows
private theorem box36647_15_gram376_left_eq : splitChild? row36647Orientation.signs box36647_15_gram376_run0 0 0 4 5 (84448490776068) false = box36647_15_gram376_left := by decide +kernel

private def box36647_15_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram376_run0 0 0 4 5 (84448490776068) true).map Grid.toRows)
private def box36647_15_gram376_right : Option (Grid 11) := box36647_15_gram376_rightRows.map Grid.ofRows
private theorem box36647_15_gram376_right_eq : splitChild? row36647Orientation.signs box36647_15_gram376_run0 0 0 4 5 (84448490776068) true = box36647_15_gram376_right := by decide +kernel

private def box36647_15_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram376_left.bind (run row36647Orientation.signs 8 0x72a5a765a7917691a9614051502186a4915471542154a052504276514051502142a67495a465a16521659564815461544251))).map Grid.toRows)
private def box36647_15_gram377_run0 : Option (Grid 11) := box36647_15_gram377_run0Rows.map Grid.ofRows
private theorem box36647_15_gram377_run0_eq : (box36647_15_gram376_left.bind (run row36647Orientation.signs 8 0x72a5a765a7917691a9614051502186a4915471542154a052504276514051502142a67495a465a16521659564815461544251)) = box36647_15_gram377_run0 := by decide +kernel

private def box36647_15_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram377_run0.bind (run row36647Orientation.signs 8 0x72a5a765a7917691a9614051502186a4915471542154a052504276514051502142a6))).map Grid.toRows)
private def box36647_15_gram377_run8 : Option (Grid 11) := box36647_15_gram377_run8Rows.map Grid.ofRows
private theorem box36647_15_gram377_run8_eq : (box36647_15_gram377_run0.bind (run row36647Orientation.signs 8 0x72a5a765a7917691a9614051502186a4915471542154a052504276514051502142a6)) = box36647_15_gram377_run8 := by decide +kernel

private def box36647_15_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram377_run8.bind (run row36647Orientation.signs 8 0x72a5a765a7917691a9614051502186a49154))).map Grid.toRows)
private def box36647_15_gram377_run16 : Option (Grid 11) := box36647_15_gram377_run16Rows.map Grid.ofRows
private theorem box36647_15_gram377_run16_eq : (box36647_15_gram377_run8.bind (run row36647Orientation.signs 8 0x72a5a765a7917691a9614051502186a49154)) = box36647_15_gram377_run16 := by decide +kernel

private def box36647_15_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram377_run16.bind (run row36647Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box36647_15_gram377_run24 : Option (Grid 11) := box36647_15_gram377_run24Rows.map Grid.ofRows
private theorem box36647_15_gram377_run24_eq : (box36647_15_gram377_run16.bind (run row36647Orientation.signs 1 0x72a5)) = box36647_15_gram377_run24 := by decide +kernel

private theorem box36647_15_gram377_run : box36647_15_gram376_left.bind (run row36647Orientation.signs 25 0x72a5a765a7917691a9614051502186a4915471542154a052504276514051502142a67495a465a16521659564815461544251) = box36647_15_gram377_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x72a5a765a7917691a9614051502186a4915471542154a052504276514051502142a67495a465a16521659564815461544251 box36647_15_gram377_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x72a5a765a7917691a9614051502186a4915471542154a052504276514051502142a6 box36647_15_gram377_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x72a5a765a7917691a9614051502186a49154 box36647_15_gram377_run16_eq (box36647_15_gram377_run24_eq)))

private def box36647_15_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram377_run24 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram377_left : Option (Grid 11) := box36647_15_gram377_leftRows.map Grid.ofRows
private theorem box36647_15_gram377_left_eq : splitChild? row36647Orientation.signs box36647_15_gram377_run24 0 0 4 6 (-194956254764688) false = box36647_15_gram377_left := by decide +kernel

private def box36647_15_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram377_run24 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram377_right : Option (Grid 11) := box36647_15_gram377_rightRows.map Grid.ofRows
private theorem box36647_15_gram377_right_eq : splitChild? row36647Orientation.signs box36647_15_gram377_run24 0 0 4 6 (-194956254764688) true = box36647_15_gram377_right := by decide +kernel

private def box36647_15_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram377_left.bind (run row36647Orientation.signs 8 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a9649864925471542154905470838073a05287427042504290a1804181a982a642a67495a4657465a16586a486949864956486546154))).map Grid.toRows)
private def box36647_15_gram378_run0 : Option (Grid 11) := box36647_15_gram378_run0Rows.map Grid.ofRows
private theorem box36647_15_gram378_run0_eq : (box36647_15_gram377_left.bind (run row36647Orientation.signs 8 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a9649864925471542154905470838073a05287427042504290a1804181a982a642a67495a4657465a16586a486949864956486546154)) = box36647_15_gram378_run0 := by decide +kernel

private def box36647_15_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram378_run0.bind (run row36647Orientation.signs 8 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a9649864925471542154905470838073a05287427042504290a1804181a982a642a67495a465))).map Grid.toRows)
private def box36647_15_gram378_run8 : Option (Grid 11) := box36647_15_gram378_run8Rows.map Grid.ofRows
private theorem box36647_15_gram378_run8_eq : (box36647_15_gram378_run0.bind (run row36647Orientation.signs 8 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a9649864925471542154905470838073a05287427042504290a1804181a982a642a67495a465)) = box36647_15_gram378_run8 := by decide +kernel

private def box36647_15_gram378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram378_run8.bind (run row36647Orientation.signs 8 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a9649864925471542154905470838073a05287427042))).map Grid.toRows)
private def box36647_15_gram378_run16 : Option (Grid 11) := box36647_15_gram378_run16Rows.map Grid.ofRows
private theorem box36647_15_gram378_run16_eq : (box36647_15_gram378_run8.bind (run row36647Orientation.signs 8 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a9649864925471542154905470838073a05287427042)) = box36647_15_gram378_run16 := by decide +kernel

private def box36647_15_gram378_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram378_run16.bind (run row36647Orientation.signs 8 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a96498649254))).map Grid.toRows)
private def box36647_15_gram378_run24 : Option (Grid 11) := box36647_15_gram378_run24Rows.map Grid.ofRows
private theorem box36647_15_gram378_run24_eq : (box36647_15_gram378_run16.bind (run row36647Orientation.signs 8 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a96498649254)) = box36647_15_gram378_run24 := by decide +kernel

private def box36647_15_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram378_run24.bind (run row36647Orientation.signs 8 0x40828072407287427042407174514051872071208210))).map Grid.toRows)
private def box36647_15_gram378_run32 : Option (Grid 11) := box36647_15_gram378_run32Rows.map Grid.ofRows
private theorem box36647_15_gram378_run32_eq : (box36647_15_gram378_run24.bind (run row36647Orientation.signs 8 0x40828072407287427042407174514051872071208210)) = box36647_15_gram378_run32 := by decide +kernel

private def box36647_15_gram378_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram378_run32.bind (run row36647Orientation.signs 3 0x408280724072))).map Grid.toRows)
private def box36647_15_gram378_run40 : Option (Grid 11) := box36647_15_gram378_run40Rows.map Grid.ofRows
private theorem box36647_15_gram378_run40_eq : (box36647_15_gram378_run32.bind (run row36647Orientation.signs 3 0x408280724072)) = box36647_15_gram378_run40 := by decide +kernel

private theorem box36647_15_gram378_run : box36647_15_gram377_left.bind (run row36647Orientation.signs 43 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a9649864925471542154905470838073a05287427042504290a1804181a982a642a67495a4657465a16586a486949864956486546154) = box36647_15_gram378_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a9649864925471542154905470838073a05287427042504290a1804181a982a642a67495a4657465a16586a486949864956486546154 box36647_15_gram378_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a9649864925471542154905470838073a05287427042504290a1804181a982a642a67495a465 box36647_15_gram378_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a9649864925471542154905470838073a05287427042 box36647_15_gram378_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a96498649254 box36647_15_gram378_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x40828072407287427042407174514051872071208210 box36647_15_gram378_run32_eq (box36647_15_gram378_run40_eq)))))

def box36647_15_gram378 : Tree 11 := .close 43 0x4082807240728742704240717451405187207120821082a980a990a8a098a084a9649864925471542154905470838073a05287427042504290a1804181a982a642a67495a4657465a16586a486949864956486546154
private theorem box36647_15_gram378_checked : box36647_15_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram377_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram378_run (by decide +kernel)

private def box36647_15_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram377_right.bind (run row36647Orientation.signs 8 0x40a88073a0626052874270428041a02182a981a942a67495a465a1652165986495646154))).map Grid.toRows)
private def box36647_15_gram379_run0 : Option (Grid 11) := box36647_15_gram379_run0Rows.map Grid.ofRows
private theorem box36647_15_gram379_run0_eq : (box36647_15_gram377_right.bind (run row36647Orientation.signs 8 0x40a88073a0626052874270428041a02182a981a942a67495a465a1652165986495646154)) = box36647_15_gram379_run0 := by decide +kernel

private def box36647_15_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram379_run0.bind (run row36647Orientation.signs 8 0x40a88073a0626052874270428041a02182a981a9))).map Grid.toRows)
private def box36647_15_gram379_run8 : Option (Grid 11) := box36647_15_gram379_run8Rows.map Grid.ofRows
private theorem box36647_15_gram379_run8_eq : (box36647_15_gram379_run0.bind (run row36647Orientation.signs 8 0x40a88073a0626052874270428041a02182a981a9)) = box36647_15_gram379_run8 := by decide +kernel

private def box36647_15_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram379_run8.bind (run row36647Orientation.signs 2 0x40a88073))).map Grid.toRows)
private def box36647_15_gram379_run16 : Option (Grid 11) := box36647_15_gram379_run16Rows.map Grid.ofRows
private theorem box36647_15_gram379_run16_eq : (box36647_15_gram379_run8.bind (run row36647Orientation.signs 2 0x40a88073)) = box36647_15_gram379_run16 := by decide +kernel

private theorem box36647_15_gram379_run : box36647_15_gram377_right.bind (run row36647Orientation.signs 18 0x40a88073a0626052874270428041a02182a981a942a67495a465a1652165986495646154) = box36647_15_gram379_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x40a88073a0626052874270428041a02182a981a942a67495a465a1652165986495646154 box36647_15_gram379_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x40a88073a0626052874270428041a02182a981a9 box36647_15_gram379_run8_eq (box36647_15_gram379_run16_eq))

def box36647_15_gram379 : Tree 11 := .close 18 0x40a88073a0626052874270428041a02182a981a942a67495a465a1652165986495646154
private theorem box36647_15_gram379_checked : box36647_15_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram377_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram379_run (by decide +kernel)

def box36647_15_gram377 : Tree 11 := .split 25 0x72a5a765a7917691a9614051502186a4915471542154a052504276514051502142a67495a465a16521659564815461544251 4 6 (-194956254764688) box36647_15_gram378 box36647_15_gram379
private theorem box36647_15_gram377_checked : box36647_15_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram376_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram377_run box36647_15_gram377_left_eq box36647_15_gram377_right_eq box36647_15_gram378_checked box36647_15_gram379_checked

private def box36647_15_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram376_right.bind (run row36647Orientation.signs 8 0x72a5a791a96186a491547154a05250424051502142a67495a465a16521659564815461544251))).map Grid.toRows)
private def box36647_15_gram380_run0 : Option (Grid 11) := box36647_15_gram380_run0Rows.map Grid.ofRows
private theorem box36647_15_gram380_run0_eq : (box36647_15_gram376_right.bind (run row36647Orientation.signs 8 0x72a5a791a96186a491547154a05250424051502142a67495a465a16521659564815461544251)) = box36647_15_gram380_run0 := by decide +kernel

private def box36647_15_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram380_run0.bind (run row36647Orientation.signs 8 0x72a5a791a96186a491547154a05250424051502142a6))).map Grid.toRows)
private def box36647_15_gram380_run8 : Option (Grid 11) := box36647_15_gram380_run8Rows.map Grid.ofRows
private theorem box36647_15_gram380_run8_eq : (box36647_15_gram380_run0.bind (run row36647Orientation.signs 8 0x72a5a791a96186a491547154a05250424051502142a6)) = box36647_15_gram380_run8 := by decide +kernel

private def box36647_15_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram380_run8.bind (run row36647Orientation.signs 3 0x72a5a791a961))).map Grid.toRows)
private def box36647_15_gram380_run16 : Option (Grid 11) := box36647_15_gram380_run16Rows.map Grid.ofRows
private theorem box36647_15_gram380_run16_eq : (box36647_15_gram380_run8.bind (run row36647Orientation.signs 3 0x72a5a791a961)) = box36647_15_gram380_run16 := by decide +kernel

private theorem box36647_15_gram380_run : box36647_15_gram376_right.bind (run row36647Orientation.signs 19 0x72a5a791a96186a491547154a05250424051502142a67495a465a16521659564815461544251) = box36647_15_gram380_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x72a5a791a96186a491547154a05250424051502142a67495a465a16521659564815461544251 box36647_15_gram380_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x72a5a791a96186a491547154a05250424051502142a6 box36647_15_gram380_run8_eq (box36647_15_gram380_run16_eq))

private def box36647_15_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram380_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram380_left : Option (Grid 11) := box36647_15_gram380_leftRows.map Grid.ofRows
private theorem box36647_15_gram380_left_eq : splitChild? row36647Orientation.signs box36647_15_gram380_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram380_left := by decide +kernel

private def box36647_15_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram380_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram380_right : Option (Grid 11) := box36647_15_gram380_rightRows.map Grid.ofRows
private theorem box36647_15_gram380_right_eq : splitChild? row36647Orientation.signs box36647_15_gram380_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram380_right := by decide +kernel

private def box36647_15_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram380_left.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a0849864915471542154905470838073a05287427042504290a1a9614051804181a982a642a67495a4657465a16586a49864956486546154))).map Grid.toRows)
private def box36647_15_gram381_run0 : Option (Grid 11) := box36647_15_gram381_run0Rows.map Grid.ofRows
private theorem box36647_15_gram381_run0_eq : (box36647_15_gram380_left.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a0849864915471542154905470838073a05287427042504290a1a9614051804181a982a642a67495a4657465a16586a49864956486546154)) = box36647_15_gram381_run0 := by decide +kernel

private def box36647_15_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram381_run0.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a0849864915471542154905470838073a05287427042504290a1a9614051804181a982a642a67495))).map Grid.toRows)
private def box36647_15_gram381_run8 : Option (Grid 11) := box36647_15_gram381_run8Rows.map Grid.ofRows
private theorem box36647_15_gram381_run8_eq : (box36647_15_gram381_run0.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a0849864915471542154905470838073a05287427042504290a1a9614051804181a982a642a67495)) = box36647_15_gram381_run8 := by decide +kernel

private def box36647_15_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram381_run8.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a0849864915471542154905470838073a052874270425042))).map Grid.toRows)
private def box36647_15_gram381_run16 : Option (Grid 11) := box36647_15_gram381_run16Rows.map Grid.ofRows
private theorem box36647_15_gram381_run16_eq : (box36647_15_gram381_run8.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a0849864915471542154905470838073a052874270425042)) = box36647_15_gram381_run16 := by decide +kernel

private def box36647_15_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram381_run16.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a084986491547154))).map Grid.toRows)
private def box36647_15_gram381_run24 : Option (Grid 11) := box36647_15_gram381_run24Rows.map Grid.ofRows
private theorem box36647_15_gram381_run24_eq : (box36647_15_gram381_run16.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a084986491547154)) = box36647_15_gram381_run24 := by decide +kernel

private def box36647_15_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram381_run24.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742769174514051702150217120821080a9))).map Grid.toRows)
private def box36647_15_gram381_run32 : Option (Grid 11) := box36647_15_gram381_run32Rows.map Grid.ofRows
private theorem box36647_15_gram381_run32_eq : (box36647_15_gram381_run24.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742769174514051702150217120821080a9)) = box36647_15_gram381_run32 := by decide +kernel

private def box36647_15_gram381_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram381_run32.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742))).map Grid.toRows)
private def box36647_15_gram381_run40 : Option (Grid 11) := box36647_15_gram381_run40Rows.map Grid.ofRows
private theorem box36647_15_gram381_run40_eq : (box36647_15_gram381_run32.bind (run row36647Orientation.signs 8 0xa075a765a08470838073807240728742)) = box36647_15_gram381_run40 := by decide +kernel

private theorem box36647_15_gram381_run : box36647_15_gram380_left.bind (run row36647Orientation.signs 48 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a0849864915471542154905470838073a05287427042504290a1a9614051804181a982a642a67495a4657465a16586a49864956486546154) = box36647_15_gram381_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a0849864915471542154905470838073a05287427042504290a1a9614051804181a982a642a67495a4657465a16586a49864956486546154 box36647_15_gram381_run0_eq (run_from_eq row36647Orientation.signs 8 32 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a0849864915471542154905470838073a05287427042504290a1a9614051804181a982a642a67495 box36647_15_gram381_run8_eq (run_from_eq row36647Orientation.signs 8 24 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a0849864915471542154905470838073a052874270425042 box36647_15_gram381_run16_eq (run_from_eq row36647Orientation.signs 8 16 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a084986491547154 box36647_15_gram381_run24_eq (run_from_eq row36647Orientation.signs 8 8 0xa075a765a08470838073807240728742769174514051702150217120821080a9 box36647_15_gram381_run32_eq (box36647_15_gram381_run40_eq)))))

def box36647_15_gram381 : Tree 11 := .close 48 0xa075a765a08470838073807240728742769174514051702150217120821080a990a8a09882a686a4a0849864915471542154905470838073a05287427042504290a1a9614051804181a982a642a67495a4657465a16586a49864956486546154
private theorem box36647_15_gram381_checked : box36647_15_gram381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram380_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram381_run (by decide +kernel)

private def box36647_15_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram380_right.bind (run row36647Orientation.signs 8 0x40a88073a06260528742a04270424051804182a981a942a67495a46598649564))).map Grid.toRows)
private def box36647_15_gram382_run0 : Option (Grid 11) := box36647_15_gram382_run0Rows.map Grid.ofRows
private theorem box36647_15_gram382_run0_eq : (box36647_15_gram380_right.bind (run row36647Orientation.signs 8 0x40a88073a06260528742a04270424051804182a981a942a67495a46598649564)) = box36647_15_gram382_run0 := by decide +kernel

private def box36647_15_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram382_run0.bind (run row36647Orientation.signs 8 0x40a88073a06260528742a04270424051))).map Grid.toRows)
private def box36647_15_gram382_run8 : Option (Grid 11) := box36647_15_gram382_run8Rows.map Grid.ofRows
private theorem box36647_15_gram382_run8_eq : (box36647_15_gram382_run0.bind (run row36647Orientation.signs 8 0x40a88073a06260528742a04270424051)) = box36647_15_gram382_run8 := by decide +kernel

private theorem box36647_15_gram382_run : box36647_15_gram380_right.bind (run row36647Orientation.signs 16 0x40a88073a06260528742a04270424051804182a981a942a67495a46598649564) = box36647_15_gram382_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x40a88073a06260528742a04270424051804182a981a942a67495a46598649564 box36647_15_gram382_run0_eq (box36647_15_gram382_run8_eq)

def box36647_15_gram382 : Tree 11 := .close 16 0x40a88073a06260528742a04270424051804182a981a942a67495a46598649564
private theorem box36647_15_gram382_checked : box36647_15_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram380_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram382_run (by decide +kernel)

def box36647_15_gram380 : Tree 11 := .split 19 0x72a5a791a96186a491547154a05250424051502142a67495a465a16521659564815461544251 4 6 (-194956254764688) box36647_15_gram381 box36647_15_gram382
private theorem box36647_15_gram380_checked : box36647_15_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram376_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram380_run box36647_15_gram380_left_eq box36647_15_gram380_right_eq box36647_15_gram381_checked box36647_15_gram382_checked

def box36647_15_gram376 : Tree 11 := .split 3 0x9051a2656152 4 5 (84448490776068) box36647_15_gram377 box36647_15_gram380
private theorem box36647_15_gram376_checked : box36647_15_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram375_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram376_run box36647_15_gram376_left_eq box36647_15_gram376_right_eq box36647_15_gram377_checked box36647_15_gram380_checked

private def box36647_15_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram375_right.bind (run row36647Orientation.signs 5 0x7465a265716595646152))).map Grid.toRows)
private def box36647_15_gram383_run0 : Option (Grid 11) := box36647_15_gram383_run0Rows.map Grid.ofRows
private theorem box36647_15_gram383_run0_eq : (box36647_15_gram375_right.bind (run row36647Orientation.signs 5 0x7465a265716595646152)) = box36647_15_gram383_run0 := by decide +kernel

private theorem box36647_15_gram383_run : box36647_15_gram375_right.bind (run row36647Orientation.signs 5 0x7465a265716595646152) = box36647_15_gram383_run0 :=
  box36647_15_gram383_run0_eq

private def box36647_15_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram383_run0 0 0 4 5 (84448490776068) false).map Grid.toRows)
private def box36647_15_gram383_left : Option (Grid 11) := box36647_15_gram383_leftRows.map Grid.ofRows
private theorem box36647_15_gram383_left_eq : splitChild? row36647Orientation.signs box36647_15_gram383_run0 0 0 4 5 (84448490776068) false = box36647_15_gram383_left := by decide +kernel

private def box36647_15_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram383_run0 0 0 4 5 (84448490776068) true).map Grid.toRows)
private def box36647_15_gram383_right : Option (Grid 11) := box36647_15_gram383_rightRows.map Grid.ofRows
private theorem box36647_15_gram383_right_eq : splitChild? row36647Orientation.signs box36647_15_gram383_run0 0 0 4 5 (84448490776068) true = box36647_15_gram383_right := by decide +kernel

private def box36647_15_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram383_left.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a7659864605270425042a7917691a9614051502186a4915471542154a45242a67495a465a165956486547654825461544251))).map Grid.toRows)
private def box36647_15_gram384_run0 : Option (Grid 11) := box36647_15_gram384_run0Rows.map Grid.ofRows
private theorem box36647_15_gram384_run0_eq : (box36647_15_gram383_left.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a7659864605270425042a7917691a9614051502186a4915471542154a45242a67495a465a165956486547654825461544251)) = box36647_15_gram384_run0 := by decide +kernel

private def box36647_15_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram384_run0.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a7659864605270425042a7917691a9614051502186a4915471542154a45242a67495))).map Grid.toRows)
private def box36647_15_gram384_run8 : Option (Grid 11) := box36647_15_gram384_run8Rows.map Grid.ofRows
private theorem box36647_15_gram384_run8_eq : (box36647_15_gram384_run0.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a7659864605270425042a7917691a9614051502186a4915471542154a45242a67495)) = box36647_15_gram384_run8 := by decide +kernel

private def box36647_15_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram384_run8.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a7659864605270425042a7917691a9614051))).map Grid.toRows)
private def box36647_15_gram384_run16 : Option (Grid 11) := box36647_15_gram384_run16Rows.map Grid.ofRows
private theorem box36647_15_gram384_run16_eq : (box36647_15_gram384_run8.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a7659864605270425042a7917691a9614051)) = box36647_15_gram384_run16 := by decide +kernel

private def box36647_15_gram384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram384_run16.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a765))).map Grid.toRows)
private def box36647_15_gram384_run24 : Option (Grid 11) := box36647_15_gram384_run24Rows.map Grid.ofRows
private theorem box36647_15_gram384_run24_eq : (box36647_15_gram384_run16.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a765)) = box36647_15_gram384_run24 := by decide +kernel

private def box36647_15_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram384_run24.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492))).map Grid.toRows)
private def box36647_15_gram384_run32 : Option (Grid 11) := box36647_15_gram384_run32Rows.map Grid.ofRows
private theorem box36647_15_gram384_run32_eq : (box36647_15_gram384_run24.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492)) = box36647_15_gram384_run32 := by decide +kernel

private def box36647_15_gram384_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram384_run32.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8))).map Grid.toRows)
private def box36647_15_gram384_run40 : Option (Grid 11) := box36647_15_gram384_run40Rows.map Grid.ofRows
private theorem box36647_15_gram384_run40_eq : (box36647_15_gram384_run32.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8)) = box36647_15_gram384_run40 := by decide +kernel

private def box36647_15_gram384_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram384_run40.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a342))).map Grid.toRows)
private def box36647_15_gram384_run48 : Option (Grid 11) := box36647_15_gram384_run48Rows.map Grid.ofRows
private theorem box36647_15_gram384_run48_eq : (box36647_15_gram384_run40.bind (run row36647Orientation.signs 8 0x5321213031203210539732979354315443a85397a342)) = box36647_15_gram384_run48 := by decide +kernel

private def box36647_15_gram384_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram384_run48.bind (run row36647Orientation.signs 3 0x532121303120))).map Grid.toRows)
private def box36647_15_gram384_run56 : Option (Grid 11) := box36647_15_gram384_run56Rows.map Grid.ofRows
private theorem box36647_15_gram384_run56_eq : (box36647_15_gram384_run48.bind (run row36647Orientation.signs 3 0x532121303120)) = box36647_15_gram384_run56 := by decide +kernel

private theorem box36647_15_gram384_run : box36647_15_gram383_left.bind (run row36647Orientation.signs 59 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a7659864605270425042a7917691a9614051502186a4915471542154a45242a67495a465a165956486547654825461544251) = box36647_15_gram384_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a7659864605270425042a7917691a9614051502186a4915471542154a45242a67495a465a165956486547654825461544251 box36647_15_gram384_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a7659864605270425042a7917691a9614051502186a4915471542154a45242a67495 box36647_15_gram384_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a7659864605270425042a7917691a9614051 box36647_15_gram384_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a765 box36647_15_gram384_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492 box36647_15_gram384_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8 box36647_15_gram384_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x5321213031203210539732979354315443a85397a342 box36647_15_gram384_run48_eq (box36647_15_gram384_run56_eq)))))))

def box36647_15_gram384 : Tree 11 := .close 59 0x5321213031203210539732979354315443a85397a34293a843a8a342324043a8a342327043a8708393728742a3617061312071547492637240518041327081a9927672a5a7659864605270425042a7917691a9614051502186a4915471542154a45242a67495a465a165956486547654825461544251
private theorem box36647_15_gram384_checked : box36647_15_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram383_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram384_run (by decide +kernel)

private def box36647_15_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram383_right.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691a96140515021927672a5915471542154a7917691a961765142a674957195a4657465a165956486548254915461544251))).map Grid.toRows)
private def box36647_15_gram385_run0 : Option (Grid 11) := box36647_15_gram385_run0Rows.map Grid.ofRows
private theorem box36647_15_gram385_run0_eq : (box36647_15_gram383_right.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691a96140515021927672a5915471542154a7917691a961765142a674957195a4657465a165956486548254915461544251)) = box36647_15_gram385_run0 := by decide +kernel

private def box36647_15_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram385_run0.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691a96140515021927672a5915471542154a7917691a961765142a674957195a465))).map Grid.toRows)
private def box36647_15_gram385_run8 : Option (Grid 11) := box36647_15_gram385_run8Rows.map Grid.ofRows
private theorem box36647_15_gram385_run8_eq : (box36647_15_gram385_run0.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691a96140515021927672a5915471542154a7917691a961765142a674957195a465)) = box36647_15_gram385_run8 := by decide +kernel

private def box36647_15_gram385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram385_run8.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691a96140515021927672a5915471542154))).map Grid.toRows)
private def box36647_15_gram385_run16 : Option (Grid 11) := box36647_15_gram385_run16Rows.map Grid.ofRows
private theorem box36647_15_gram385_run16_eq : (box36647_15_gram385_run8.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691a96140515021927672a5915471542154)) = box36647_15_gram385_run16 := by decide +kernel

private def box36647_15_gram385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram385_run16.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691))).map Grid.toRows)
private def box36647_15_gram385_run24 : Option (Grid 11) := box36647_15_gram385_run24Rows.map Grid.ofRows
private theorem box36647_15_gram385_run24_eq : (box36647_15_gram385_run16.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691)) = box36647_15_gram385_run24 := by decide +kernel

private def box36647_15_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram385_run24.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765))).map Grid.toRows)
private def box36647_15_gram385_run32 : Option (Grid 11) := box36647_15_gram385_run32Rows.map Grid.ofRows
private theorem box36647_15_gram385_run32_eq : (box36647_15_gram385_run24.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765)) = box36647_15_gram385_run32 := by decide +kernel

private def box36647_15_gram385_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram385_run32.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a361706171547492637276914051))).map Grid.toRows)
private def box36647_15_gram385_run40 : Option (Grid 11) := box36647_15_gram385_run40Rows.map Grid.ofRows
private theorem box36647_15_gram385_run40_eq : (box36647_15_gram385_run32.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a361706171547492637276914051)) = box36647_15_gram385_run40 := by decide +kernel

private def box36647_15_gram385_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram385_run40.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a765986470838742))).map Grid.toRows)
private def box36647_15_gram385_run48 : Option (Grid 11) := box36647_15_gram385_run48Rows.map Grid.ofRows
private theorem box36647_15_gram385_run48_eq : (box36647_15_gram385_run40.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a765986470838742)) = box36647_15_gram385_run48 := by decide +kernel

private def box36647_15_gram385_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram385_run48.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a3423270))).map Grid.toRows)
private def box36647_15_gram385_run56 : Option (Grid 11) := box36647_15_gram385_run56Rows.map Grid.ofRows
private theorem box36647_15_gram385_run56_eq : (box36647_15_gram385_run48.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a3423270)) = box36647_15_gram385_run56 := by decide +kernel

private def box36647_15_gram385_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram385_run56.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a34276913240))).map Grid.toRows)
private def box36647_15_gram385_run64 : Option (Grid 11) := box36647_15_gram385_run64Rows.map Grid.ofRows
private theorem box36647_15_gram385_run64_eq : (box36647_15_gram385_run56.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a34276913240)) = box36647_15_gram385_run64 := by decide +kernel

private def box36647_15_gram385_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram385_run64.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a342))).map Grid.toRows)
private def box36647_15_gram385_run72 : Option (Grid 11) := box36647_15_gram385_run72Rows.map Grid.ofRows
private theorem box36647_15_gram385_run72_eq : (box36647_15_gram385_run64.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197935471547432312043a853979372a342)) = box36647_15_gram385_run72 := by decide +kernel

private def box36647_15_gram385_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram385_run72.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197))).map Grid.toRows)
private def box36647_15_gram385_run80 : Option (Grid 11) := box36647_15_gram385_run80Rows.map Grid.ofRows
private theorem box36647_15_gram385_run80_eq : (box36647_15_gram385_run72.bind (run row36647Orientation.signs 8 0x54324351325131203210539732973197)) = box36647_15_gram385_run80 := by decide +kernel

private theorem box36647_15_gram385_run : box36647_15_gram383_right.bind (run row36647Orientation.signs 88 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691a96140515021927672a5915471542154a7917691a961765142a674957195a4657465a165956486548254915461544251) = box36647_15_gram385_run80 :=
  run_from_eq row36647Orientation.signs 8 80 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691a96140515021927672a5915471542154a7917691a961765142a674957195a4657465a165956486548254915461544251 box36647_15_gram385_run0_eq (run_from_eq row36647Orientation.signs 8 72 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691a96140515021927672a5915471542154a7917691a961765142a674957195a465 box36647_15_gram385_run8_eq (run_from_eq row36647Orientation.signs 8 64 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691a96140515021927672a5915471542154 box36647_15_gram385_run16_eq (run_from_eq row36647Orientation.signs 8 56 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691 box36647_15_gram385_run24_eq (run_from_eq row36647Orientation.signs 8 48 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765 box36647_15_gram385_run32_eq (run_from_eq row36647Orientation.signs 8 40 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a361706171547492637276914051 box36647_15_gram385_run40_eq (run_from_eq row36647Orientation.signs 8 32 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a765986470838742 box36647_15_gram385_run48_eq (run_from_eq row36647Orientation.signs 8 24 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a3423270 box36647_15_gram385_run56_eq (run_from_eq row36647Orientation.signs 8 16 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a34276913240 box36647_15_gram385_run64_eq (run_from_eq row36647Orientation.signs 8 8 0x54324351325131203210539732973197935471547432312043a853979372a342 box36647_15_gram385_run72_eq (box36647_15_gram385_run80_eq))))))))))

def box36647_15_gram385 : Tree 11 := .close 88 0x54324351325131203210539732973197935471547432312043a853979372a34293a843a8a475a7659864a3427691324086a943a8a475986471547492a342327086a943a89276a475a7659864708387427691a36170617154749263727691405180413270312086a981a9927672a5a765986471547492605270425042a7917691a96140515021927672a5915471542154a7917691a961765142a674957195a4657465a165956486548254915461544251
private theorem box36647_15_gram385_checked : box36647_15_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram383_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram385_run (by decide +kernel)

def box36647_15_gram383 : Tree 11 := .split 5 0x7465a265716595646152 4 5 (84448490776068) box36647_15_gram384 box36647_15_gram385
private theorem box36647_15_gram383_checked : box36647_15_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram375_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram383_run box36647_15_gram383_left_eq box36647_15_gram383_right_eq box36647_15_gram384_checked box36647_15_gram385_checked

def box36647_15_gram375 : Tree 11 := .split 8 0x91542154425142a621a6a46561949564 5 6 (90587810997658) box36647_15_gram376 box36647_15_gram383
private theorem box36647_15_gram375_checked : box36647_15_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram374_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram375_run box36647_15_gram375_left_eq box36647_15_gram375_right_eq box36647_15_gram376_checked box36647_15_gram383_checked

private def box36647_15_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram374_right.bind (run row36647Orientation.signs 7 0x425182542154425142a621a66194))).map Grid.toRows)
private def box36647_15_gram386_run0 : Option (Grid 11) := box36647_15_gram386_run0Rows.map Grid.ofRows
private theorem box36647_15_gram386_run0_eq : (box36647_15_gram374_right.bind (run row36647Orientation.signs 7 0x425182542154425142a621a66194)) = box36647_15_gram386_run0 := by decide +kernel

private theorem box36647_15_gram386_run : box36647_15_gram374_right.bind (run row36647Orientation.signs 7 0x425182542154425142a621a66194) = box36647_15_gram386_run0 :=
  box36647_15_gram386_run0_eq

private def box36647_15_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram386_run0 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram386_left : Option (Grid 11) := box36647_15_gram386_leftRows.map Grid.ofRows
private theorem box36647_15_gram386_left_eq : splitChild? row36647Orientation.signs box36647_15_gram386_run0 0 0 5 6 (90587810997658) false = box36647_15_gram386_left := by decide +kernel

private def box36647_15_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram386_run0 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram386_right : Option (Grid 11) := box36647_15_gram386_rightRows.map Grid.ofRows
private theorem box36647_15_gram386_right_eq : splitChild? row36647Orientation.signs box36647_15_gram386_run0 0 0 5 6 (90587810997658) true = box36647_15_gram386_right := by decide +kernel

private def box36647_15_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram386_left.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a49254715421547492a452a76142a672a59254a452a7917691a96142a691547154a452765142a67495a465a265a1657165956461546152))).map Grid.toRows)
private def box36647_15_gram387_run0 : Option (Grid 11) := box36647_15_gram387_run0Rows.map Grid.ofRows
private theorem box36647_15_gram387_run0_eq : (box36647_15_gram386_left.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a49254715421547492a452a76142a672a59254a452a7917691a96142a691547154a452765142a67495a465a265a1657165956461546152)) = box36647_15_gram387_run0 := by decide +kernel

private def box36647_15_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram387_run0.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a49254715421547492a452a76142a672a59254a452a7917691a96142a691547154a452765142a6))).map Grid.toRows)
private def box36647_15_gram387_run8 : Option (Grid 11) := box36647_15_gram387_run8Rows.map Grid.ofRows
private theorem box36647_15_gram387_run8_eq : (box36647_15_gram387_run0.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a49254715421547492a452a76142a672a59254a452a7917691a96142a691547154a452765142a6)) = box36647_15_gram387_run8 := by decide +kernel

private def box36647_15_gram387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram387_run8.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a49254715421547492a452a76142a672a59254a452a791))).map Grid.toRows)
private def box36647_15_gram387_run16 : Option (Grid 11) := box36647_15_gram387_run16Rows.map Grid.ofRows
private theorem box36647_15_gram387_run16_eq : (box36647_15_gram387_run8.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a49254715421547492a452a76142a672a59254a452a791)) = box36647_15_gram387_run16 := by decide +kernel

private def box36647_15_gram387_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram387_run16.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a4925471542154))).map Grid.toRows)
private def box36647_15_gram387_run24 : Option (Grid 11) := box36647_15_gram387_run24Rows.map Grid.ofRows
private theorem box36647_15_gram387_run24_eq : (box36647_15_gram387_run16.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a4925471542154)) = box36647_15_gram387_run24 := by decide +kernel

private def box36647_15_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram387_run24.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a761))).map Grid.toRows)
private def box36647_15_gram387_run32 : Option (Grid 11) := box36647_15_gram387_run32Rows.map Grid.ofRows
private theorem box36647_15_gram387_run32_eq : (box36647_15_gram387_run24.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a761)) = box36647_15_gram387_run32 := by decide +kernel

private def box36647_15_gram387_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram387_run32.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a765))).map Grid.toRows)
private def box36647_15_gram387_run40 : Option (Grid 11) := box36647_15_gram387_run40Rows.map Grid.ofRows
private theorem box36647_15_gram387_run40_eq : (box36647_15_gram387_run32.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a765)) = box36647_15_gram387_run40 := by decide +kernel

private def box36647_15_gram387_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram387_run40.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742))).map Grid.toRows)
private def box36647_15_gram387_run48 : Option (Grid 11) := box36647_15_gram387_run48Rows.map Grid.ofRows
private theorem box36647_15_gram387_run48_eq : (box36647_15_gram387_run40.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742)) = box36647_15_gram387_run48 := by decide +kernel

private def box36647_15_gram387_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram387_run48.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a084905470838073))).map Grid.toRows)
private def box36647_15_gram387_run56 : Option (Grid 11) := box36647_15_gram387_run56Rows.map Grid.ofRows
private theorem box36647_15_gram387_run56_eq : (box36647_15_gram387_run48.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a084905470838073)) = box36647_15_gram387_run56 := by decide +kernel

private def box36647_15_gram387_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram387_run56.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a9))).map Grid.toRows)
private def box36647_15_gram387_run64 : Option (Grid 11) := box36647_15_gram387_run64Rows.map Grid.ofRows
private theorem box36647_15_gram387_run64_eq : (box36647_15_gram387_run56.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a9)) = box36647_15_gram387_run64 := by decide +kernel

private def box36647_15_gram387_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram387_run64.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864))).map Grid.toRows)
private def box36647_15_gram387_run72 : Option (Grid 11) := box36647_15_gram387_run72Rows.map Grid.ofRows
private theorem box36647_15_gram387_run72_eq : (box36647_15_gram387_run64.bind (run row36647Orientation.signs 8 0x80737082807287428732827032708730821081a980a990a8a0989864)) = box36647_15_gram387_run72 := by decide +kernel

private def box36647_15_gram387_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram387_run72.bind (run row36647Orientation.signs 6 0x807370828072874287328270))).map Grid.toRows)
private def box36647_15_gram387_run80 : Option (Grid 11) := box36647_15_gram387_run80Rows.map Grid.ofRows
private theorem box36647_15_gram387_run80_eq : (box36647_15_gram387_run72.bind (run row36647Orientation.signs 6 0x807370828072874287328270)) = box36647_15_gram387_run80 := by decide +kernel

private theorem box36647_15_gram387_run : box36647_15_gram386_left.bind (run row36647Orientation.signs 86 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a49254715421547492a452a76142a672a59254a452a7917691a96142a691547154a452765142a67495a465a265a1657165956461546152) = box36647_15_gram387_run80 :=
  run_from_eq row36647Orientation.signs 8 78 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a49254715421547492a452a76142a672a59254a452a7917691a96142a691547154a452765142a67495a465a265a1657165956461546152 box36647_15_gram387_run0_eq (run_from_eq row36647Orientation.signs 8 70 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a49254715421547492a452a76142a672a59254a452a7917691a96142a691547154a452765142a6 box36647_15_gram387_run8_eq (run_from_eq row36647Orientation.signs 8 62 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a49254715421547492a452a76142a672a59254a452a791 box36647_15_gram387_run16_eq (run_from_eq row36647Orientation.signs 8 54 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a4925471542154 box36647_15_gram387_run24_eq (run_from_eq row36647Orientation.signs 8 46 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a761 box36647_15_gram387_run32_eq (run_from_eq row36647Orientation.signs 8 38 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a765 box36647_15_gram387_run40_eq (run_from_eq row36647Orientation.signs 8 30 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742 box36647_15_gram387_run48_eq (run_from_eq row36647Orientation.signs 8 22 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a084905470838073 box36647_15_gram387_run56_eq (run_from_eq row36647Orientation.signs 8 14 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a9 box36647_15_gram387_run64_eq (run_from_eq row36647Orientation.signs 8 6 0x80737082807287428732827032708730821081a980a990a8a0989864 box36647_15_gram387_run72_eq (box36647_15_gram387_run80_eq))))))))))

def box36647_15_gram387 : Tree 11 := .close 86 0x80737082807287428732827032708730821081a980a990a8a0989864708380739072874270424051821080a990a842a686a482a4a08490547083807390728742704270837492a452a0528742504240518041502182a981a972a5a76582a4986492542154749250427691a7614051502142a672a586a49254715421547492a452a76142a672a59254a452a7917691a96142a691547154a452765142a67495a465a265a1657165956461546152
private theorem box36647_15_gram387_checked : box36647_15_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram386_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram387_run (by decide +kernel)

private def box36647_15_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram386_right.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a498649254715421547492a4527042a791a9614051502142a686a49254915471542154a45242a67495a465a265a1657165956461546152))).map Grid.toRows)
private def box36647_15_gram388_run0 : Option (Grid 11) := box36647_15_gram388_run0Rows.map Grid.ofRows
private theorem box36647_15_gram388_run0_eq : (box36647_15_gram386_right.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a498649254715421547492a4527042a791a9614051502142a686a49254915471542154a45242a67495a465a265a1657165956461546152)) = box36647_15_gram388_run0 := by decide +kernel

private def box36647_15_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram388_run0.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a498649254715421547492a4527042a791a9614051502142a686a49254915471542154a45242a6))).map Grid.toRows)
private def box36647_15_gram388_run8 : Option (Grid 11) := box36647_15_gram388_run8Rows.map Grid.ofRows
private theorem box36647_15_gram388_run8_eq : (box36647_15_gram388_run0.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a498649254715421547492a4527042a791a9614051502142a686a49254915471542154a45242a6)) = box36647_15_gram388_run8 := by decide +kernel

private def box36647_15_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram388_run8.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a498649254715421547492a4527042a791a96140515021))).map Grid.toRows)
private def box36647_15_gram388_run16 : Option (Grid 11) := box36647_15_gram388_run16Rows.map Grid.ofRows
private theorem box36647_15_gram388_run16_eq : (box36647_15_gram388_run8.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a498649254715421547492a4527042a791a96140515021)) = box36647_15_gram388_run16 := by decide +kernel

private def box36647_15_gram388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram388_run16.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a4986492547154))).map Grid.toRows)
private def box36647_15_gram388_run24 : Option (Grid 11) := box36647_15_gram388_run24Rows.map Grid.ofRows
private theorem box36647_15_gram388_run24_eq : (box36647_15_gram388_run16.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a4986492547154)) = box36647_15_gram388_run24 := by decide +kernel

private def box36647_15_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram388_run24.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a7914051804150213270))).map Grid.toRows)
private def box36647_15_gram388_run32 : Option (Grid 11) := box36647_15_gram388_run32Rows.map Grid.ofRows
private theorem box36647_15_gram388_run32_eq : (box36647_15_gram388_run24.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a7914051804150213270)) = box36647_15_gram388_run32 := by decide +kernel

private def box36647_15_gram388_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram388_run32.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742))).map Grid.toRows)
private def box36647_15_gram388_run40 : Option (Grid 11) := box36647_15_gram388_run40Rows.map Grid.ofRows
private theorem box36647_15_gram388_run40_eq : (box36647_15_gram388_run32.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742)) = box36647_15_gram388_run40 := by decide +kernel

private def box36647_15_gram388_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram388_run40.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a4))).map Grid.toRows)
private def box36647_15_gram388_run48 : Option (Grid 11) := box36647_15_gram388_run48Rows.map Grid.ofRows
private theorem box36647_15_gram388_run48_eq : (box36647_15_gram388_run40.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a4)) = box36647_15_gram388_run48 := by decide +kernel

private def box36647_15_gram388_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram388_run48.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732))).map Grid.toRows)
private def box36647_15_gram388_run56 : Option (Grid 11) := box36647_15_gram388_run56Rows.map Grid.ofRows
private theorem box36647_15_gram388_run56_eq : (box36647_15_gram388_run48.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a76576949574765470838073749274828072874270428732)) = box36647_15_gram388_run56 := by decide +kernel

private def box36647_15_gram388_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram388_run56.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a765769495747654))).map Grid.toRows)
private def box36647_15_gram388_run64 : Option (Grid 11) := box36647_15_gram388_run64Rows.map Grid.ofRows
private theorem box36647_15_gram388_run64_eq : (box36647_15_gram388_run56.bind (run row36647Orientation.signs 8 0x40a840767495a0756075a765769495747654)) = box36647_15_gram388_run64 := by decide +kernel

private def box36647_15_gram388_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram388_run64.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_15_gram388_run72 : Option (Grid 11) := box36647_15_gram388_run72Rows.map Grid.ofRows
private theorem box36647_15_gram388_run72_eq : (box36647_15_gram388_run64.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_15_gram388_run72 := by decide +kernel

private theorem box36647_15_gram388_run : box36647_15_gram386_right.bind (run row36647Orientation.signs 73 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a498649254715421547492a4527042a791a9614051502142a686a49254915471542154a45242a67495a465a265a1657165956461546152) = box36647_15_gram388_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a498649254715421547492a4527042a791a9614051502142a686a49254915471542154a45242a67495a465a265a1657165956461546152 box36647_15_gram388_run0_eq (run_from_eq row36647Orientation.signs 8 57 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a498649254715421547492a4527042a791a9614051502142a686a49254915471542154a45242a6 box36647_15_gram388_run8_eq (run_from_eq row36647Orientation.signs 8 49 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a498649254715421547492a4527042a791a96140515021 box36647_15_gram388_run16_eq (run_from_eq row36647Orientation.signs 8 41 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a4986492547154 box36647_15_gram388_run24_eq (run_from_eq row36647Orientation.signs 8 33 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a7914051804150213270 box36647_15_gram388_run32_eq (run_from_eq row36647Orientation.signs 8 25 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742 box36647_15_gram388_run40_eq (run_from_eq row36647Orientation.signs 8 17 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a4 box36647_15_gram388_run48_eq (run_from_eq row36647Orientation.signs 8 9 0x40a840767495a0756075a76576949574765470838073749274828072874270428732 box36647_15_gram388_run56_eq (run_from_eq row36647Orientation.signs 8 1 0x40a840767495a0756075a765769495747654 box36647_15_gram388_run64_eq (box36647_15_gram388_run72_eq)))))))))

def box36647_15_gram388 : Tree 11 := .close 73 0x40a840767495a0756075a76576949574765470838073749274828072874270428732405150213240873043a842a672a582a49254215470837492a452a05260528742a34280427042a791405180415021327081a943a842a672a582a498649254715421547492a4527042a791a9614051502142a686a49254915471542154a45242a67495a465a265a1657165956461546152
private theorem box36647_15_gram388_checked : box36647_15_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram386_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram388_run (by decide +kernel)

def box36647_15_gram386 : Tree 11 := .split 7 0x425182542154425142a621a66194 5 6 (90587810997658) box36647_15_gram387 box36647_15_gram388
private theorem box36647_15_gram386_checked : box36647_15_gram386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram374_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram386_run box36647_15_gram386_left_eq box36647_15_gram386_right_eq box36647_15_gram387_checked box36647_15_gram388_checked

def box36647_15_gram374 : Tree 11 := .split 2 0x91549564 4 6 (-188816934543098) box36647_15_gram375 box36647_15_gram386
theorem box36647_15_gram374_checked : box36647_15_gram374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram373_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram374_run box36647_15_gram374_left_eq box36647_15_gram374_right_eq box36647_15_gram375_checked box36647_15_gram386_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
