module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11.Bounds

/-! # Gram checks for row 22706 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram27_right.bind (run row22706Orientation.signs 9 0xa732a253321021536490a351405121505310))).map Grid.toRows)
private def box22706_11_gram35_run0 : Option (Grid 12) := box22706_11_gram35_run0Rows.map Grid.ofRows
private theorem box22706_11_gram35_run0_eq : (box22706_11_gram27_right.bind (run row22706Orientation.signs 9 0xa732a253321021536490a351405121505310)) = box22706_11_gram35_run0 := by decide +kernel

private theorem box22706_11_gram35_run : box22706_11_gram27_right.bind (run row22706Orientation.signs 9 0xa732a253321021536490a351405121505310) = box22706_11_gram35_run0 :=
  box22706_11_gram35_run0_eq

private def box22706_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram35_run0 0 0 4 5 (105065011141223) false).map Grid.toRows)
private def box22706_11_gram35_left : Option (Grid 12) := box22706_11_gram35_leftRows.map Grid.ofRows
private theorem box22706_11_gram35_left_eq : splitChild? row22706Orientation.signs box22706_11_gram35_run0 0 0 4 5 (105065011141223) false = box22706_11_gram35_left := by decide +kernel

private def box22706_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram35_run0 0 0 4 5 (105065011141223) true).map Grid.toRows)
private def box22706_11_gram35_right : Option (Grid 12) := box22706_11_gram35_rightRows.map Grid.ofRows
private theorem box22706_11_gram35_right_eq : splitChild? row22706Orientation.signs box22706_11_gram35_run0 0 0 4 5 (105065011141223) true = box22706_11_gram35_right := by decide +kernel

private def box22706_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram35_left.bind (run row22706Orientation.signs 12 0xb2a68073a64070a4a2538571a351a05171a4a754a1544051))).map Grid.toRows)
private def box22706_11_gram36_run0 : Option (Grid 12) := box22706_11_gram36_run0Rows.map Grid.ofRows
private theorem box22706_11_gram36_run0_eq : (box22706_11_gram35_left.bind (run row22706Orientation.signs 12 0xb2a68073a64070a4a2538571a351a05171a4a754a1544051)) = box22706_11_gram36_run0 := by decide +kernel

private theorem box22706_11_gram36_run : box22706_11_gram35_left.bind (run row22706Orientation.signs 12 0xb2a68073a64070a4a2538571a351a05171a4a754a1544051) = box22706_11_gram36_run0 :=
  box22706_11_gram36_run0_eq

private def box22706_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram36_run0 0 0 0 5 (199159100897893) false).map Grid.toRows)
private def box22706_11_gram36_left : Option (Grid 12) := box22706_11_gram36_leftRows.map Grid.ofRows
private theorem box22706_11_gram36_left_eq : splitChild? row22706Orientation.signs box22706_11_gram36_run0 0 0 0 5 (199159100897893) false = box22706_11_gram36_left := by decide +kernel

private def box22706_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram36_run0 0 0 0 5 (199159100897893) true).map Grid.toRows)
private def box22706_11_gram36_right : Option (Grid 12) := box22706_11_gram36_rightRows.map Grid.ofRows
private theorem box22706_11_gram36_right_eq : splitChild? row22706Orientation.signs box22706_11_gram36_run0 0 0 0 5 (199159100897893) true = box22706_11_gram36_right := by decide +kernel

private def box22706_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram36_left.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b1a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b296b0646052b9a0b4a06490b083b3a2b0a292a0b2a671a4a754b083a2538053b3a2a940a64065403210b4a5b5838073a253b3a260527532a3517351a051405185313250215065405310))).map Grid.toRows)
private def box22706_11_gram37_run0 : Option (Grid 12) := box22706_11_gram37_run0Rows.map Grid.ofRows
private theorem box22706_11_gram37_run0_eq : (box22706_11_gram36_left.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b1a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b296b0646052b9a0b4a06490b083b3a2b0a292a0b2a671a4a754b083a2538053b3a2a940a64065403210b4a5b5838073a253b3a260527532a3517351a051405185313250215065405310)) = box22706_11_gram37_run0 := by decide +kernel

private def box22706_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram37_run0.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b1a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b296b0646052b9a0b4a0))).map Grid.toRows)
private def box22706_11_gram37_run32 : Option (Grid 12) := box22706_11_gram37_run32Rows.map Grid.ofRows
private theorem box22706_11_gram37_run32_eq : (box22706_11_gram37_run0.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b1a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b296b0646052b9a0b4a0)) = box22706_11_gram37_run32 := by decide +kernel

private def box22706_11_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram37_run32.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b1a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b4a06490b940b296b064b083))).map Grid.toRows)
private def box22706_11_gram37_run64 : Option (Grid 12) := box22706_11_gram37_run64Rows.map Grid.ofRows
private theorem box22706_11_gram37_run64_eq : (box22706_11_gram37_run32.bind (run row22706Orientation.signs 32 0xb296b064b083b3a2b1a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b4a06490b940b296b064b083)) = box22706_11_gram37_run64 := by decide +kernel

private theorem box22706_11_gram37_run : box22706_11_gram36_left.bind (run row22706Orientation.signs 96 0xb296b064b083b3a2b1a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b296b0646052b9a0b4a06490b083b3a2b0a292a0b2a671a4a754b083a2538053b3a2a940a64065403210b4a5b5838073a253b3a260527532a3517351a051405185313250215065405310) = box22706_11_gram37_run64 :=
  run_from_eq row22706Orientation.signs 32 64 0xb296b064b083b3a2b1a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b296b0646052b9a0b4a06490b083b3a2b0a292a0b2a671a4a754b083a2538053b3a2a940a64065403210b4a5b5838073a253b3a260527532a3517351a051405185313250215065405310 box22706_11_gram37_run0_eq (run_from_eq row22706Orientation.signs 32 32 0xb296b064b083b3a2b1a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b296b0646052b9a0b4a0 box22706_11_gram37_run32_eq (box22706_11_gram37_run64_eq))

private def box22706_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram37_run64 0 0 4 5 (99676373839904) false).map Grid.toRows)
private def box22706_11_gram37_left : Option (Grid 12) := box22706_11_gram37_leftRows.map Grid.ofRows
private theorem box22706_11_gram37_left_eq : splitChild? row22706Orientation.signs box22706_11_gram37_run64 0 0 4 5 (99676373839904) false = box22706_11_gram37_left := by decide +kernel

private def box22706_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram37_run64 0 0 4 5 (99676373839904) true).map Grid.toRows)
private def box22706_11_gram37_right : Option (Grid 12) := box22706_11_gram37_rightRows.map Grid.ofRows
private theorem box22706_11_gram37_right_eq : splitChild? row22706Orientation.signs box22706_11_gram37_run64 0 0 4 5 (99676373839904) true = box22706_11_gram37_right := by decide +kernel

private def box22706_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram37_left.bind (run row22706Orientation.signs 32 0xb1a2b182b172813282b1b271213032b8b29692a3a253b3a2b1a282b1b781b2718271a341b940a940b296b1a571a4b064a754a154a054b083b3a2b1a2b78143514051b4a0b940b540))).map Grid.toRows)
private def box22706_11_gram38_run0 : Option (Grid 12) := box22706_11_gram38_run0Rows.map Grid.ofRows
private theorem box22706_11_gram38_run0_eq : (box22706_11_gram37_left.bind (run row22706Orientation.signs 32 0xb1a2b182b172813282b1b271213032b8b29692a3a253b3a2b1a282b1b781b2718271a341b940a940b296b1a571a4b064a754a154a054b083b3a2b1a2b78143514051b4a0b940b540)) = box22706_11_gram38_run0 := by decide +kernel

private def box22706_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram38_run0.bind (run row22706Orientation.signs 4 0xb1a2b182b1728132))).map Grid.toRows)
private def box22706_11_gram38_run32 : Option (Grid 12) := box22706_11_gram38_run32Rows.map Grid.ofRows
private theorem box22706_11_gram38_run32_eq : (box22706_11_gram38_run0.bind (run row22706Orientation.signs 4 0xb1a2b182b1728132)) = box22706_11_gram38_run32 := by decide +kernel

private theorem box22706_11_gram38_run : box22706_11_gram37_left.bind (run row22706Orientation.signs 36 0xb1a2b182b172813282b1b271213032b8b29692a3a253b3a2b1a282b1b781b2718271a341b940a940b296b1a571a4b064a754a154a054b083b3a2b1a2b78143514051b4a0b940b540) = box22706_11_gram38_run32 :=
  run_from_eq row22706Orientation.signs 32 4 0xb1a2b182b172813282b1b271213032b8b29692a3a253b3a2b1a282b1b781b2718271a341b940a940b296b1a571a4b064a754a154a054b083b3a2b1a2b78143514051b4a0b940b540 box22706_11_gram38_run0_eq (box22706_11_gram38_run32_eq)

def box22706_11_gram38 : Tree 12 := .close 36 0xb1a2b182b172813282b1b271213032b8b29692a3a253b3a2b1a282b1b781b2718271a341b940a940b296b1a571a4b064a754a154a054b083b3a2b1a2b78143514051b4a0b940b540
private theorem box22706_11_gram38_checked : box22706_11_gram38.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box22706_11_gram38_run (by decide +kernel)

private def box22706_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram37_right.bind (run row22706Orientation.signs 17 0x32b8b296b3a282b18271b9a092a0a940b1a571a4a754a354a154a05443514051b540))).map Grid.toRows)
private def box22706_11_gram39_run0 : Option (Grid 12) := box22706_11_gram39_run0Rows.map Grid.ofRows
private theorem box22706_11_gram39_run0_eq : (box22706_11_gram37_right.bind (run row22706Orientation.signs 17 0x32b8b296b3a282b18271b9a092a0a940b1a571a4a754a354a154a05443514051b540)) = box22706_11_gram39_run0 := by decide +kernel

private theorem box22706_11_gram39_run : box22706_11_gram37_right.bind (run row22706Orientation.signs 17 0x32b8b296b3a282b18271b9a092a0a940b1a571a4a754a354a154a05443514051b540) = box22706_11_gram39_run0 :=
  box22706_11_gram39_run0_eq

def box22706_11_gram39 : Tree 12 := .close 17 0x32b8b296b3a282b18271b9a092a0a940b1a571a4a754a354a154a05443514051b540
private theorem box22706_11_gram39_checked : box22706_11_gram39.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box22706_11_gram39_run (by decide +kernel)

def box22706_11_gram37 : Tree 12 := .split 96 0xb296b064b083b3a2b1a2b4a0b940b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b4a06490b940b296b064b083b3a26052b4a06490b9406540b296b064b083b3a26052b4a0b9406540b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b296b0646052b9a0b4a06490b083b3a2b0a292a0b2a671a4a754b083a2538053b3a2a940a64065403210b4a5b5838073a253b3a260527532a3517351a051405185313250215065405310 4 5 (99676373839904) box22706_11_gram38 box22706_11_gram39
private theorem box22706_11_gram37_checked : box22706_11_gram37.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box22706_11_gram37_run box22706_11_gram37_left_eq box22706_11_gram37_right_eq box22706_11_gram38_checked box22706_11_gram39_checked

private def box22706_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram36_right.bind (run row22706Orientation.signs 27 0xb2a6b054b5838073b043b3a2b4a0a6403210b2a6b4a570a4a754a054b583b083a2532153b043b3a27532a35143514051325021505310))).map Grid.toRows)
private def box22706_11_gram40_run0 : Option (Grid 12) := box22706_11_gram40_run0Rows.map Grid.ofRows
private theorem box22706_11_gram40_run0_eq : (box22706_11_gram36_right.bind (run row22706Orientation.signs 27 0xb2a6b054b5838073b043b3a2b4a0a6403210b2a6b4a570a4a754a054b583b083a2532153b043b3a27532a35143514051325021505310)) = box22706_11_gram40_run0 := by decide +kernel

private theorem box22706_11_gram40_run : box22706_11_gram36_right.bind (run row22706Orientation.signs 27 0xb2a6b054b5838073b043b3a2b4a0a6403210b2a6b4a570a4a754a054b583b083a2532153b043b3a27532a35143514051325021505310) = box22706_11_gram40_run0 :=
  box22706_11_gram40_run0_eq

private def box22706_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram40_run0 0 0 4 5 (99676373839904) false).map Grid.toRows)
private def box22706_11_gram40_left : Option (Grid 12) := box22706_11_gram40_leftRows.map Grid.ofRows
private theorem box22706_11_gram40_left_eq : splitChild? row22706Orientation.signs box22706_11_gram40_run0 0 0 4 5 (99676373839904) false = box22706_11_gram40_left := by decide +kernel

private def box22706_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram40_run0 0 0 4 5 (99676373839904) true).map Grid.toRows)
private def box22706_11_gram40_right : Option (Grid 12) := box22706_11_gram40_rightRows.map Grid.ofRows
private theorem box22706_11_gram40_right_eq : splitChild? row22706Orientation.signs box22706_11_gram40_run0 0 0 4 5 (99676373839904) true = box22706_11_gram40_right := by decide +kernel

private def box22706_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram40_left.bind (run row22706Orientation.signs 32 0x32b8b296b974b3a2b472976276b182b1b781b271b721b4a0b296b1a2617276b1b781b9a092a0b2966193b283b083b9a2b3a2b1a2b0a26352615282716540b29671a4a7549754a25342532153b9a2753292a032a0a9409540b29692a390a3a253a351a051b9a092a0a940a154a054b08391439043b3a2b0a243514051))).map Grid.toRows)
private def box22706_11_gram41_run0 : Option (Grid 12) := box22706_11_gram41_run0Rows.map Grid.ofRows
private theorem box22706_11_gram41_run0_eq : (box22706_11_gram40_left.bind (run row22706Orientation.signs 32 0x32b8b296b974b3a2b472976276b182b1b781b271b721b4a0b296b1a2617276b1b781b9a092a0b2966193b283b083b9a2b3a2b1a2b0a26352615282716540b29671a4a7549754a25342532153b9a2753292a032a0a9409540b29692a390a3a253a351a051b9a092a0a940a154a054b08391439043b3a2b0a243514051)) = box22706_11_gram41_run0 := by decide +kernel

private def box22706_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram41_run0.bind (run row22706Orientation.signs 30 0x32b8b296b974b3a2b472976276b182b1b781b271b721b4a0b296b1a2617276b1b781b9a092a0b2966193b283b083b9a2b3a2b1a2b0a2635261528271))).map Grid.toRows)
private def box22706_11_gram41_run32 : Option (Grid 12) := box22706_11_gram41_run32Rows.map Grid.ofRows
private theorem box22706_11_gram41_run32_eq : (box22706_11_gram41_run0.bind (run row22706Orientation.signs 30 0x32b8b296b974b3a2b472976276b182b1b781b271b721b4a0b296b1a2617276b1b781b9a092a0b2966193b283b083b9a2b3a2b1a2b0a2635261528271)) = box22706_11_gram41_run32 := by decide +kernel

private theorem box22706_11_gram41_run : box22706_11_gram40_left.bind (run row22706Orientation.signs 62 0x32b8b296b974b3a2b472976276b182b1b781b271b721b4a0b296b1a2617276b1b781b9a092a0b2966193b283b083b9a2b3a2b1a2b0a26352615282716540b29671a4a7549754a25342532153b9a2753292a032a0a9409540b29692a390a3a253a351a051b9a092a0a940a154a054b08391439043b3a2b0a243514051) = box22706_11_gram41_run32 :=
  run_from_eq row22706Orientation.signs 32 30 0x32b8b296b974b3a2b472976276b182b1b781b271b721b4a0b296b1a2617276b1b781b9a092a0b2966193b283b083b9a2b3a2b1a2b0a26352615282716540b29671a4a7549754a25342532153b9a2753292a032a0a9409540b29692a390a3a253a351a051b9a092a0a940a154a054b08391439043b3a2b0a243514051 box22706_11_gram41_run0_eq (box22706_11_gram41_run32_eq)

def box22706_11_gram41 : Tree 12 := .close 62 0x32b8b296b974b3a2b472976276b182b1b781b271b721b4a0b296b1a2617276b1b781b9a092a0b2966193b283b083b9a2b3a2b1a2b0a26352615282716540b29671a4a7549754a25342532153b9a2753292a032a0a9409540b29692a390a3a253a351a051b9a092a0a940a154a054b08391439043b3a2b0a243514051
private theorem box22706_11_gram41_checked : box22706_11_gram41.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box22706_11_gram41_run (by decide +kernel)

private def box22706_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram40_right.bind (run row22706Orientation.signs 32 0x312032b8b296b3a282b1b9a0b296b083b3a2b1a2b0a28271b9a0b29671a4b064a754b0832153b3a27532b9a0b4a092a032a06490a940b296b06490a3a253a351a051b9a0b4a092a06490a940a154a054b0839043b3a2b0a243514051))).map Grid.toRows)
private def box22706_11_gram42_run0 : Option (Grid 12) := box22706_11_gram42_run0Rows.map Grid.ofRows
private theorem box22706_11_gram42_run0_eq : (box22706_11_gram40_right.bind (run row22706Orientation.signs 32 0x312032b8b296b3a282b1b9a0b296b083b3a2b1a2b0a28271b9a0b29671a4b064a754b0832153b3a27532b9a0b4a092a032a06490a940b296b06490a3a253a351a051b9a0b4a092a06490a940a154a054b0839043b3a2b0a243514051)) = box22706_11_gram42_run0 := by decide +kernel

private def box22706_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram42_run0.bind (run row22706Orientation.signs 14 0x312032b8b296b3a282b1b9a0b296b083b3a2b1a2b0a28271b9a0b296))).map Grid.toRows)
private def box22706_11_gram42_run32 : Option (Grid 12) := box22706_11_gram42_run32Rows.map Grid.ofRows
private theorem box22706_11_gram42_run32_eq : (box22706_11_gram42_run0.bind (run row22706Orientation.signs 14 0x312032b8b296b3a282b1b9a0b296b083b3a2b1a2b0a28271b9a0b296)) = box22706_11_gram42_run32 := by decide +kernel

private theorem box22706_11_gram42_run : box22706_11_gram40_right.bind (run row22706Orientation.signs 46 0x312032b8b296b3a282b1b9a0b296b083b3a2b1a2b0a28271b9a0b29671a4b064a754b0832153b3a27532b9a0b4a092a032a06490a940b296b06490a3a253a351a051b9a0b4a092a06490a940a154a054b0839043b3a2b0a243514051) = box22706_11_gram42_run32 :=
  run_from_eq row22706Orientation.signs 32 14 0x312032b8b296b3a282b1b9a0b296b083b3a2b1a2b0a28271b9a0b29671a4b064a754b0832153b3a27532b9a0b4a092a032a06490a940b296b06490a3a253a351a051b9a0b4a092a06490a940a154a054b0839043b3a2b0a243514051 box22706_11_gram42_run0_eq (box22706_11_gram42_run32_eq)

def box22706_11_gram42 : Tree 12 := .close 46 0x312032b8b296b3a282b1b9a0b296b083b3a2b1a2b0a28271b9a0b29671a4b064a754b0832153b3a27532b9a0b4a092a032a06490a940b296b06490a3a253a351a051b9a0b4a092a06490a940a154a054b0839043b3a2b0a243514051
private theorem box22706_11_gram42_checked : box22706_11_gram42.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box22706_11_gram42_run (by decide +kernel)

def box22706_11_gram40 : Tree 12 := .split 27 0xb2a6b054b5838073b043b3a2b4a0a6403210b2a6b4a570a4a754a054b583b083a2532153b043b3a27532a35143514051325021505310 4 5 (99676373839904) box22706_11_gram41 box22706_11_gram42
private theorem box22706_11_gram40_checked : box22706_11_gram40.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box22706_11_gram40_run box22706_11_gram40_left_eq box22706_11_gram40_right_eq box22706_11_gram41_checked box22706_11_gram42_checked

def box22706_11_gram36 : Tree 12 := .split 12 0xb2a68073a64070a4a2538571a351a05171a4a754a1544051 0 5 (199159100897893) box22706_11_gram37 box22706_11_gram40
private theorem box22706_11_gram36_checked : box22706_11_gram36.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box22706_11_gram36_run box22706_11_gram36_left_eq box22706_11_gram36_right_eq box22706_11_gram37_checked box22706_11_gram40_checked

private def box22706_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram35_right.bind (run row22706Orientation.signs 7 0xb2a6a640a253a351a051a1544051))).map Grid.toRows)
private def box22706_11_gram43_run0 : Option (Grid 12) := box22706_11_gram43_run0Rows.map Grid.ofRows
private theorem box22706_11_gram43_run0_eq : (box22706_11_gram35_right.bind (run row22706Orientation.signs 7 0xb2a6a640a253a351a051a1544051)) = box22706_11_gram43_run0 := by decide +kernel

private theorem box22706_11_gram43_run : box22706_11_gram35_right.bind (run row22706Orientation.signs 7 0xb2a6a640a253a351a051a1544051) = box22706_11_gram43_run0 :=
  box22706_11_gram43_run0_eq

private def box22706_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram43_run0 0 0 0 5 (199159100897893) false).map Grid.toRows)
private def box22706_11_gram43_left : Option (Grid 12) := box22706_11_gram43_leftRows.map Grid.ofRows
private theorem box22706_11_gram43_left_eq : splitChild? row22706Orientation.signs box22706_11_gram43_run0 0 0 0 5 (199159100897893) false = box22706_11_gram43_left := by decide +kernel

private def box22706_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram43_run0 0 0 0 5 (199159100897893) true).map Grid.toRows)
private def box22706_11_gram43_right : Option (Grid 12) := box22706_11_gram43_rightRows.map Grid.ofRows
private theorem box22706_11_gram43_right_eq : splitChild? row22706Orientation.signs box22706_11_gram43_run0 0 0 0 5 (199159100897893) true = box22706_11_gram43_right := by decide +kernel

private def box22706_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram43_left.bind (run row22706Orientation.signs 32 0xb2818231213032b8b187b29681b2b3a2b182b172b13282b1b721b940b296b083b3a2b172b072b132b781b4a0b940b296b064b283b083b3a2b1a2b9a0b4a0b296b1a5b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a0b2a671a470a4b064a754b054b083b3a275328032b4a092a06490a940a6403210b2a6b4a5b583b083a253b3a260528271a3517351a051805140513250215065405310))).map Grid.toRows)
private def box22706_11_gram44_run0 : Option (Grid 12) := box22706_11_gram44_run0Rows.map Grid.ofRows
private theorem box22706_11_gram44_run0_eq : (box22706_11_gram43_left.bind (run row22706Orientation.signs 32 0xb2818231213032b8b187b29681b2b3a2b182b172b13282b1b721b940b296b083b3a2b172b072b132b781b4a0b940b296b064b283b083b3a2b1a2b9a0b4a0b296b1a5b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a0b2a671a470a4b064a754b054b083b3a275328032b4a092a06490a940a6403210b2a6b4a5b583b083a253b3a260528271a3517351a051805140513250215065405310)) = box22706_11_gram44_run0 := by decide +kernel

private def box22706_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram44_run0.bind (run row22706Orientation.signs 32 0xb2818231213032b8b187b29681b2b3a2b182b172b13282b1b721b940b296b083b3a2b172b072b132b781b4a0b940b296b064b283b083b3a2b1a2b9a0b4a0b296b1a5b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a0b2a6))).map Grid.toRows)
private def box22706_11_gram44_run32 : Option (Grid 12) := box22706_11_gram44_run32Rows.map Grid.ofRows
private theorem box22706_11_gram44_run32_eq : (box22706_11_gram44_run0.bind (run row22706Orientation.signs 32 0xb2818231213032b8b187b29681b2b3a2b182b172b13282b1b721b940b296b083b3a2b172b072b132b781b4a0b940b296b064b283b083b3a2b1a2b9a0b4a0b296b1a5b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a0b2a6)) = box22706_11_gram44_run32 := by decide +kernel

private def box22706_11_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram44_run32.bind (run row22706Orientation.signs 14 0xb2818231213032b8b187b29681b2b3a2b182b172b13282b1b721b940))).map Grid.toRows)
private def box22706_11_gram44_run64 : Option (Grid 12) := box22706_11_gram44_run64Rows.map Grid.ofRows
private theorem box22706_11_gram44_run64_eq : (box22706_11_gram44_run32.bind (run row22706Orientation.signs 14 0xb2818231213032b8b187b29681b2b3a2b182b172b13282b1b721b940)) = box22706_11_gram44_run64 := by decide +kernel

private theorem box22706_11_gram44_run : box22706_11_gram43_left.bind (run row22706Orientation.signs 78 0xb2818231213032b8b187b29681b2b3a2b182b172b13282b1b721b940b296b083b3a2b172b072b132b781b4a0b940b296b064b283b083b3a2b1a2b9a0b4a0b296b1a5b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a0b2a671a470a4b064a754b054b083b3a275328032b4a092a06490a940a6403210b2a6b4a5b583b083a253b3a260528271a3517351a051805140513250215065405310) = box22706_11_gram44_run64 :=
  run_from_eq row22706Orientation.signs 32 46 0xb2818231213032b8b187b29681b2b3a2b182b172b13282b1b721b940b296b083b3a2b172b072b132b781b4a0b940b296b064b283b083b3a2b1a2b9a0b4a0b296b1a5b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a0b2a671a470a4b064a754b054b083b3a275328032b4a092a06490a940a6403210b2a6b4a5b583b083a253b3a260528271a3517351a051805140513250215065405310 box22706_11_gram44_run0_eq (run_from_eq row22706Orientation.signs 32 14 0xb2818231213032b8b187b29681b2b3a2b182b172b13282b1b721b940b296b083b3a2b172b072b132b781b4a0b940b296b064b283b083b3a2b1a2b9a0b4a0b296b1a5b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a0b2a6 box22706_11_gram44_run32_eq (box22706_11_gram44_run64_eq))

def box22706_11_gram44 : Tree 12 := .close 78 0xb2818231213032b8b187b29681b2b3a2b182b172b13282b1b721b940b296b083b3a2b172b072b132b781b4a0b940b296b064b283b083b3a2b1a2b9a0b4a0b296b1a5b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a0b2a671a470a4b064a754b054b083b3a275328032b4a092a06490a940a6403210b2a6b4a5b583b083a253b3a260528271a3517351a051805140513250215065405310
private theorem box22706_11_gram44_checked : box22706_11_gram44.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box22706_11_gram44_run (by decide +kernel)

private def box22706_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram43_right.bind (run row22706Orientation.signs 32 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b4a0b940b296b064b283b083b3a2b4a0b9403210b29670a4b064b0832153b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a03210b29671a4b064b9a0b4a0a754b054b583b0832153b3a28532753285718271b4a03210b2a671a4b054b08380732153b043b3a2b4a092a0a940a6403210b2a6b4a570a4a754b583b083a2532153b043b3a27532a3514351a0514051325021505310))).map Grid.toRows)
private def box22706_11_gram45_run0 : Option (Grid 12) := box22706_11_gram45_run0Rows.map Grid.ofRows
private theorem box22706_11_gram45_run0_eq : (box22706_11_gram43_right.bind (run row22706Orientation.signs 32 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b4a0b940b296b064b283b083b3a2b4a0b9403210b29670a4b064b0832153b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a03210b29671a4b064b9a0b4a0a754b054b583b0832153b3a28532753285718271b4a03210b2a671a4b054b08380732153b043b3a2b4a092a0a940a6403210b2a6b4a570a4a754b583b083a2532153b043b3a27532a3514351a0514051325021505310)) = box22706_11_gram45_run0 := by decide +kernel

private def box22706_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram45_run0.bind (run row22706Orientation.signs 32 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b4a0b940b296b064b283b083b3a2b4a0b9403210b29670a4b064b0832153b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a03210b29671a4b064b9a0b4a0a754b054b583b0832153b3a28532753285718271b4a0))).map Grid.toRows)
private def box22706_11_gram45_run32 : Option (Grid 12) := box22706_11_gram45_run32Rows.map Grid.ofRows
private theorem box22706_11_gram45_run32_eq : (box22706_11_gram45_run0.bind (run row22706Orientation.signs 32 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b4a0b940b296b064b283b083b3a2b4a0b9403210b29670a4b064b0832153b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a03210b29671a4b064b9a0b4a0a754b054b583b0832153b3a28532753285718271b4a0)) = box22706_11_gram45_run32 := by decide +kernel

private def box22706_11_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram45_run32.bind (run row22706Orientation.signs 32 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b4a0b940b296b064b283b083b3a2b4a0b9403210b29670a4b064b0832153b3a2b4a0b940b296b064b083b3a2))).map Grid.toRows)
private def box22706_11_gram45_run64 : Option (Grid 12) := box22706_11_gram45_run64Rows.map Grid.ofRows
private theorem box22706_11_gram45_run64_eq : (box22706_11_gram45_run32.bind (run row22706Orientation.signs 32 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b4a0b940b296b064b283b083b3a2b4a0b9403210b29670a4b064b0832153b3a2b4a0b940b296b064b083b3a2)) = box22706_11_gram45_run64 := by decide +kernel

private def box22706_11_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram45_run64.bind (run row22706Orientation.signs 12 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083))).map Grid.toRows)
private def box22706_11_gram45_run96 : Option (Grid 12) := box22706_11_gram45_run96Rows.map Grid.ofRows
private theorem box22706_11_gram45_run96_eq : (box22706_11_gram45_run64.bind (run row22706Orientation.signs 12 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083)) = box22706_11_gram45_run96 := by decide +kernel

private theorem box22706_11_gram45_run : box22706_11_gram43_right.bind (run row22706Orientation.signs 108 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b4a0b940b296b064b283b083b3a2b4a0b9403210b29670a4b064b0832153b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a03210b29671a4b064b9a0b4a0a754b054b583b0832153b3a28532753285718271b4a03210b2a671a4b054b08380732153b043b3a2b4a092a0a940a6403210b2a6b4a570a4a754b583b083a2532153b043b3a27532a3514351a0514051325021505310) = box22706_11_gram45_run96 :=
  run_from_eq row22706Orientation.signs 32 76 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b4a0b940b296b064b283b083b3a2b4a0b9403210b29670a4b064b0832153b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a03210b29671a4b064b9a0b4a0a754b054b583b0832153b3a28532753285718271b4a03210b2a671a4b054b08380732153b043b3a2b4a092a0a940a6403210b2a6b4a570a4a754b583b083a2532153b043b3a27532a3514351a0514051325021505310 box22706_11_gram45_run0_eq (run_from_eq row22706Orientation.signs 32 44 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b4a0b940b296b064b283b083b3a2b4a0b9403210b29670a4b064b0832153b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a03210b29671a4b064b9a0b4a0a754b054b583b0832153b3a28532753285718271b4a0 box22706_11_gram45_run32_eq (run_from_eq row22706Orientation.signs 32 12 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b4a0b940b296b064b283b083b3a2b4a0b9403210b29670a4b064b0832153b3a2b4a0b940b296b064b083b3a2 box22706_11_gram45_run64_eq (box22706_11_gram45_run96_eq)))

private def box22706_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram45_run96 0 0 4 5 (110453648442542) false).map Grid.toRows)
private def box22706_11_gram45_left : Option (Grid 12) := box22706_11_gram45_leftRows.map Grid.ofRows
private theorem box22706_11_gram45_left_eq : splitChild? row22706Orientation.signs box22706_11_gram45_run96 0 0 4 5 (110453648442542) false = box22706_11_gram45_left := by decide +kernel

private def box22706_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram45_run96 0 0 4 5 (110453648442542) true).map Grid.toRows)
private def box22706_11_gram45_right : Option (Grid 12) := box22706_11_gram45_rightRows.map Grid.ofRows
private theorem box22706_11_gram45_right_eq : splitChild? row22706Orientation.signs box22706_11_gram45_run96 0 0 4 5 (110453648442542) true = box22706_11_gram45_right := by decide +kernel

private def box22706_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram45_left.bind (run row22706Orientation.signs 27 0x3251213032b8b296b3a282b18271a35192a0b940a940b296b1a571a4a754a154a054b083b3a2b1a2b072b7814051b541b4a0b940b540))).map Grid.toRows)
private def box22706_11_gram46_run0 : Option (Grid 12) := box22706_11_gram46_run0Rows.map Grid.ofRows
private theorem box22706_11_gram46_run0_eq : (box22706_11_gram45_left.bind (run row22706Orientation.signs 27 0x3251213032b8b296b3a282b18271a35192a0b940a940b296b1a571a4a754a154a054b083b3a2b1a2b072b7814051b541b4a0b940b540)) = box22706_11_gram46_run0 := by decide +kernel

private theorem box22706_11_gram46_run : box22706_11_gram45_left.bind (run row22706Orientation.signs 27 0x3251213032b8b296b3a282b18271a35192a0b940a940b296b1a571a4a754a154a054b083b3a2b1a2b072b7814051b541b4a0b940b540) = box22706_11_gram46_run0 :=
  box22706_11_gram46_run0_eq

def box22706_11_gram46 : Tree 12 := .close 27 0x3251213032b8b296b3a282b18271a35192a0b940a940b296b1a571a4a754a154a054b083b3a2b1a2b072b7814051b541b4a0b940b540
private theorem box22706_11_gram46_checked : box22706_11_gram46.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box22706_11_gram46_run (by decide +kernel)

private def box22706_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram45_right.bind (run row22706Orientation.signs 14 0x312032b8b2968271b9a092a0a94071a4a754a154a054b083b3a24051))).map Grid.toRows)
private def box22706_11_gram47_run0 : Option (Grid 12) := box22706_11_gram47_run0Rows.map Grid.ofRows
private theorem box22706_11_gram47_run0_eq : (box22706_11_gram45_right.bind (run row22706Orientation.signs 14 0x312032b8b2968271b9a092a0a94071a4a754a154a054b083b3a24051)) = box22706_11_gram47_run0 := by decide +kernel

private theorem box22706_11_gram47_run : box22706_11_gram45_right.bind (run row22706Orientation.signs 14 0x312032b8b2968271b9a092a0a94071a4a754a154a054b083b3a24051) = box22706_11_gram47_run0 :=
  box22706_11_gram47_run0_eq

def box22706_11_gram47 : Tree 12 := .close 14 0x312032b8b2968271b9a092a0a94071a4a754a154a054b083b3a24051
private theorem box22706_11_gram47_checked : box22706_11_gram47.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box22706_11_gram47_run (by decide +kernel)

def box22706_11_gram45 : Tree 12 := .split 108 0xb296b283b083b3a2b1a2b072b781b4a0b940b296b283b083b3a2b1a2b0a2b4a0b940b296b283b083b3a2b0a2b4a0b940b296b064b283b083b3a2b4a0b9403210b29670a4b064b0832153b3a2b4a0b940b296b064b083b3a2b9a0b4a0b296b064b083b3a2b9a0b4a0b296b064b083b3a28271b9a0b4a03210b29671a4b064b9a0b4a0a754b054b583b0832153b3a28532753285718271b4a03210b2a671a4b054b08380732153b043b3a2b4a092a0a940a6403210b2a6b4a570a4a754b583b083a2532153b043b3a27532a3514351a0514051325021505310 4 5 (110453648442542) box22706_11_gram46 box22706_11_gram47
private theorem box22706_11_gram45_checked : box22706_11_gram45.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box22706_11_gram45_run box22706_11_gram45_left_eq box22706_11_gram45_right_eq box22706_11_gram46_checked box22706_11_gram47_checked

def box22706_11_gram43 : Tree 12 := .split 7 0xb2a6a640a253a351a051a1544051 0 5 (199159100897893) box22706_11_gram44 box22706_11_gram45
private theorem box22706_11_gram43_checked : box22706_11_gram43.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box22706_11_gram43_run box22706_11_gram43_left_eq box22706_11_gram43_right_eq box22706_11_gram44_checked box22706_11_gram45_checked

def box22706_11_gram35 : Tree 12 := .split 9 0xa732a253321021536490a351405121505310 4 5 (105065011141223) box22706_11_gram36 box22706_11_gram43
theorem box22706_11_gram35_checked : box22706_11_gram35.checkToFrom row22706Orientation.signs (fun _ => false) box22706_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box22706_11_gram35_run box22706_11_gram35_left_eq box22706_11_gram35_right_eq box22706_11_gram36_checked box22706_11_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
