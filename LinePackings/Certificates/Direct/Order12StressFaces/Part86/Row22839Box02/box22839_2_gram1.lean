module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box02.Bounds

/-! # Gram checks for row 22839 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram0_left.bind (run row22839Orientation.signs 8 0x50212130321021532130321021539541))).map Grid.toRows)
private def box22839_2_gram1_run0 : Option (Grid 12) := box22839_2_gram1_run0Rows.map Grid.ofRows
private theorem box22839_2_gram1_run0_eq : (box22839_2_gram0_left.bind (run row22839Orientation.signs 8 0x50212130321021532130321021539541)) = box22839_2_gram1_run0 := by decide +kernel

private theorem box22839_2_gram1_run : box22839_2_gram0_left.bind (run row22839Orientation.signs 8 0x50212130321021532130321021539541) = box22839_2_gram1_run0 :=
  box22839_2_gram1_run0_eq

private def box22839_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram1_run0 0 0 4 5 (66588335732533) false).map Grid.toRows)
private def box22839_2_gram1_left : Option (Grid 12) := box22839_2_gram1_leftRows.map Grid.ofRows
private theorem box22839_2_gram1_left_eq : splitChild? row22839Orientation.signs box22839_2_gram1_run0 0 0 4 5 (66588335732533) false = box22839_2_gram1_left := by decide +kernel

private def box22839_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram1_run0 0 0 4 5 (66588335732533) true).map Grid.toRows)
private def box22839_2_gram1_right : Option (Grid 12) := box22839_2_gram1_rightRows.map Grid.ofRows
private theorem box22839_2_gram1_right_eq : splitChild? row22839Orientation.signs box22839_2_gram1_run0 0 0 4 5 (66588335732533) true = box22839_2_gram1_right := by decide +kernel

private def box22839_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram1_left.bind (run row22839Orientation.signs 32 0x54b664b5b4a5b465a57454baa5b6a6b5b465a57454baa5b6a6b5b465a574a69054baa5b6a6b5b465a051a69054bab465a154a0546540a5745064a74343516540))).map Grid.toRows)
private def box22839_2_gram2_run0 : Option (Grid 12) := box22839_2_gram2_run0Rows.map Grid.ofRows
private theorem box22839_2_gram2_run0_eq : (box22839_2_gram1_left.bind (run row22839Orientation.signs 32 0x54b664b5b4a5b465a57454baa5b6a6b5b465a57454baa5b6a6b5b465a574a69054baa5b6a6b5b465a051a69054bab465a154a0546540a5745064a74343516540)) = box22839_2_gram2_run0 := by decide +kernel

private theorem box22839_2_gram2_run : box22839_2_gram1_left.bind (run row22839Orientation.signs 32 0x54b664b5b4a5b465a57454baa5b6a6b5b465a57454baa5b6a6b5b465a574a69054baa5b6a6b5b465a051a69054bab465a154a0546540a5745064a74343516540) = box22839_2_gram2_run0 :=
  box22839_2_gram2_run0_eq

def box22839_2_gram2 : Tree 12 := .close 32 0x54b664b5b4a5b465a57454baa5b6a6b5b465a57454baa5b6a6b5b465a574a69054baa5b6a6b5b465a051a69054bab465a154a0546540a5745064a74343516540
private theorem box22839_2_gram2_checked : box22839_2_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram2_run (by decide +kernel)

private theorem box22839_2_gram3_run : box22839_2_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_2_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_2_gram1_right

private def box22839_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram1_right 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box22839_2_gram3_left : Option (Grid 12) := box22839_2_gram3_leftRows.map Grid.ofRows
private theorem box22839_2_gram3_left_eq : splitChild? row22839Orientation.signs box22839_2_gram1_right 0 0 0 5 (161737369898638) false = box22839_2_gram3_left := by decide +kernel

private def box22839_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram1_right 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box22839_2_gram3_right : Option (Grid 12) := box22839_2_gram3_rightRows.map Grid.ofRows
private theorem box22839_2_gram3_right_eq : splitChild? row22839Orientation.signs box22839_2_gram1_right 0 0 0 5 (161737369898638) true = box22839_2_gram3_right := by decide +kernel

private def box22839_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram3_left.bind (run row22839Orientation.signs 32 0xa5b6a6b5a674a574a743764275327351435142515460426021506540213053103210a573a7437532735143515021649021502130532032106052502121506540))).map Grid.toRows)
private def box22839_2_gram4_run0 : Option (Grid 12) := box22839_2_gram4_run0Rows.map Grid.ofRows
private theorem box22839_2_gram4_run0_eq : (box22839_2_gram3_left.bind (run row22839Orientation.signs 32 0xa5b6a6b5a674a574a743764275327351435142515460426021506540213053103210a573a7437532735143515021649021502130532032106052502121506540)) = box22839_2_gram4_run0 := by decide +kernel

private theorem box22839_2_gram4_run : box22839_2_gram3_left.bind (run row22839Orientation.signs 32 0xa5b6a6b5a674a574a743764275327351435142515460426021506540213053103210a573a7437532735143515021649021502130532032106052502121506540) = box22839_2_gram4_run0 :=
  box22839_2_gram4_run0_eq

def box22839_2_gram4 : Tree 12 := .close 32 0xa5b6a6b5a674a574a743764275327351435142515460426021506540213053103210a573a7437532735143515021649021502130532032106052502121506540
private theorem box22839_2_gram4_checked : box22839_2_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram4_run (by decide +kernel)

private theorem box22839_2_gram5_run : box22839_2_gram3_right.bind (run row22839Orientation.signs 0 0x0) = box22839_2_gram3_right :=
  run_from_zero row22839Orientation.signs 0 box22839_2_gram3_right

private def box22839_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram3_right 0 0 4 5 (89639644920329) false).map Grid.toRows)
private def box22839_2_gram5_left : Option (Grid 12) := box22839_2_gram5_leftRows.map Grid.ofRows
private theorem box22839_2_gram5_left_eq : splitChild? row22839Orientation.signs box22839_2_gram3_right 0 0 4 5 (89639644920329) false = box22839_2_gram5_left := by decide +kernel

private def box22839_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram3_right 0 0 4 5 (89639644920329) true).map Grid.toRows)
private def box22839_2_gram5_right : Option (Grid 12) := box22839_2_gram5_rightRows.map Grid.ofRows
private theorem box22839_2_gram5_right_eq : splitChild? row22839Orientation.signs box22839_2_gram3_right 0 0 4 5 (89639644920329) true = box22839_2_gram5_right := by decide +kernel

private def box22839_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram5_left.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_2_gram6_run0 : Option (Grid 12) := box22839_2_gram6_run0Rows.map Grid.ofRows
private theorem box22839_2_gram6_run0_eq : (box22839_2_gram5_left.bind (run row22839Orientation.signs 1 0x4051)) = box22839_2_gram6_run0 := by decide +kernel

private theorem box22839_2_gram6_run : box22839_2_gram5_left.bind (run row22839Orientation.signs 1 0x4051) = box22839_2_gram6_run0 :=
  box22839_2_gram6_run0_eq

private def box22839_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram6_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box22839_2_gram6_left : Option (Grid 12) := box22839_2_gram6_leftRows.map Grid.ofRows
private theorem box22839_2_gram6_left_eq : splitChild? row22839Orientation.signs box22839_2_gram6_run0 0 0 0 5 (183316780378975) false = box22839_2_gram6_left := by decide +kernel

private def box22839_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram6_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box22839_2_gram6_right : Option (Grid 12) := box22839_2_gram6_rightRows.map Grid.ofRows
private theorem box22839_2_gram6_right_eq : splitChild? row22839Orientation.signs box22839_2_gram6_run0 0 0 0 5 (183316780378975) true = box22839_2_gram6_right := by decide +kernel

private def box22839_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram6_left.bind (run row22839Orientation.signs 10 0x54bab465a574a743753273514351325065405310))).map Grid.toRows)
private def box22839_2_gram7_run0 : Option (Grid 12) := box22839_2_gram7_run0Rows.map Grid.ofRows
private theorem box22839_2_gram7_run0_eq : (box22839_2_gram6_left.bind (run row22839Orientation.signs 10 0x54bab465a574a743753273514351325065405310)) = box22839_2_gram7_run0 := by decide +kernel

private theorem box22839_2_gram7_run : box22839_2_gram6_left.bind (run row22839Orientation.signs 10 0x54bab465a574a743753273514351325065405310) = box22839_2_gram7_run0 :=
  box22839_2_gram7_run0_eq

def box22839_2_gram7 : Tree 12 := .close 10 0x54bab465a574a743753273514351325065405310
private theorem box22839_2_gram7_checked : box22839_2_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram7_run (by decide +kernel)

private def box22839_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram6_right.bind (run row22839Orientation.signs 15 0x54baa574a78484bab895b960b460b054b0626052b465b265954065404051))).map Grid.toRows)
private def box22839_2_gram8_run0 : Option (Grid 12) := box22839_2_gram8_run0Rows.map Grid.ofRows
private theorem box22839_2_gram8_run0_eq : (box22839_2_gram6_right.bind (run row22839Orientation.signs 15 0x54baa574a78484bab895b960b460b054b0626052b465b265954065404051)) = box22839_2_gram8_run0 := by decide +kernel

private theorem box22839_2_gram8_run : box22839_2_gram6_right.bind (run row22839Orientation.signs 15 0x54baa574a78484bab895b960b460b054b0626052b465b265954065404051) = box22839_2_gram8_run0 :=
  box22839_2_gram8_run0_eq

def box22839_2_gram8 : Tree 12 := .close 15 0x54baa574a78484bab895b960b460b054b0626052b465b265954065404051
private theorem box22839_2_gram8_checked : box22839_2_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box22839_2_gram8_run (by decide +kernel)

def box22839_2_gram6 : Tree 12 := .split 1 0x4051 0 5 (183316780378975) box22839_2_gram7 box22839_2_gram8
private theorem box22839_2_gram6_checked : box22839_2_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box22839_2_gram6_run box22839_2_gram6_left_eq box22839_2_gram6_right_eq box22839_2_gram7_checked box22839_2_gram8_checked

private def box22839_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram5_right.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_2_gram9_run0 : Option (Grid 12) := box22839_2_gram9_run0Rows.map Grid.ofRows
private theorem box22839_2_gram9_run0_eq : (box22839_2_gram5_right.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_2_gram9_run0 := by decide +kernel

private theorem box22839_2_gram9_run : box22839_2_gram5_right.bind (run row22839Orientation.signs 2 0x64904051) = box22839_2_gram9_run0 :=
  box22839_2_gram9_run0_eq

private def box22839_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram9_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box22839_2_gram9_left : Option (Grid 12) := box22839_2_gram9_leftRows.map Grid.ofRows
private theorem box22839_2_gram9_left_eq : splitChild? row22839Orientation.signs box22839_2_gram9_run0 0 0 0 5 (183316780378975) false = box22839_2_gram9_left := by decide +kernel

private def box22839_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram9_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box22839_2_gram9_right : Option (Grid 12) := box22839_2_gram9_rightRows.map Grid.ofRows
private theorem box22839_2_gram9_right_eq : splitChild? row22839Orientation.signs box22839_2_gram9_run0 0 0 0 5 (183316780378975) true = box22839_2_gram9_right := by decide +kernel

private def box22839_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram9_left.bind (run row22839Orientation.signs 27 0x85b4b8a4854184bab4a88475b8a4b8548541b46084bab895b054b960b460b054b062649095408475b465b26560524051853165405310))).map Grid.toRows)
private def box22839_2_gram10_run0 : Option (Grid 12) := box22839_2_gram10_run0Rows.map Grid.ofRows
private theorem box22839_2_gram10_run0_eq : (box22839_2_gram9_left.bind (run row22839Orientation.signs 27 0x85b4b8a4854184bab4a88475b8a4b8548541b46084bab895b054b960b460b054b062649095408475b465b26560524051853165405310)) = box22839_2_gram10_run0 := by decide +kernel

private theorem box22839_2_gram10_run : box22839_2_gram9_left.bind (run row22839Orientation.signs 27 0x85b4b8a4854184bab4a88475b8a4b8548541b46084bab895b054b960b460b054b062649095408475b465b26560524051853165405310) = box22839_2_gram10_run0 :=
  box22839_2_gram10_run0_eq

def box22839_2_gram10 : Tree 12 := .close 27 0x85b4b8a4854184bab4a88475b8a4b8548541b46084bab895b054b960b460b054b062649095408475b465b26560524051853165405310
private theorem box22839_2_gram10_checked : box22839_2_gram10.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram10_run (by decide +kernel)

private def box22839_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram9_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_2_gram11_run0 : Option (Grid 12) := box22839_2_gram11_run0Rows.map Grid.ofRows
private theorem box22839_2_gram11_run0_eq : (box22839_2_gram9_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_2_gram11_run0 := by decide +kernel

private theorem box22839_2_gram11_run : box22839_2_gram9_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_2_gram11_run0 :=
  box22839_2_gram11_run0_eq

private def box22839_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram11_run0 0 0 4 5 (101165299514227) false).map Grid.toRows)
private def box22839_2_gram11_left : Option (Grid 12) := box22839_2_gram11_leftRows.map Grid.ofRows
private theorem box22839_2_gram11_left_eq : splitChild? row22839Orientation.signs box22839_2_gram11_run0 0 0 4 5 (101165299514227) false = box22839_2_gram11_left := by decide +kernel

private def box22839_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram11_run0 0 0 4 5 (101165299514227) true).map Grid.toRows)
private def box22839_2_gram11_right : Option (Grid 12) := box22839_2_gram11_rightRows.map Grid.ofRows
private theorem box22839_2_gram11_right_eq : splitChild? row22839Orientation.signs box22839_2_gram11_run0 0 0 4 5 (101165299514227) true = box22839_2_gram11_right := by decide +kernel

private def box22839_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram11_left.bind (run row22839Orientation.signs 24 0x54baa587a78485748541b46084bab895b054b960b460b054b06260528571649095406540b465b2657154605240516540))).map Grid.toRows)
private def box22839_2_gram12_run0 : Option (Grid 12) := box22839_2_gram12_run0Rows.map Grid.ofRows
private theorem box22839_2_gram12_run0_eq : (box22839_2_gram11_left.bind (run row22839Orientation.signs 24 0x54baa587a78485748541b46084bab895b054b960b460b054b06260528571649095406540b465b2657154605240516540)) = box22839_2_gram12_run0 := by decide +kernel

private theorem box22839_2_gram12_run : box22839_2_gram11_left.bind (run row22839Orientation.signs 24 0x54baa587a78485748541b46084bab895b054b960b460b054b06260528571649095406540b465b2657154605240516540) = box22839_2_gram12_run0 :=
  box22839_2_gram12_run0_eq

def box22839_2_gram12 : Tree 12 := .close 24 0x54baa587a78485748541b46084bab895b054b960b460b054b06260528571649095406540b465b2657154605240516540
private theorem box22839_2_gram12_checked : box22839_2_gram12.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram12_run (by decide +kernel)

private def box22839_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram11_right.bind (run row22839Orientation.signs 2 0xb2656540))).map Grid.toRows)
private def box22839_2_gram13_run0 : Option (Grid 12) := box22839_2_gram13_run0Rows.map Grid.ofRows
private theorem box22839_2_gram13_run0_eq : (box22839_2_gram11_right.bind (run row22839Orientation.signs 2 0xb2656540)) = box22839_2_gram13_run0 := by decide +kernel

private theorem box22839_2_gram13_run : box22839_2_gram11_right.bind (run row22839Orientation.signs 2 0xb2656540) = box22839_2_gram13_run0 :=
  box22839_2_gram13_run0_eq

private def box22839_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram13_run0 0 0 0 5 (194106485619143) false).map Grid.toRows)
private def box22839_2_gram13_left : Option (Grid 12) := box22839_2_gram13_leftRows.map Grid.ofRows
private theorem box22839_2_gram13_left_eq : splitChild? row22839Orientation.signs box22839_2_gram13_run0 0 0 0 5 (194106485619143) false = box22839_2_gram13_left := by decide +kernel

private def box22839_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_2_gram13_run0 0 0 0 5 (194106485619143) true).map Grid.toRows)
private def box22839_2_gram13_right : Option (Grid 12) := box22839_2_gram13_rightRows.map Grid.ofRows
private theorem box22839_2_gram13_right_eq : splitChild? row22839Orientation.signs box22839_2_gram13_run0 0 0 0 5 (194106485619143) true = box22839_2_gram13_right := by decide +kernel

private def box22839_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram13_left.bind (run row22839Orientation.signs 30 0x8043438280424281824084bab895b960b460b0544253b062605282716490b460954065403210b265b054b06260524351805140518531215065405310))).map Grid.toRows)
private def box22839_2_gram14_run0 : Option (Grid 12) := box22839_2_gram14_run0Rows.map Grid.ofRows
private theorem box22839_2_gram14_run0_eq : (box22839_2_gram13_left.bind (run row22839Orientation.signs 30 0x8043438280424281824084bab895b960b460b0544253b062605282716490b460954065403210b265b054b06260524351805140518531215065405310)) = box22839_2_gram14_run0 := by decide +kernel

private theorem box22839_2_gram14_run : box22839_2_gram13_left.bind (run row22839Orientation.signs 30 0x8043438280424281824084bab895b960b460b0544253b062605282716490b460954065403210b265b054b06260524351805140518531215065405310) = box22839_2_gram14_run0 :=
  box22839_2_gram14_run0_eq

def box22839_2_gram14 : Tree 12 := .close 30 0x8043438280424281824084bab895b960b460b0544253b062605282716490b460954065403210b265b054b06260524351805140518531215065405310
private theorem box22839_2_gram14_checked : box22839_2_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box22839_2_gram14_run (by decide +kernel)

private def box22839_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram13_right.bind (run row22839Orientation.signs 32 0x8043804284bab895425385328271b960b460b0542153b062b4603210b265b054b0626540b265605264906540605265406052649095406540605243514051215065405310))).map Grid.toRows)
private def box22839_2_gram15_run0 : Option (Grid 12) := box22839_2_gram15_run0Rows.map Grid.ofRows
private theorem box22839_2_gram15_run0_eq : (box22839_2_gram13_right.bind (run row22839Orientation.signs 32 0x8043804284bab895425385328271b960b460b0542153b062b4603210b265b054b0626540b265605264906540605265406052649095406540605243514051215065405310)) = box22839_2_gram15_run0 := by decide +kernel

private def box22839_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_2_gram15_run0.bind (run row22839Orientation.signs 2 0x80438042))).map Grid.toRows)
private def box22839_2_gram15_run32 : Option (Grid 12) := box22839_2_gram15_run32Rows.map Grid.ofRows
private theorem box22839_2_gram15_run32_eq : (box22839_2_gram15_run0.bind (run row22839Orientation.signs 2 0x80438042)) = box22839_2_gram15_run32 := by decide +kernel

private theorem box22839_2_gram15_run : box22839_2_gram13_right.bind (run row22839Orientation.signs 34 0x8043804284bab895425385328271b960b460b0542153b062b4603210b265b054b0626540b265605264906540605265406052649095406540605243514051215065405310) = box22839_2_gram15_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x8043804284bab895425385328271b960b460b0542153b062b4603210b265b054b0626540b265605264906540605265406052649095406540605243514051215065405310 box22839_2_gram15_run0_eq (box22839_2_gram15_run32_eq)

def box22839_2_gram15 : Tree 12 := .close 34 0x8043804284bab895425385328271b960b460b0542153b062b4603210b265b054b0626540b265605264906540605265406052649095406540605243514051215065405310
private theorem box22839_2_gram15_checked : box22839_2_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box22839_2_gram15_run (by decide +kernel)

def box22839_2_gram13 : Tree 12 := .split 2 0xb2656540 0 5 (194106485619143) box22839_2_gram14 box22839_2_gram15
private theorem box22839_2_gram13_checked : box22839_2_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram13_run box22839_2_gram13_left_eq box22839_2_gram13_right_eq box22839_2_gram14_checked box22839_2_gram15_checked

def box22839_2_gram11 : Tree 12 := .split 1 0x4051 4 5 (101165299514227) box22839_2_gram12 box22839_2_gram13
private theorem box22839_2_gram11_checked : box22839_2_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram11_run box22839_2_gram11_left_eq box22839_2_gram11_right_eq box22839_2_gram12_checked box22839_2_gram13_checked

def box22839_2_gram9 : Tree 12 := .split 2 0x64904051 0 5 (183316780378975) box22839_2_gram10 box22839_2_gram11
private theorem box22839_2_gram9_checked : box22839_2_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram9_run box22839_2_gram9_left_eq box22839_2_gram9_right_eq box22839_2_gram10_checked box22839_2_gram11_checked

def box22839_2_gram5 : Tree 12 := .split 0 0x0 4 5 (89639644920329) box22839_2_gram6 box22839_2_gram9
private theorem box22839_2_gram5_checked : box22839_2_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram5_run box22839_2_gram5_left_eq box22839_2_gram5_right_eq box22839_2_gram6_checked box22839_2_gram9_checked

def box22839_2_gram3 : Tree 12 := .split 0 0x0 0 5 (161737369898638) box22839_2_gram4 box22839_2_gram5
private theorem box22839_2_gram3_checked : box22839_2_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram3_run box22839_2_gram3_left_eq box22839_2_gram3_right_eq box22839_2_gram4_checked box22839_2_gram5_checked

def box22839_2_gram1 : Tree 12 := .split 8 0x50212130321021532130321021539541 4 5 (66588335732533) box22839_2_gram2 box22839_2_gram3
theorem box22839_2_gram1_checked : box22839_2_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_2_gram1_run box22839_2_gram1_left_eq box22839_2_gram1_right_eq box22839_2_gram2_checked box22839_2_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
