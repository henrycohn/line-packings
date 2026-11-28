module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

/-! # Gram checks for row 22839 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram13_left.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_13_gram14_run0 : Option (Grid 12) := box22839_13_gram14_run0Rows.map Grid.ofRows
private theorem box22839_13_gram14_run0_eq : (box22839_13_gram13_left.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_13_gram14_run0 := by decide +kernel

private theorem box22839_13_gram14_run : box22839_13_gram13_left.bind (run row22839Orientation.signs 2 0x64904051) = box22839_13_gram14_run0 :=
  box22839_13_gram14_run0_eq

private def box22839_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram14_run0 0 0 0 5 (192879518630087) false).map Grid.toRows)
private def box22839_13_gram14_left : Option (Grid 12) := box22839_13_gram14_leftRows.map Grid.ofRows
private theorem box22839_13_gram14_left_eq : splitChild? row22839Orientation.signs box22839_13_gram14_run0 0 0 0 5 (192879518630087) false = box22839_13_gram14_left := by decide +kernel

private def box22839_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram14_run0 0 0 0 5 (192879518630087) true).map Grid.toRows)
private def box22839_13_gram14_right : Option (Grid 12) := box22839_13_gram14_rightRows.map Grid.ofRows
private theorem box22839_13_gram14_right_eq : splitChild? row22839Orientation.signs box22839_13_gram14_run0 0 0 0 5 (192879518630087) true = box22839_13_gram14_right := by decide +kernel

private def box22839_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram14_left.bind (run row22839Orientation.signs 26 0x6490b460b065b054b460b054b06260527532b46065403210b265b062605264906540b265a7436052735143514051215065405310))).map Grid.toRows)
private def box22839_13_gram15_run0 : Option (Grid 12) := box22839_13_gram15_run0Rows.map Grid.ofRows
private theorem box22839_13_gram15_run0_eq : (box22839_13_gram14_left.bind (run row22839Orientation.signs 26 0x6490b460b065b054b460b054b06260527532b46065403210b265b062605264906540b265a7436052735143514051215065405310)) = box22839_13_gram15_run0 := by decide +kernel

private theorem box22839_13_gram15_run : box22839_13_gram14_left.bind (run row22839Orientation.signs 26 0x6490b460b065b054b460b054b06260527532b46065403210b265b062605264906540b265a7436052735143514051215065405310) = box22839_13_gram15_run0 :=
  box22839_13_gram15_run0_eq

private def box22839_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram15_run0 0 0 4 5 (82589868822128) false).map Grid.toRows)
private def box22839_13_gram15_left : Option (Grid 12) := box22839_13_gram15_leftRows.map Grid.ofRows
private theorem box22839_13_gram15_left_eq : splitChild? row22839Orientation.signs box22839_13_gram15_run0 0 0 4 5 (82589868822128) false = box22839_13_gram15_left := by decide +kernel

private def box22839_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram15_run0 0 0 4 5 (82589868822128) true).map Grid.toRows)
private def box22839_13_gram15_right : Option (Grid 12) := box22839_13_gram15_rightRows.map Grid.ofRows
private theorem box22839_13_gram15_right_eq : splitChild? row22839Orientation.signs box22839_13_gram15_run0 0 0 4 5 (82589868822128) true = box22839_13_gram15_right := by decide +kernel

private def box22839_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram15_left.bind (run row22839Orientation.signs 4 0x54baa574b460b054))).map Grid.toRows)
private def box22839_13_gram16_run0 : Option (Grid 12) := box22839_13_gram16_run0Rows.map Grid.ofRows
private theorem box22839_13_gram16_run0_eq : (box22839_13_gram15_left.bind (run row22839Orientation.signs 4 0x54baa574b460b054)) = box22839_13_gram16_run0 := by decide +kernel

private theorem box22839_13_gram16_run : box22839_13_gram15_left.bind (run row22839Orientation.signs 4 0x54baa574b460b054) = box22839_13_gram16_run0 :=
  box22839_13_gram16_run0_eq

def box22839_13_gram16 : Tree 12 := .close 4 0x54baa574b460b054
private theorem box22839_13_gram16_checked : box22839_13_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram16_run (by decide +kernel)

private def box22839_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram15_right.bind (run row22839Orientation.signs 27 0x64b5b4a5a5b4a574b4a0b46054baa5b6a6b5b0546052b4a06490b460a6406540b054a05460526490b4606540a574b054a04343514051))).map Grid.toRows)
private def box22839_13_gram17_run0 : Option (Grid 12) := box22839_13_gram17_run0Rows.map Grid.ofRows
private theorem box22839_13_gram17_run0_eq : (box22839_13_gram15_right.bind (run row22839Orientation.signs 27 0x64b5b4a5a5b4a574b4a0b46054baa5b6a6b5b0546052b4a06490b460a6406540b054a05460526490b4606540a574b054a04343514051)) = box22839_13_gram17_run0 := by decide +kernel

private theorem box22839_13_gram17_run : box22839_13_gram15_right.bind (run row22839Orientation.signs 27 0x64b5b4a5a5b4a574b4a0b46054baa5b6a6b5b0546052b4a06490b460a6406540b054a05460526490b4606540a574b054a04343514051) = box22839_13_gram17_run0 :=
  box22839_13_gram17_run0_eq

def box22839_13_gram17 : Tree 12 := .close 27 0x64b5b4a5a5b4a574b4a0b46054baa5b6a6b5b0546052b4a06490b460a6406540b054a05460526490b4606540a574b054a04343514051
private theorem box22839_13_gram17_checked : box22839_13_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram17_run (by decide +kernel)

def box22839_13_gram15 : Tree 12 := .split 26 0x6490b460b065b054b460b054b06260527532b46065403210b265b062605264906540b265a7436052735143514051215065405310 4 5 (82589868822128) box22839_13_gram16 box22839_13_gram17
private theorem box22839_13_gram15_checked : box22839_13_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram15_run box22839_13_gram15_left_eq box22839_13_gram15_right_eq box22839_13_gram16_checked box22839_13_gram17_checked

private def box22839_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram14_right.bind (run row22839Orientation.signs 6 0x753232102153325021505310))).map Grid.toRows)
private def box22839_13_gram18_run0 : Option (Grid 12) := box22839_13_gram18_run0Rows.map Grid.ofRows
private theorem box22839_13_gram18_run0_eq : (box22839_13_gram14_right.bind (run row22839Orientation.signs 6 0x753232102153325021505310)) = box22839_13_gram18_run0 := by decide +kernel

private theorem box22839_13_gram18_run : box22839_13_gram14_right.bind (run row22839Orientation.signs 6 0x753232102153325021505310) = box22839_13_gram18_run0 :=
  box22839_13_gram18_run0_eq

private def box22839_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram18_run0 0 0 4 5 (82589868822128) false).map Grid.toRows)
private def box22839_13_gram18_left : Option (Grid 12) := box22839_13_gram18_leftRows.map Grid.ofRows
private theorem box22839_13_gram18_left_eq : splitChild? row22839Orientation.signs box22839_13_gram18_run0 0 0 4 5 (82589868822128) false = box22839_13_gram18_left := by decide +kernel

private def box22839_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram18_run0 0 0 4 5 (82589868822128) true).map Grid.toRows)
private def box22839_13_gram18_right : Option (Grid 12) := box22839_13_gram18_rightRows.map Grid.ofRows
private theorem box22839_13_gram18_right_eq : splitChild? row22839Orientation.signs box22839_13_gram18_run0 0 0 4 5 (82589868822128) true = box22839_13_gram18_right := by decide +kernel

private def box22839_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram18_left.bind (run row22839Orientation.signs 29 0xb26560526490654060526540649060526540b4a5a574a35473546052753264906540a574735460527532649065407354a7436052435140516540))).map Grid.toRows)
private def box22839_13_gram19_run0 : Option (Grid 12) := box22839_13_gram19_run0Rows.map Grid.ofRows
private theorem box22839_13_gram19_run0_eq : (box22839_13_gram18_left.bind (run row22839Orientation.signs 29 0xb26560526490654060526540649060526540b4a5a574a35473546052753264906540a574735460527532649065407354a7436052435140516540)) = box22839_13_gram19_run0 := by decide +kernel

private theorem box22839_13_gram19_run : box22839_13_gram18_left.bind (run row22839Orientation.signs 29 0xb26560526490654060526540649060526540b4a5a574a35473546052753264906540a574735460527532649065407354a7436052435140516540) = box22839_13_gram19_run0 :=
  box22839_13_gram19_run0_eq

private def box22839_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram19_run0 0 0 0 5 (200919752232830) false).map Grid.toRows)
private def box22839_13_gram19_left : Option (Grid 12) := box22839_13_gram19_leftRows.map Grid.ofRows
private theorem box22839_13_gram19_left_eq : splitChild? row22839Orientation.signs box22839_13_gram19_run0 0 0 0 5 (200919752232830) false = box22839_13_gram19_left := by decide +kernel

private def box22839_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram19_run0 0 0 0 5 (200919752232830) true).map Grid.toRows)
private def box22839_13_gram19_right : Option (Grid 12) := box22839_13_gram19_rightRows.map Grid.ofRows
private theorem box22839_13_gram19_right_eq : splitChild? row22839Orientation.signs box22839_13_gram19_run0 0 0 0 5 (200919752232830) true = box22839_13_gram19_right := by decide +kernel

private def box22839_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram19_left.bind (run row22839Orientation.signs 16 0x54baa5b6a6b5a5747532b460a640b054a054a043b06260527351325065405310))).map Grid.toRows)
private def box22839_13_gram20_run0 : Option (Grid 12) := box22839_13_gram20_run0Rows.map Grid.ofRows
private theorem box22839_13_gram20_run0_eq : (box22839_13_gram19_left.bind (run row22839Orientation.signs 16 0x54baa5b6a6b5a5747532b460a640b054a054a043b06260527351325065405310)) = box22839_13_gram20_run0 := by decide +kernel

private theorem box22839_13_gram20_run : box22839_13_gram19_left.bind (run row22839Orientation.signs 16 0x54baa5b6a6b5a5747532b460a640b054a054a043b06260527351325065405310) = box22839_13_gram20_run0 :=
  box22839_13_gram20_run0_eq

def box22839_13_gram20 : Tree 12 := .close 16 0x54baa5b6a6b5a5747532b460a640b054a054a043b06260527351325065405310
private theorem box22839_13_gram20_checked : box22839_13_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram20_run (by decide +kernel)

private def box22839_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram19_right.bind (run row22839Orientation.signs 32 0x6054649363526052435164506540321065ba54baa5b6a6b5a574215360527532a5416490b460a640654032107354b054a054a19321539143a0439043b062605275324351405164903250215065405310))).map Grid.toRows)
private def box22839_13_gram21_run0 : Option (Grid 12) := box22839_13_gram21_run0Rows.map Grid.ofRows
private theorem box22839_13_gram21_run0_eq : (box22839_13_gram19_right.bind (run row22839Orientation.signs 32 0x6054649363526052435164506540321065ba54baa5b6a6b5a574215360527532a5416490b460a640654032107354b054a054a19321539143a0439043b062605275324351405164903250215065405310)) = box22839_13_gram21_run0 := by decide +kernel

private def box22839_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram21_run0.bind (run row22839Orientation.signs 8 0x60546493635260524351645065403210))).map Grid.toRows)
private def box22839_13_gram21_run32 : Option (Grid 12) := box22839_13_gram21_run32Rows.map Grid.ofRows
private theorem box22839_13_gram21_run32_eq : (box22839_13_gram21_run0.bind (run row22839Orientation.signs 8 0x60546493635260524351645065403210)) = box22839_13_gram21_run32 := by decide +kernel

private theorem box22839_13_gram21_run : box22839_13_gram19_right.bind (run row22839Orientation.signs 40 0x6054649363526052435164506540321065ba54baa5b6a6b5a574215360527532a5416490b460a640654032107354b054a054a19321539143a0439043b062605275324351405164903250215065405310) = box22839_13_gram21_run32 :=
  run_from_eq row22839Orientation.signs 32 8 0x6054649363526052435164506540321065ba54baa5b6a6b5a574215360527532a5416490b460a640654032107354b054a054a19321539143a0439043b062605275324351405164903250215065405310 box22839_13_gram21_run0_eq (box22839_13_gram21_run32_eq)

def box22839_13_gram21 : Tree 12 := .close 40 0x6054649363526052435164506540321065ba54baa5b6a6b5a574215360527532a5416490b460a640654032107354b054a054a19321539143a0439043b062605275324351405164903250215065405310
private theorem box22839_13_gram21_checked : box22839_13_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram21_run (by decide +kernel)

def box22839_13_gram19 : Tree 12 := .split 29 0xb26560526490654060526540649060526540b4a5a574a35473546052753264906540a574735460527532649065407354a7436052435140516540 0 5 (200919752232830) box22839_13_gram20 box22839_13_gram21
private theorem box22839_13_gram19_checked : box22839_13_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram19_run box22839_13_gram19_left_eq box22839_13_gram19_right_eq box22839_13_gram20_checked box22839_13_gram21_checked

private def box22839_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram18_right.bind (run row22839Orientation.signs 3 0x6490a5744051))).map Grid.toRows)
private def box22839_13_gram22_run0 : Option (Grid 12) := box22839_13_gram22_run0Rows.map Grid.ofRows
private theorem box22839_13_gram22_run0_eq : (box22839_13_gram18_right.bind (run row22839Orientation.signs 3 0x6490a5744051)) = box22839_13_gram22_run0 := by decide +kernel

private theorem box22839_13_gram22_run : box22839_13_gram18_right.bind (run row22839Orientation.signs 3 0x6490a5744051) = box22839_13_gram22_run0 :=
  box22839_13_gram22_run0_eq

private def box22839_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram22_run0 0 0 0 5 (200919752232830) false).map Grid.toRows)
private def box22839_13_gram22_left : Option (Grid 12) := box22839_13_gram22_leftRows.map Grid.ofRows
private theorem box22839_13_gram22_left_eq : splitChild? row22839Orientation.signs box22839_13_gram22_run0 0 0 0 5 (200919752232830) false = box22839_13_gram22_left := by decide +kernel

private def box22839_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram22_run0 0 0 0 5 (200919752232830) true).map Grid.toRows)
private def box22839_13_gram22_right : Option (Grid 12) := box22839_13_gram22_rightRows.map Grid.ofRows
private theorem box22839_13_gram22_right_eq : splitChild? row22839Orientation.signs box22839_13_gram22_run0 0 0 0 5 (200919752232830) true = box22839_13_gram22_right := by decide +kernel

private def box22839_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram22_left.bind (run row22839Orientation.signs 26 0x54baa5b6a6b5b460a640a574b054a054b062753264903210b4a5b265a574a754a043605275327351435140513250215065405310))).map Grid.toRows)
private def box22839_13_gram23_run0 : Option (Grid 12) := box22839_13_gram23_run0Rows.map Grid.ofRows
private theorem box22839_13_gram23_run0_eq : (box22839_13_gram22_left.bind (run row22839Orientation.signs 26 0x54baa5b6a6b5b460a640a574b054a054b062753264903210b4a5b265a574a754a043605275327351435140513250215065405310)) = box22839_13_gram23_run0 := by decide +kernel

private theorem box22839_13_gram23_run : box22839_13_gram22_left.bind (run row22839Orientation.signs 26 0x54baa5b6a6b5b460a640a574b054a054b062753264903210b4a5b265a574a754a043605275327351435140513250215065405310) = box22839_13_gram23_run0 :=
  box22839_13_gram23_run0_eq

def box22839_13_gram23 : Tree 12 := .close 26 0x54baa5b6a6b5b460a640a574b054a054b062753264903210b4a5b265a574a754a043605275327351435140513250215065405310
private theorem box22839_13_gram23_checked : box22839_13_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram23_run (by decide +kernel)

private def box22839_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram22_right.bind (run row22839Orientation.signs 32 0xb4a5a5b4a5747532b4a0b460321054bab054a05421536052b4a06490b46065baa5b6a6b5a574b054a054b062605275326490a5b6a6b5b4a5b265a574a64065403210a5b6a6b5a0542153605275326490a64065403210a574a054215360527532649065403210a574a754a043904360527532435140513250215065405310))).map Grid.toRows)
private def box22839_13_gram24_run0 : Option (Grid 12) := box22839_13_gram24_run0Rows.map Grid.ofRows
private theorem box22839_13_gram24_run0_eq : (box22839_13_gram22_right.bind (run row22839Orientation.signs 32 0xb4a5a5b4a5747532b4a0b460321054bab054a05421536052b4a06490b46065baa5b6a6b5a574b054a054b062605275326490a5b6a6b5b4a5b265a574a64065403210a5b6a6b5a0542153605275326490a64065403210a574a054215360527532649065403210a574a754a043904360527532435140513250215065405310)) = box22839_13_gram24_run0 := by decide +kernel

private def box22839_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram24_run0.bind (run row22839Orientation.signs 31 0xb4a5a5b4a5747532b4a0b460321054bab054a05421536052b4a06490b46065baa5b6a6b5a574b054a054b062605275326490a5b6a6b5b4a5b265a574a640))).map Grid.toRows)
private def box22839_13_gram24_run32 : Option (Grid 12) := box22839_13_gram24_run32Rows.map Grid.ofRows
private theorem box22839_13_gram24_run32_eq : (box22839_13_gram24_run0.bind (run row22839Orientation.signs 31 0xb4a5a5b4a5747532b4a0b460321054bab054a05421536052b4a06490b46065baa5b6a6b5a574b054a054b062605275326490a5b6a6b5b4a5b265a574a640)) = box22839_13_gram24_run32 := by decide +kernel

private theorem box22839_13_gram24_run : box22839_13_gram22_right.bind (run row22839Orientation.signs 63 0xb4a5a5b4a5747532b4a0b460321054bab054a05421536052b4a06490b46065baa5b6a6b5a574b054a054b062605275326490a5b6a6b5b4a5b265a574a64065403210a5b6a6b5a0542153605275326490a64065403210a574a054215360527532649065403210a574a754a043904360527532435140513250215065405310) = box22839_13_gram24_run32 :=
  run_from_eq row22839Orientation.signs 32 31 0xb4a5a5b4a5747532b4a0b460321054bab054a05421536052b4a06490b46065baa5b6a6b5a574b054a054b062605275326490a5b6a6b5b4a5b265a574a64065403210a5b6a6b5a0542153605275326490a64065403210a574a054215360527532649065403210a574a754a043904360527532435140513250215065405310 box22839_13_gram24_run0_eq (box22839_13_gram24_run32_eq)

def box22839_13_gram24 : Tree 12 := .close 63 0xb4a5a5b4a5747532b4a0b460321054bab054a05421536052b4a06490b46065baa5b6a6b5a574b054a054b062605275326490a5b6a6b5b4a5b265a574a64065403210a5b6a6b5a0542153605275326490a64065403210a574a054215360527532649065403210a574a754a043904360527532435140513250215065405310
private theorem box22839_13_gram24_checked : box22839_13_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram24_run (by decide +kernel)

def box22839_13_gram22 : Tree 12 := .split 3 0x6490a5744051 0 5 (200919752232830) box22839_13_gram23 box22839_13_gram24
private theorem box22839_13_gram22_checked : box22839_13_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram22_run box22839_13_gram22_left_eq box22839_13_gram22_right_eq box22839_13_gram23_checked box22839_13_gram24_checked

def box22839_13_gram18 : Tree 12 := .split 6 0x753232102153325021505310 4 5 (82589868822128) box22839_13_gram19 box22839_13_gram22
private theorem box22839_13_gram18_checked : box22839_13_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram18_run box22839_13_gram18_left_eq box22839_13_gram18_right_eq box22839_13_gram19_checked box22839_13_gram22_checked

def box22839_13_gram14 : Tree 12 := .split 2 0x64904051 0 5 (192879518630087) box22839_13_gram15 box22839_13_gram18
theorem box22839_13_gram14_checked : box22839_13_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram14_run box22839_13_gram14_left_eq box22839_13_gram14_right_eq box22839_13_gram15_checked box22839_13_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
