module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.Bounds

/-! # Gram checks for row 22839 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram11_left.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_15_gram12_run0 : Option (Grid 12) := box22839_15_gram12_run0Rows.map Grid.ofRows
private theorem box22839_15_gram12_run0_eq : (box22839_15_gram11_left.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_15_gram12_run0 := by decide +kernel

private theorem box22839_15_gram12_run : box22839_15_gram11_left.bind (run row22839Orientation.signs 2 0x64904051) = box22839_15_gram12_run0 :=
  box22839_15_gram12_run0_eq

private def box22839_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram12_run0 0 0 0 5 (195563377377153) false).map Grid.toRows)
private def box22839_15_gram12_left : Option (Grid 12) := box22839_15_gram12_leftRows.map Grid.ofRows
private theorem box22839_15_gram12_left_eq : splitChild? row22839Orientation.signs box22839_15_gram12_run0 0 0 0 5 (195563377377153) false = box22839_15_gram12_left := by decide +kernel

private def box22839_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram12_run0 0 0 0 5 (195563377377153) true).map Grid.toRows)
private def box22839_15_gram12_right : Option (Grid 12) := box22839_15_gram12_rightRows.map Grid.ofRows
private theorem box22839_15_gram12_right_eq : splitChild? row22839Orientation.signs box22839_15_gram12_run0 0 0 0 5 (195563377377153) true = box22839_15_gram12_right := by decide +kernel

private def box22839_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram12_left.bind (run row22839Orientation.signs 19 0xb062605264906540b265a3546052654043757532649032106052735143514051215065405310))).map Grid.toRows)
private def box22839_15_gram13_run0 : Option (Grid 12) := box22839_15_gram13_run0Rows.map Grid.ofRows
private theorem box22839_15_gram13_run0_eq : (box22839_15_gram12_left.bind (run row22839Orientation.signs 19 0xb062605264906540b265a3546052654043757532649032106052735143514051215065405310)) = box22839_15_gram13_run0 := by decide +kernel

private theorem box22839_15_gram13_run : box22839_15_gram12_left.bind (run row22839Orientation.signs 19 0xb062605264906540b265a3546052654043757532649032106052735143514051215065405310) = box22839_15_gram13_run0 :=
  box22839_15_gram13_run0_eq

private def box22839_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram13_run0 0 0 4 5 (81721519816127) false).map Grid.toRows)
private def box22839_15_gram13_left : Option (Grid 12) := box22839_15_gram13_leftRows.map Grid.ofRows
private theorem box22839_15_gram13_left_eq : splitChild? row22839Orientation.signs box22839_15_gram13_run0 0 0 4 5 (81721519816127) false = box22839_15_gram13_left := by decide +kernel

private def box22839_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram13_run0 0 0 4 5 (81721519816127) true).map Grid.toRows)
private def box22839_15_gram13_right : Option (Grid 12) := box22839_15_gram13_rightRows.map Grid.ofRows
private theorem box22839_15_gram13_right_eq : splitChild? row22839Orientation.signs box22839_15_gram13_run0 0 0 4 5 (81721519816127) true = box22839_15_gram13_right := by decide +kernel

private def box22839_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram13_left.bind (run row22839Orientation.signs 32 0xb4a5b465a5b4a574b4a0b460654065ba54baa5b6a6b5a574b054a05460527532a54140316490b460a6406540b4a54375a5747354b054a054a193914360527532a54140316490b4606540b4a54375a574a3547354b054a193a7439143605243514051b4606540))).map Grid.toRows)
private def box22839_15_gram14_run0 : Option (Grid 12) := box22839_15_gram14_run0Rows.map Grid.ofRows
private theorem box22839_15_gram14_run0_eq : (box22839_15_gram13_left.bind (run row22839Orientation.signs 32 0xb4a5b465a5b4a574b4a0b460654065ba54baa5b6a6b5a574b054a05460527532a54140316490b460a6406540b4a54375a5747354b054a054a193914360527532a54140316490b4606540b4a54375a574a3547354b054a193a7439143605243514051b4606540)) = box22839_15_gram14_run0 := by decide +kernel

private def box22839_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram14_run0.bind (run row22839Orientation.signs 19 0xb4a5b465a5b4a574b4a0b460654065ba54baa5b6a6b5a574b054a05460527532a54140316490))).map Grid.toRows)
private def box22839_15_gram14_run32 : Option (Grid 12) := box22839_15_gram14_run32Rows.map Grid.ofRows
private theorem box22839_15_gram14_run32_eq : (box22839_15_gram14_run0.bind (run row22839Orientation.signs 19 0xb4a5b465a5b4a574b4a0b460654065ba54baa5b6a6b5a574b054a05460527532a54140316490)) = box22839_15_gram14_run32 := by decide +kernel

private theorem box22839_15_gram14_run : box22839_15_gram13_left.bind (run row22839Orientation.signs 51 0xb4a5b465a5b4a574b4a0b460654065ba54baa5b6a6b5a574b054a05460527532a54140316490b460a6406540b4a54375a5747354b054a054a193914360527532a54140316490b4606540b4a54375a574a3547354b054a193a7439143605243514051b4606540) = box22839_15_gram14_run32 :=
  run_from_eq row22839Orientation.signs 32 19 0xb4a5b465a5b4a574b4a0b460654065ba54baa5b6a6b5a574b054a05460527532a54140316490b460a6406540b4a54375a5747354b054a054a193914360527532a54140316490b4606540b4a54375a574a3547354b054a193a7439143605243514051b4606540 box22839_15_gram14_run0_eq (box22839_15_gram14_run32_eq)

def box22839_15_gram14 : Tree 12 := .close 51 0xb4a5b465a5b4a574b4a0b460654065ba54baa5b6a6b5a574b054a05460527532a54140316490b460a6406540b4a54375a5747354b054a054a193914360527532a54140316490b4606540b4a54375a574a3547354b054a193a7439143605243514051b4606540
private theorem box22839_15_gram14_checked : box22839_15_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram14_run (by decide +kernel)

private def box22839_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram13_right.bind (run row22839Orientation.signs 20 0x54baa5b4b460b054b4a06490b460b0546052b4a0b4606540b054a054b460a574b054a0434051b460))).map Grid.toRows)
private def box22839_15_gram15_run0 : Option (Grid 12) := box22839_15_gram15_run0Rows.map Grid.ofRows
private theorem box22839_15_gram15_run0_eq : (box22839_15_gram13_right.bind (run row22839Orientation.signs 20 0x54baa5b4b460b054b4a06490b460b0546052b4a0b4606540b054a054b460a574b054a0434051b460)) = box22839_15_gram15_run0 := by decide +kernel

private theorem box22839_15_gram15_run : box22839_15_gram13_right.bind (run row22839Orientation.signs 20 0x54baa5b4b460b054b4a06490b460b0546052b4a0b4606540b054a054b460a574b054a0434051b460) = box22839_15_gram15_run0 :=
  box22839_15_gram15_run0_eq

def box22839_15_gram15 : Tree 12 := .close 20 0x54baa5b4b460b054b4a06490b460b0546052b4a0b4606540b054a054b460a574b054a0434051b460
private theorem box22839_15_gram15_checked : box22839_15_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram15_run (by decide +kernel)

def box22839_15_gram13 : Tree 12 := .split 19 0xb062605264906540b265a3546052654043757532649032106052735143514051215065405310 4 5 (81721519816127) box22839_15_gram14 box22839_15_gram15
private theorem box22839_15_gram13_checked : box22839_15_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram13_run box22839_15_gram13_left_eq box22839_15_gram13_right_eq box22839_15_gram14_checked box22839_15_gram15_checked

private def box22839_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram12_right.bind (run row22839Orientation.signs 10 0xa3543210a5742153321075324351325021505310))).map Grid.toRows)
private def box22839_15_gram16_run0 : Option (Grid 12) := box22839_15_gram16_run0Rows.map Grid.ofRows
private theorem box22839_15_gram16_run0_eq : (box22839_15_gram12_right.bind (run row22839Orientation.signs 10 0xa3543210a5742153321075324351325021505310)) = box22839_15_gram16_run0 := by decide +kernel

private theorem box22839_15_gram16_run : box22839_15_gram12_right.bind (run row22839Orientation.signs 10 0xa3543210a5742153321075324351325021505310) = box22839_15_gram16_run0 :=
  box22839_15_gram16_run0_eq

private def box22839_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram16_run0 0 0 4 5 (81721519816127) false).map Grid.toRows)
private def box22839_15_gram16_left : Option (Grid 12) := box22839_15_gram16_leftRows.map Grid.ofRows
private theorem box22839_15_gram16_left_eq : splitChild? row22839Orientation.signs box22839_15_gram16_run0 0 0 4 5 (81721519816127) false = box22839_15_gram16_left := by decide +kernel

private def box22839_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram16_run0 0 0 4 5 (81721519816127) true).map Grid.toRows)
private def box22839_15_gram16_right : Option (Grid 12) := box22839_15_gram16_rightRows.map Grid.ofRows
private theorem box22839_15_gram16_right_eq : splitChild? row22839Orientation.signs box22839_15_gram16_run0 0 0 4 5 (81721519816127) true = box22839_15_gram16_right := by decide +kernel

private def box22839_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram16_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b0546052b4a0b4606540b054b4a06490b460b054a0546052b4a06490b4606540a574b054a054b0626052753264906540b4a5b265a574735460527532a541649065407354a1939143a0436052435140516540))).map Grid.toRows)
private def box22839_15_gram17_run0 : Option (Grid 12) := box22839_15_gram17_run0Rows.map Grid.ofRows
private theorem box22839_15_gram17_run0_eq : (box22839_15_gram16_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b0546052b4a0b4606540b054b4a06490b460b054a0546052b4a06490b4606540a574b054a054b0626052753264906540b4a5b265a574735460527532a541649065407354a1939143a0436052435140516540)) = box22839_15_gram17_run0 := by decide +kernel

private def box22839_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram17_run0.bind (run row22839Orientation.signs 17 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b0546052b4a0b4606540b054b4a06490b460))).map Grid.toRows)
private def box22839_15_gram17_run32 : Option (Grid 12) := box22839_15_gram17_run32Rows.map Grid.ofRows
private theorem box22839_15_gram17_run32_eq : (box22839_15_gram17_run0.bind (run row22839Orientation.signs 17 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b0546052b4a0b4606540b054b4a06490b460)) = box22839_15_gram17_run32 := by decide +kernel

private theorem box22839_15_gram17_run : box22839_15_gram16_left.bind (run row22839Orientation.signs 49 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b0546052b4a0b4606540b054b4a06490b460b054a0546052b4a06490b4606540a574b054a054b0626052753264906540b4a5b265a574735460527532a541649065407354a1939143a0436052435140516540) = box22839_15_gram17_run32 :=
  run_from_eq row22839Orientation.signs 32 17 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b0546052b4a0b4606540b054b4a06490b460b054a0546052b4a06490b4606540a574b054a054b0626052753264906540b4a5b265a574735460527532a541649065407354a1939143a0436052435140516540 box22839_15_gram17_run0_eq (box22839_15_gram17_run32_eq)

def box22839_15_gram17 : Tree 12 := .close 49 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b0546052b4a0b4606540b054b4a06490b460b054a0546052b4a06490b4606540a574b054a054b0626052753264906540b4a5b265a574735460527532a541649065407354a1939143a0436052435140516540
private theorem box22839_15_gram17_checked : box22839_15_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram17_run (by decide +kernel)

private theorem box22839_15_gram18_run : box22839_15_gram16_right.bind (run row22839Orientation.signs 0 0x0) = box22839_15_gram16_right :=
  run_from_zero row22839Orientation.signs 0 box22839_15_gram16_right

private def box22839_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram16_right 0 0 0 5 (202631117513296) false).map Grid.toRows)
private def box22839_15_gram18_left : Option (Grid 12) := box22839_15_gram18_leftRows.map Grid.ofRows
private theorem box22839_15_gram18_left_eq : splitChild? row22839Orientation.signs box22839_15_gram16_right 0 0 0 5 (202631117513296) false = box22839_15_gram18_left := by decide +kernel

private def box22839_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram16_right 0 0 0 5 (202631117513296) true).map Grid.toRows)
private def box22839_15_gram18_right : Option (Grid 12) := box22839_15_gram18_rightRows.map Grid.ofRows
private theorem box22839_15_gram18_right_eq : splitChild? row22839Orientation.signs box22839_15_gram16_right 0 0 0 5 (202631117513296) true = box22839_15_gram18_right := by decide +kernel

private def box22839_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram18_left.bind (run row22839Orientation.signs 32 0x54baa5b4b4a0b460b054b4a06490b460b095b054a054b06260526540b9a6a6b5b4a5b265a574605275326490954065403210a0436052735143514051215065405310))).map Grid.toRows)
private def box22839_15_gram19_run0 : Option (Grid 12) := box22839_15_gram19_run0Rows.map Grid.ofRows
private theorem box22839_15_gram19_run0_eq : (box22839_15_gram18_left.bind (run row22839Orientation.signs 32 0x54baa5b4b4a0b460b054b4a06490b460b095b054a054b06260526540b9a6a6b5b4a5b265a574605275326490954065403210a0436052735143514051215065405310)) = box22839_15_gram19_run0 := by decide +kernel

private def box22839_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram19_run0.bind (run row22839Orientation.signs 1 0x54ba))).map Grid.toRows)
private def box22839_15_gram19_run32 : Option (Grid 12) := box22839_15_gram19_run32Rows.map Grid.ofRows
private theorem box22839_15_gram19_run32_eq : (box22839_15_gram19_run0.bind (run row22839Orientation.signs 1 0x54ba)) = box22839_15_gram19_run32 := by decide +kernel

private theorem box22839_15_gram19_run : box22839_15_gram18_left.bind (run row22839Orientation.signs 33 0x54baa5b4b4a0b460b054b4a06490b460b095b054a054b06260526540b9a6a6b5b4a5b265a574605275326490954065403210a0436052735143514051215065405310) = box22839_15_gram19_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0x54baa5b4b4a0b460b054b4a06490b460b095b054a054b06260526540b9a6a6b5b4a5b265a574605275326490954065403210a0436052735143514051215065405310 box22839_15_gram19_run0_eq (box22839_15_gram19_run32_eq)

def box22839_15_gram19 : Tree 12 := .close 33 0x54baa5b4b4a0b460b054b4a06490b460b095b054a054b06260526540b9a6a6b5b4a5b265a574605275326490954065403210a0436052735143514051215065405310
private theorem box22839_15_gram19_checked : box22839_15_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram19_run (by decide +kernel)

private def box22839_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram18_right.bind (run row22839Orientation.signs 28 0xb9a6a6b5b265b06260526540b26560526490a6406540605264906540605265406490a05475323210a5749043753243514051325021505310))).map Grid.toRows)
private def box22839_15_gram20_run0 : Option (Grid 12) := box22839_15_gram20_run0Rows.map Grid.ofRows
private theorem box22839_15_gram20_run0_eq : (box22839_15_gram18_right.bind (run row22839Orientation.signs 28 0xb9a6a6b5b265b06260526540b26560526490a6406540605264906540605265406490a05475323210a5749043753243514051325021505310)) = box22839_15_gram20_run0 := by decide +kernel

private theorem box22839_15_gram20_run : box22839_15_gram18_right.bind (run row22839Orientation.signs 28 0xb9a6a6b5b265b06260526540b26560526490a6406540605264906540605265406490a05475323210a5749043753243514051325021505310) = box22839_15_gram20_run0 :=
  box22839_15_gram20_run0_eq

private def box22839_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram20_run0 0 0 4 5 (86518283440050) false).map Grid.toRows)
private def box22839_15_gram20_left : Option (Grid 12) := box22839_15_gram20_leftRows.map Grid.ofRows
private theorem box22839_15_gram20_left_eq : splitChild? row22839Orientation.signs box22839_15_gram20_run0 0 0 4 5 (86518283440050) false = box22839_15_gram20_left := by decide +kernel

private def box22839_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram20_run0 0 0 4 5 (86518283440050) true).map Grid.toRows)
private def box22839_15_gram20_right : Option (Grid 12) := box22839_15_gram20_rightRows.map Grid.ofRows
private theorem box22839_15_gram20_right_eq : splitChild? row22839Orientation.signs box22839_15_gram20_run0 0 0 4 5 (86518283440050) true = box22839_15_gram20_right := by decide +kernel

private def box22839_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram20_left.bind (run row22839Orientation.signs 18 0x54baa5747532a541b460b0957354b054a193954391439043b062435140516490b4609540))).map Grid.toRows)
private def box22839_15_gram21_run0 : Option (Grid 12) := box22839_15_gram21_run0Rows.map Grid.ofRows
private theorem box22839_15_gram21_run0_eq : (box22839_15_gram20_left.bind (run row22839Orientation.signs 18 0x54baa5747532a541b460b0957354b054a193954391439043b062435140516490b4609540)) = box22839_15_gram21_run0 := by decide +kernel

private theorem box22839_15_gram21_run : box22839_15_gram20_left.bind (run row22839Orientation.signs 18 0x54baa5747532a541b460b0957354b054a193954391439043b062435140516490b4609540) = box22839_15_gram21_run0 :=
  box22839_15_gram21_run0_eq

def box22839_15_gram21 : Tree 12 := .close 18 0x54baa5747532a541b460b0957354b054a193954391439043b062435140516490b4609540
private theorem box22839_15_gram21_checked : box22839_15_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram21_run (by decide +kernel)

private def box22839_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram20_right.bind (run row22839Orientation.signs 21 0xb0a4b064b4a0b460b054a054b4a06490b460b095a574b054a0549543a0439043b06243514051b4609540))).map Grid.toRows)
private def box22839_15_gram22_run0 : Option (Grid 12) := box22839_15_gram22_run0Rows.map Grid.ofRows
private theorem box22839_15_gram22_run0_eq : (box22839_15_gram20_right.bind (run row22839Orientation.signs 21 0xb0a4b064b4a0b460b054a054b4a06490b460b095a574b054a0549543a0439043b06243514051b4609540)) = box22839_15_gram22_run0 := by decide +kernel

private theorem box22839_15_gram22_run : box22839_15_gram20_right.bind (run row22839Orientation.signs 21 0xb0a4b064b4a0b460b054a054b4a06490b460b095a574b054a0549543a0439043b06243514051b4609540) = box22839_15_gram22_run0 :=
  box22839_15_gram22_run0_eq

def box22839_15_gram22 : Tree 12 := .close 21 0xb0a4b064b4a0b460b054a054b4a06490b460b095a574b054a0549543a0439043b06243514051b4609540
private theorem box22839_15_gram22_checked : box22839_15_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram22_run (by decide +kernel)

def box22839_15_gram20 : Tree 12 := .split 28 0xb9a6a6b5b265b06260526540b26560526490a6406540605264906540605265406490a05475323210a5749043753243514051325021505310 4 5 (86518283440050) box22839_15_gram21 box22839_15_gram22
private theorem box22839_15_gram20_checked : box22839_15_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram20_run box22839_15_gram20_left_eq box22839_15_gram20_right_eq box22839_15_gram21_checked box22839_15_gram22_checked

def box22839_15_gram18 : Tree 12 := .split 0 0x0 0 5 (202631117513296) box22839_15_gram19 box22839_15_gram20
private theorem box22839_15_gram18_checked : box22839_15_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram18_run box22839_15_gram18_left_eq box22839_15_gram18_right_eq box22839_15_gram19_checked box22839_15_gram20_checked

def box22839_15_gram16 : Tree 12 := .split 10 0xa3543210a5742153321075324351325021505310 4 5 (81721519816127) box22839_15_gram17 box22839_15_gram18
private theorem box22839_15_gram16_checked : box22839_15_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram16_run box22839_15_gram16_left_eq box22839_15_gram16_right_eq box22839_15_gram17_checked box22839_15_gram18_checked

def box22839_15_gram12 : Tree 12 := .split 2 0x64904051 0 5 (195563377377153) box22839_15_gram13 box22839_15_gram16
theorem box22839_15_gram12_checked : box22839_15_gram12.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram12_run box22839_15_gram12_left_eq box22839_15_gram12_right_eq box22839_15_gram13_checked box22839_15_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
