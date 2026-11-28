module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.Bounds

/-! # Gram checks for row 22839 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_14_gram13_run : box22839_14_gram9_right.bind (run row22839Orientation.signs 0 0x0) = box22839_14_gram9_right :=
  run_from_zero row22839Orientation.signs 0 box22839_14_gram9_right

private def box22839_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram9_right 0 0 4 5 (92034444883985) false).map Grid.toRows)
private def box22839_14_gram13_left : Option (Grid 12) := box22839_14_gram13_leftRows.map Grid.ofRows
private theorem box22839_14_gram13_left_eq : splitChild? row22839Orientation.signs box22839_14_gram9_right 0 0 4 5 (92034444883985) false = box22839_14_gram13_left := by decide +kernel

private def box22839_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram9_right 0 0 4 5 (92034444883985) true).map Grid.toRows)
private def box22839_14_gram13_right : Option (Grid 12) := box22839_14_gram13_rightRows.map Grid.ofRows
private theorem box22839_14_gram13_right_eq : splitChild? row22839Orientation.signs box22839_14_gram9_right 0 0 4 5 (92034444883985) true = box22839_14_gram13_right := by decide +kernel

private def box22839_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram13_left.bind (run row22839Orientation.signs 4 0x6490a74343514051))).map Grid.toRows)
private def box22839_14_gram14_run0 : Option (Grid 12) := box22839_14_gram14_run0Rows.map Grid.ofRows
private theorem box22839_14_gram14_run0_eq : (box22839_14_gram13_left.bind (run row22839Orientation.signs 4 0x6490a74343514051)) = box22839_14_gram14_run0 := by decide +kernel

private theorem box22839_14_gram14_run : box22839_14_gram13_left.bind (run row22839Orientation.signs 4 0x6490a74343514051) = box22839_14_gram14_run0 :=
  box22839_14_gram14_run0_eq

private def box22839_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram14_run0 0 0 0 5 (194230942135736) false).map Grid.toRows)
private def box22839_14_gram14_left : Option (Grid 12) := box22839_14_gram14_leftRows.map Grid.ofRows
private theorem box22839_14_gram14_left_eq : splitChild? row22839Orientation.signs box22839_14_gram14_run0 0 0 0 5 (194230942135736) false = box22839_14_gram14_left := by decide +kernel

private def box22839_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram14_run0 0 0 0 5 (194230942135736) true).map Grid.toRows)
private def box22839_14_gram14_right : Option (Grid 12) := box22839_14_gram14_rightRows.map Grid.ofRows
private theorem box22839_14_gram14_right_eq : splitChild? row22839Orientation.signs box22839_14_gram14_run0 0 0 0 5 (194230942135736) true = box22839_14_gram14_right := by decide +kernel

private def box22839_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram14_left.bind (run row22839Orientation.signs 19 0xb0626052753264903210b265b054654021303210605264906540605273514051215065405310))).map Grid.toRows)
private def box22839_14_gram15_run0 : Option (Grid 12) := box22839_14_gram15_run0Rows.map Grid.ofRows
private theorem box22839_14_gram15_run0_eq : (box22839_14_gram14_left.bind (run row22839Orientation.signs 19 0xb0626052753264903210b265b054654021303210605264906540605273514051215065405310)) = box22839_14_gram15_run0 := by decide +kernel

private theorem box22839_14_gram15_run : box22839_14_gram14_left.bind (run row22839Orientation.signs 19 0xb0626052753264903210b265b054654021303210605264906540605273514051215065405310) = box22839_14_gram15_run0 :=
  box22839_14_gram15_run0_eq

private def box22839_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram15_run0 0 0 4 5 (82148290541766) false).map Grid.toRows)
private def box22839_14_gram15_left : Option (Grid 12) := box22839_14_gram15_leftRows.map Grid.ofRows
private theorem box22839_14_gram15_left_eq : splitChild? row22839Orientation.signs box22839_14_gram15_run0 0 0 4 5 (82148290541766) false = box22839_14_gram15_left := by decide +kernel

private def box22839_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram15_run0 0 0 4 5 (82148290541766) true).map Grid.toRows)
private def box22839_14_gram15_right : Option (Grid 12) := box22839_14_gram15_rightRows.map Grid.ofRows
private theorem box22839_14_gram15_right_eq : splitChild? row22839Orientation.signs box22839_14_gram15_run0 0 0 4 5 (82148290541766) true = box22839_14_gram15_right := by decide +kernel

private def box22839_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram15_left.bind (run row22839Orientation.signs 12 0x54baa5b6a6b5b460a6406540b054a054b460b4a5a574b054))).map Grid.toRows)
private def box22839_14_gram16_run0 : Option (Grid 12) := box22839_14_gram16_run0Rows.map Grid.ofRows
private theorem box22839_14_gram16_run0_eq : (box22839_14_gram15_left.bind (run row22839Orientation.signs 12 0x54baa5b6a6b5b460a6406540b054a054b460b4a5a574b054)) = box22839_14_gram16_run0 := by decide +kernel

private theorem box22839_14_gram16_run : box22839_14_gram15_left.bind (run row22839Orientation.signs 12 0x54baa5b6a6b5b460a6406540b054a054b460b4a5a574b054) = box22839_14_gram16_run0 :=
  box22839_14_gram16_run0_eq

def box22839_14_gram16 : Tree 12 := .close 12 0x54baa5b6a6b5b460a6406540b054a054b460b4a5a574b054
private theorem box22839_14_gram16_checked : box22839_14_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram16_run (by decide +kernel)

private def box22839_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram15_right.bind (run row22839Orientation.signs 22 0x54baa5b4b4a0b460b0546052b4a06490b4606540b054a05460526490b4606540a574b054a04343514051b460))).map Grid.toRows)
private def box22839_14_gram17_run0 : Option (Grid 12) := box22839_14_gram17_run0Rows.map Grid.ofRows
private theorem box22839_14_gram17_run0_eq : (box22839_14_gram15_right.bind (run row22839Orientation.signs 22 0x54baa5b4b4a0b460b0546052b4a06490b4606540b054a05460526490b4606540a574b054a04343514051b460)) = box22839_14_gram17_run0 := by decide +kernel

private theorem box22839_14_gram17_run : box22839_14_gram15_right.bind (run row22839Orientation.signs 22 0x54baa5b4b4a0b460b0546052b4a06490b4606540b054a05460526490b4606540a574b054a04343514051b460) = box22839_14_gram17_run0 :=
  box22839_14_gram17_run0_eq

def box22839_14_gram17 : Tree 12 := .close 22 0x54baa5b4b4a0b460b0546052b4a06490b4606540b054a05460526490b4606540a574b054a04343514051b460
private theorem box22839_14_gram17_checked : box22839_14_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram17_run (by decide +kernel)

def box22839_14_gram15 : Tree 12 := .split 19 0xb0626052753264903210b265b054654021303210605264906540605273514051215065405310 4 5 (82148290541766) box22839_14_gram16 box22839_14_gram17
private theorem box22839_14_gram15_checked : box22839_14_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram15_run box22839_14_gram15_left_eq box22839_14_gram15_right_eq box22839_14_gram16_checked box22839_14_gram17_checked

private def box22839_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram14_right.bind (run row22839Orientation.signs 8 0x75323210a57421537532325021505310))).map Grid.toRows)
private def box22839_14_gram18_run0 : Option (Grid 12) := box22839_14_gram18_run0Rows.map Grid.ofRows
private theorem box22839_14_gram18_run0_eq : (box22839_14_gram14_right.bind (run row22839Orientation.signs 8 0x75323210a57421537532325021505310)) = box22839_14_gram18_run0 := by decide +kernel

private theorem box22839_14_gram18_run : box22839_14_gram14_right.bind (run row22839Orientation.signs 8 0x75323210a57421537532325021505310) = box22839_14_gram18_run0 :=
  box22839_14_gram18_run0_eq

private def box22839_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram18_run0 0 0 4 5 (82148290541766) false).map Grid.toRows)
private def box22839_14_gram18_left : Option (Grid 12) := box22839_14_gram18_leftRows.map Grid.ofRows
private theorem box22839_14_gram18_left_eq : splitChild? row22839Orientation.signs box22839_14_gram18_run0 0 0 4 5 (82148290541766) false = box22839_14_gram18_left := by decide +kernel

private def box22839_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram18_run0 0 0 4 5 (82148290541766) true).map Grid.toRows)
private def box22839_14_gram18_right : Option (Grid 12) := box22839_14_gram18_rightRows.map Grid.ofRows
private theorem box22839_14_gram18_right_eq : splitChild? row22839Orientation.signs box22839_14_gram18_run0 0 0 4 5 (82148290541766) true = box22839_14_gram18_right := by decide +kernel

private def box22839_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram18_left.bind (run row22839Orientation.signs 32 0x54baa5b4b460b0546052b4a0b460b054a054b4a0b4606540b4a5a574b054a054b0627532a5416490b4a5b265a5747354a19360527532a5416540a354a193a574a35473549143a0436052435140516540))).map Grid.toRows)
private def box22839_14_gram19_run0 : Option (Grid 12) := box22839_14_gram19_run0Rows.map Grid.ofRows
private theorem box22839_14_gram19_run0_eq : (box22839_14_gram18_left.bind (run row22839Orientation.signs 32 0x54baa5b4b460b0546052b4a0b460b054a054b4a0b4606540b4a5a574b054a054b0627532a5416490b4a5b265a5747354a19360527532a5416540a354a193a574a35473549143a0436052435140516540)) = box22839_14_gram19_run0 := by decide +kernel

private def box22839_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram19_run0.bind (run row22839Orientation.signs 8 0x54baa5b4b460b0546052b4a0b460b054))).map Grid.toRows)
private def box22839_14_gram19_run32 : Option (Grid 12) := box22839_14_gram19_run32Rows.map Grid.ofRows
private theorem box22839_14_gram19_run32_eq : (box22839_14_gram19_run0.bind (run row22839Orientation.signs 8 0x54baa5b4b460b0546052b4a0b460b054)) = box22839_14_gram19_run32 := by decide +kernel

private theorem box22839_14_gram19_run : box22839_14_gram18_left.bind (run row22839Orientation.signs 40 0x54baa5b4b460b0546052b4a0b460b054a054b4a0b4606540b4a5a574b054a054b0627532a5416490b4a5b265a5747354a19360527532a5416540a354a193a574a35473549143a0436052435140516540) = box22839_14_gram19_run32 :=
  run_from_eq row22839Orientation.signs 32 8 0x54baa5b4b460b0546052b4a0b460b054a054b4a0b4606540b4a5a574b054a054b0627532a5416490b4a5b265a5747354a19360527532a5416540a354a193a574a35473549143a0436052435140516540 box22839_14_gram19_run0_eq (box22839_14_gram19_run32_eq)

def box22839_14_gram19 : Tree 12 := .close 40 0x54baa5b4b460b0546052b4a0b460b054a054b4a0b4606540b4a5a574b054a054b0627532a5416490b4a5b265a5747354a19360527532a5416540a354a193a574a35473549143a0436052435140516540
private theorem box22839_14_gram19_checked : box22839_14_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram19_run (by decide +kernel)

private def box22839_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram18_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_14_gram20_run0 : Option (Grid 12) := box22839_14_gram20_run0Rows.map Grid.ofRows
private theorem box22839_14_gram20_run0_eq : (box22839_14_gram18_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_14_gram20_run0 := by decide +kernel

private theorem box22839_14_gram20_run : box22839_14_gram18_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_14_gram20_run0 :=
  box22839_14_gram20_run0_eq

private def box22839_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram20_run0 0 0 0 5 (201780181939121) false).map Grid.toRows)
private def box22839_14_gram20_left : Option (Grid 12) := box22839_14_gram20_leftRows.map Grid.ofRows
private theorem box22839_14_gram20_left_eq : splitChild? row22839Orientation.signs box22839_14_gram20_run0 0 0 0 5 (201780181939121) false = box22839_14_gram20_left := by decide +kernel

private def box22839_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram20_run0 0 0 0 5 (201780181939121) true).map Grid.toRows)
private def box22839_14_gram20_right : Option (Grid 12) := box22839_14_gram20_rightRows.map Grid.ofRows
private theorem box22839_14_gram20_right_eq : splitChild? row22839Orientation.signs box22839_14_gram20_run0 0 0 0 5 (201780181939121) true = box22839_14_gram20_right := by decide +kernel

private def box22839_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram20_left.bind (run row22839Orientation.signs 30 0x54baa5b6a6b5a5b4a574b4a0b460b0546490b460a640b054a054b06260527532649065403210b4a5b265a57460527532735140513250215065405310))).map Grid.toRows)
private def box22839_14_gram21_run0 : Option (Grid 12) := box22839_14_gram21_run0Rows.map Grid.ofRows
private theorem box22839_14_gram21_run0_eq : (box22839_14_gram20_left.bind (run row22839Orientation.signs 30 0x54baa5b6a6b5a5b4a574b4a0b460b0546490b460a640b054a054b06260527532649065403210b4a5b265a57460527532735140513250215065405310)) = box22839_14_gram21_run0 := by decide +kernel

private theorem box22839_14_gram21_run : box22839_14_gram20_left.bind (run row22839Orientation.signs 30 0x54baa5b6a6b5a5b4a574b4a0b460b0546490b460a640b054a054b06260527532649065403210b4a5b265a57460527532735140513250215065405310) = box22839_14_gram21_run0 :=
  box22839_14_gram21_run0_eq

def box22839_14_gram21 : Tree 12 := .close 30 0x54baa5b6a6b5a5b4a574b4a0b460b0546490b460a640b054a054b06260527532649065403210b4a5b265a57460527532735140513250215065405310
private theorem box22839_14_gram21_checked : box22839_14_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram21_run (by decide +kernel)

private def box22839_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram20_right.bind (run row22839Orientation.signs 32 0x54bab460b054b4a0b460a5b6a6b5b4a5b095b054b062a5b6b9a6a6b5b4a5b2656540a5b6a6b560526490a6406540a5b6a6b5a05460526490a6406540a574a054605275326490954065403210a5749543a043904360527532435140513250215065405310))).map Grid.toRows)
private def box22839_14_gram22_run0 : Option (Grid 12) := box22839_14_gram22_run0Rows.map Grid.ofRows
private theorem box22839_14_gram22_run0_eq : (box22839_14_gram20_right.bind (run row22839Orientation.signs 32 0x54bab460b054b4a0b460a5b6a6b5b4a5b095b054b062a5b6b9a6a6b5b4a5b2656540a5b6a6b560526490a6406540a5b6a6b5a05460526490a6406540a574a054605275326490954065403210a5749543a043904360527532435140513250215065405310)) = box22839_14_gram22_run0 := by decide +kernel

private def box22839_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram22_run0.bind (run row22839Orientation.signs 18 0x54bab460b054b4a0b460a5b6a6b5b4a5b095b054b062a5b6b9a6a6b5b4a5b2656540a5b6))).map Grid.toRows)
private def box22839_14_gram22_run32 : Option (Grid 12) := box22839_14_gram22_run32Rows.map Grid.ofRows
private theorem box22839_14_gram22_run32_eq : (box22839_14_gram22_run0.bind (run row22839Orientation.signs 18 0x54bab460b054b4a0b460a5b6a6b5b4a5b095b054b062a5b6b9a6a6b5b4a5b2656540a5b6)) = box22839_14_gram22_run32 := by decide +kernel

private theorem box22839_14_gram22_run : box22839_14_gram20_right.bind (run row22839Orientation.signs 50 0x54bab460b054b4a0b460a5b6a6b5b4a5b095b054b062a5b6b9a6a6b5b4a5b2656540a5b6a6b560526490a6406540a5b6a6b5a05460526490a6406540a574a054605275326490954065403210a5749543a043904360527532435140513250215065405310) = box22839_14_gram22_run32 :=
  run_from_eq row22839Orientation.signs 32 18 0x54bab460b054b4a0b460a5b6a6b5b4a5b095b054b062a5b6b9a6a6b5b4a5b2656540a5b6a6b560526490a6406540a5b6a6b5a05460526490a6406540a574a054605275326490954065403210a5749543a043904360527532435140513250215065405310 box22839_14_gram22_run0_eq (box22839_14_gram22_run32_eq)

def box22839_14_gram22 : Tree 12 := .close 50 0x54bab460b054b4a0b460a5b6a6b5b4a5b095b054b062a5b6b9a6a6b5b4a5b2656540a5b6a6b560526490a6406540a5b6a6b5a05460526490a6406540a574a054605275326490954065403210a5749543a043904360527532435140513250215065405310
private theorem box22839_14_gram22_checked : box22839_14_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram22_run (by decide +kernel)

def box22839_14_gram20 : Tree 12 := .split 1 0x4051 0 5 (201780181939121) box22839_14_gram21 box22839_14_gram22
private theorem box22839_14_gram20_checked : box22839_14_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram20_run box22839_14_gram20_left_eq box22839_14_gram20_right_eq box22839_14_gram21_checked box22839_14_gram22_checked

def box22839_14_gram18 : Tree 12 := .split 8 0x75323210a57421537532325021505310 4 5 (82148290541766) box22839_14_gram19 box22839_14_gram20
private theorem box22839_14_gram18_checked : box22839_14_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram18_run box22839_14_gram18_left_eq box22839_14_gram18_right_eq box22839_14_gram19_checked box22839_14_gram20_checked

def box22839_14_gram14 : Tree 12 := .split 4 0x6490a74343514051 0 5 (194230942135736) box22839_14_gram15 box22839_14_gram18
private theorem box22839_14_gram14_checked : box22839_14_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram14_run box22839_14_gram14_left_eq box22839_14_gram14_right_eq box22839_14_gram15_checked box22839_14_gram18_checked

private def box22839_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram13_right.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_14_gram23_run0 : Option (Grid 12) := box22839_14_gram23_run0Rows.map Grid.ofRows
private theorem box22839_14_gram23_run0_eq : (box22839_14_gram13_right.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_14_gram23_run0 := by decide +kernel

private theorem box22839_14_gram23_run : box22839_14_gram13_right.bind (run row22839Orientation.signs 2 0x64904051) = box22839_14_gram23_run0 :=
  box22839_14_gram23_run0_eq

private def box22839_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram23_run0 0 0 0 5 (194230942135736) false).map Grid.toRows)
private def box22839_14_gram23_left : Option (Grid 12) := box22839_14_gram23_leftRows.map Grid.ofRows
private theorem box22839_14_gram23_left_eq : splitChild? row22839Orientation.signs box22839_14_gram23_run0 0 0 0 5 (194230942135736) false = box22839_14_gram23_left := by decide +kernel

private def box22839_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram23_run0 0 0 0 5 (194230942135736) true).map Grid.toRows)
private def box22839_14_gram23_right : Option (Grid 12) := box22839_14_gram23_rightRows.map Grid.ofRows
private theorem box22839_14_gram23_right_eq : splitChild? row22839Orientation.signs box22839_14_gram23_run0 0 0 0 5 (194230942135736) true = box22839_14_gram23_right := by decide +kernel

private def box22839_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram23_left.bind (run row22839Orientation.signs 13 0xb06275323210b265654064906052735140518531215065405310))).map Grid.toRows)
private def box22839_14_gram24_run0 : Option (Grid 12) := box22839_14_gram24_run0Rows.map Grid.ofRows
private theorem box22839_14_gram24_run0_eq : (box22839_14_gram23_left.bind (run row22839Orientation.signs 13 0xb06275323210b265654064906052735140518531215065405310)) = box22839_14_gram24_run0 := by decide +kernel

private theorem box22839_14_gram24_run : box22839_14_gram23_left.bind (run row22839Orientation.signs 13 0xb06275323210b265654064906052735140518531215065405310) = box22839_14_gram24_run0 :=
  box22839_14_gram24_run0_eq

private def box22839_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram24_run0 0 0 4 5 (101920599226204) false).map Grid.toRows)
private def box22839_14_gram24_left : Option (Grid 12) := box22839_14_gram24_leftRows.map Grid.ofRows
private theorem box22839_14_gram24_left_eq : splitChild? row22839Orientation.signs box22839_14_gram24_run0 0 0 4 5 (101920599226204) false = box22839_14_gram24_left := by decide +kernel

private def box22839_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram24_run0 0 0 4 5 (101920599226204) true).map Grid.toRows)
private def box22839_14_gram24_right : Option (Grid 12) := box22839_14_gram24_rightRows.map Grid.ofRows
private theorem box22839_14_gram24_right_eq : splitChild? row22839Orientation.signs box22839_14_gram24_run0 0 0 4 5 (101920599226204) true = box22839_14_gram24_right := by decide +kernel

private def box22839_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram24_left.bind (run row22839Orientation.signs 32 0x74bab4a5a7b4a5b4b7a4a574b754b46054bab4a5a5b4b054b460b475b7a4b754b054b4a06490b460b795b0546052b4a0b960b4606540b7a8b854b054b4a06490b460b054b460b0546052b4606540b05460526490b46065408430b054a0549753b06260528475b265a574a754a7434351405195406540))).map Grid.toRows)
private def box22839_14_gram25_run0 : Option (Grid 12) := box22839_14_gram25_run0Rows.map Grid.ofRows
private theorem box22839_14_gram25_run0_eq : (box22839_14_gram24_left.bind (run row22839Orientation.signs 32 0x74bab4a5a7b4a5b4b7a4a574b754b46054bab4a5a5b4b054b460b475b7a4b754b054b4a06490b460b795b0546052b4a0b960b4606540b7a8b854b054b4a06490b460b054b460b0546052b4606540b05460526490b46065408430b054a0549753b06260528475b265a574a754a7434351405195406540)) = box22839_14_gram25_run0 := by decide +kernel

private def box22839_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram25_run0.bind (run row22839Orientation.signs 27 0x74bab4a5a7b4a5b4b7a4a574b754b46054bab4a5a5b4b054b460b475b7a4b754b054b4a06490b460b795b0546052b4a0b960b4606540))).map Grid.toRows)
private def box22839_14_gram25_run32 : Option (Grid 12) := box22839_14_gram25_run32Rows.map Grid.ofRows
private theorem box22839_14_gram25_run32_eq : (box22839_14_gram25_run0.bind (run row22839Orientation.signs 27 0x74bab4a5a7b4a5b4b7a4a574b754b46054bab4a5a5b4b054b460b475b7a4b754b054b4a06490b460b795b0546052b4a0b960b4606540)) = box22839_14_gram25_run32 := by decide +kernel

private theorem box22839_14_gram25_run : box22839_14_gram24_left.bind (run row22839Orientation.signs 59 0x74bab4a5a7b4a5b4b7a4a574b754b46054bab4a5a5b4b054b460b475b7a4b754b054b4a06490b460b795b0546052b4a0b960b4606540b7a8b854b054b4a06490b460b054b460b0546052b4606540b05460526490b46065408430b054a0549753b06260528475b265a574a754a7434351405195406540) = box22839_14_gram25_run32 :=
  run_from_eq row22839Orientation.signs 32 27 0x74bab4a5a7b4a5b4b7a4a574b754b46054bab4a5a5b4b054b460b475b7a4b754b054b4a06490b460b795b0546052b4a0b960b4606540b7a8b854b054b4a06490b460b054b460b0546052b4606540b05460526490b46065408430b054a0549753b06260528475b265a574a754a7434351405195406540 box22839_14_gram25_run0_eq (box22839_14_gram25_run32_eq)

def box22839_14_gram25 : Tree 12 := .close 59 0x74bab4a5a7b4a5b4b7a4a574b754b46054bab4a5a5b4b054b460b475b7a4b754b054b4a06490b460b795b0546052b4a0b960b4606540b7a8b854b054b4a06490b460b054b460b0546052b4606540b05460526490b46065408430b054a0549753b06260528475b265a574a754a7434351405195406540
private theorem box22839_14_gram25_checked : box22839_14_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram25_run (by decide +kernel)

private def box22839_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram24_right.bind (run row22839Orientation.signs 6 0xb054b460b054b460a5744051))).map Grid.toRows)
private def box22839_14_gram26_run0 : Option (Grid 12) := box22839_14_gram26_run0Rows.map Grid.ofRows
private theorem box22839_14_gram26_run0_eq : (box22839_14_gram24_right.bind (run row22839Orientation.signs 6 0xb054b460b054b460a5744051)) = box22839_14_gram26_run0 := by decide +kernel

private theorem box22839_14_gram26_run : box22839_14_gram24_right.bind (run row22839Orientation.signs 6 0xb054b460b054b460a5744051) = box22839_14_gram26_run0 :=
  box22839_14_gram26_run0_eq

private def box22839_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram26_run0 0 0 0 5 (186681702332351) false).map Grid.toRows)
private def box22839_14_gram26_left : Option (Grid 12) := box22839_14_gram26_leftRows.map Grid.ofRows
private theorem box22839_14_gram26_left_eq : splitChild? row22839Orientation.signs box22839_14_gram26_run0 0 0 0 5 (186681702332351) false = box22839_14_gram26_left := by decide +kernel

private def box22839_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram26_run0 0 0 0 5 (186681702332351) true).map Grid.toRows)
private def box22839_14_gram26_right : Option (Grid 12) := box22839_14_gram26_rightRows.map Grid.ofRows
private theorem box22839_14_gram26_right_eq : splitChild? row22839Orientation.signs box22839_14_gram26_run0 0 0 0 5 (186681702332351) true = box22839_14_gram26_right := by decide +kernel

private def box22839_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram26_left.bind (run row22839Orientation.signs 18 0x54baa5b4b4a0b460a574b054b4a06490b460b054a0546052753273514051b46032505310))).map Grid.toRows)
private def box22839_14_gram27_run0 : Option (Grid 12) := box22839_14_gram27_run0Rows.map Grid.ofRows
private theorem box22839_14_gram27_run0_eq : (box22839_14_gram26_left.bind (run row22839Orientation.signs 18 0x54baa5b4b4a0b460a574b054b4a06490b460b054a0546052753273514051b46032505310)) = box22839_14_gram27_run0 := by decide +kernel

private theorem box22839_14_gram27_run : box22839_14_gram26_left.bind (run row22839Orientation.signs 18 0x54baa5b4b4a0b460a574b054b4a06490b460b054a0546052753273514051b46032505310) = box22839_14_gram27_run0 :=
  box22839_14_gram27_run0_eq

def box22839_14_gram27 : Tree 12 := .close 18 0x54baa5b4b4a0b460a574b054b4a06490b460b054a0546052753273514051b46032505310
private theorem box22839_14_gram27_checked : box22839_14_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram27_run (by decide +kernel)

private def box22839_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram26_right.bind (run row22839Orientation.signs 32 0x54baa587a5b485b4b8a4b854b4a0b46084bab8a4b854b054a054b4a06490b46084baa574b854b054a05460527532b4a06490b4606540843032108475a574a754b054a054605275327351435140518531b4603250215065405310))).map Grid.toRows)
private def box22839_14_gram28_run0 : Option (Grid 12) := box22839_14_gram28_run0Rows.map Grid.ofRows
private theorem box22839_14_gram28_run0_eq : (box22839_14_gram26_right.bind (run row22839Orientation.signs 32 0x54baa587a5b485b4b8a4b854b4a0b46084bab8a4b854b054a054b4a06490b46084baa574b854b054a05460527532b4a06490b4606540843032108475a574a754b054a054605275327351435140518531b4603250215065405310)) = box22839_14_gram28_run0 := by decide +kernel

private def box22839_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram28_run0.bind (run row22839Orientation.signs 13 0x54baa587a5b485b4b8a4b854b4a0b46084bab8a4b854b054a054))).map Grid.toRows)
private def box22839_14_gram28_run32 : Option (Grid 12) := box22839_14_gram28_run32Rows.map Grid.ofRows
private theorem box22839_14_gram28_run32_eq : (box22839_14_gram28_run0.bind (run row22839Orientation.signs 13 0x54baa587a5b485b4b8a4b854b4a0b46084bab8a4b854b054a054)) = box22839_14_gram28_run32 := by decide +kernel

private theorem box22839_14_gram28_run : box22839_14_gram26_right.bind (run row22839Orientation.signs 45 0x54baa587a5b485b4b8a4b854b4a0b46084bab8a4b854b054a054b4a06490b46084baa574b854b054a05460527532b4a06490b4606540843032108475a574a754b054a054605275327351435140518531b4603250215065405310) = box22839_14_gram28_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x54baa587a5b485b4b8a4b854b4a0b46084bab8a4b854b054a054b4a06490b46084baa574b854b054a05460527532b4a06490b4606540843032108475a574a754b054a054605275327351435140518531b4603250215065405310 box22839_14_gram28_run0_eq (box22839_14_gram28_run32_eq)

def box22839_14_gram28 : Tree 12 := .close 45 0x54baa587a5b485b4b8a4b854b4a0b46084bab8a4b854b054a054b4a06490b46084baa574b854b054a05460527532b4a06490b4606540843032108475a574a754b054a054605275327351435140518531b4603250215065405310
private theorem box22839_14_gram28_checked : box22839_14_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram28_run (by decide +kernel)

def box22839_14_gram26 : Tree 12 := .split 6 0xb054b460b054b460a5744051 0 5 (186681702332351) box22839_14_gram27 box22839_14_gram28
private theorem box22839_14_gram26_checked : box22839_14_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram26_run box22839_14_gram26_left_eq box22839_14_gram26_right_eq box22839_14_gram27_checked box22839_14_gram28_checked

def box22839_14_gram24 : Tree 12 := .split 13 0xb06275323210b265654064906052735140518531215065405310 4 5 (101920599226204) box22839_14_gram25 box22839_14_gram26
private theorem box22839_14_gram24_checked : box22839_14_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram24_run box22839_14_gram24_left_eq box22839_14_gram24_right_eq box22839_14_gram25_checked box22839_14_gram26_checked

private theorem box22839_14_gram29_run : box22839_14_gram23_right.bind (run row22839Orientation.signs 0 0x0) = box22839_14_gram23_right :=
  run_from_zero row22839Orientation.signs 0 box22839_14_gram23_right

private def box22839_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram23_right 0 0 4 5 (101920599226204) false).map Grid.toRows)
private def box22839_14_gram29_left : Option (Grid 12) := box22839_14_gram29_leftRows.map Grid.ofRows
private theorem box22839_14_gram29_left_eq : splitChild? row22839Orientation.signs box22839_14_gram23_right 0 0 4 5 (101920599226204) false = box22839_14_gram29_left := by decide +kernel

private def box22839_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram23_right 0 0 4 5 (101920599226204) true).map Grid.toRows)
private def box22839_14_gram29_right : Option (Grid 12) := box22839_14_gram29_rightRows.map Grid.ofRows
private theorem box22839_14_gram29_right_eq : splitChild? row22839Orientation.signs box22839_14_gram23_right 0 0 4 5 (101920599226204) true = box22839_14_gram29_right := by decide +kernel

private def box22839_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram29_left.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_14_gram30_run0 : Option (Grid 12) := box22839_14_gram30_run0Rows.map Grid.ofRows
private theorem box22839_14_gram30_run0_eq : (box22839_14_gram29_left.bind (run row22839Orientation.signs 1 0x4051)) = box22839_14_gram30_run0 := by decide +kernel

private theorem box22839_14_gram30_run : box22839_14_gram29_left.bind (run row22839Orientation.signs 1 0x4051) = box22839_14_gram30_run0 :=
  box22839_14_gram30_run0_eq

private def box22839_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram30_run0 0 0 0 5 (201780181939121) false).map Grid.toRows)
private def box22839_14_gram30_left : Option (Grid 12) := box22839_14_gram30_leftRows.map Grid.ofRows
private theorem box22839_14_gram30_left_eq : splitChild? row22839Orientation.signs box22839_14_gram30_run0 0 0 0 5 (201780181939121) false = box22839_14_gram30_left := by decide +kernel

private def box22839_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram30_run0 0 0 0 5 (201780181939121) true).map Grid.toRows)
private def box22839_14_gram30_right : Option (Grid 12) := box22839_14_gram30_rightRows.map Grid.ofRows
private theorem box22839_14_gram30_right_eq : splitChild? row22839Orientation.signs box22839_14_gram30_run0 0 0 0 5 (201780181939121) true = box22839_14_gram30_right := by decide +kernel

private def box22839_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram30_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b054b4a06490b460b0546052b4a06490b4606540b0546052b4606540b095b054b06260526490b4606540b9a6a6b5b265a054b0626052a6406540b265a574a754a054605275326490954065403210a57460527532735140513250215065405310))).map Grid.toRows)
private def box22839_14_gram31_run0 : Option (Grid 12) := box22839_14_gram31_run0Rows.map Grid.ofRows
private theorem box22839_14_gram31_run0_eq : (box22839_14_gram30_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b054b4a06490b460b0546052b4a06490b4606540b0546052b4606540b095b054b06260526490b4606540b9a6a6b5b265a054b0626052a6406540b265a574a754a054605275326490954065403210a57460527532735140513250215065405310)) = box22839_14_gram31_run0 := by decide +kernel

private def box22839_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram31_run0.bind (run row22839Orientation.signs 24 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b054b4a06490b460b0546052b4a06490b4606540b0546052b4606540b095b054))).map Grid.toRows)
private def box22839_14_gram31_run32 : Option (Grid 12) := box22839_14_gram31_run32Rows.map Grid.ofRows
private theorem box22839_14_gram31_run32_eq : (box22839_14_gram31_run0.bind (run row22839Orientation.signs 24 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b054b4a06490b460b0546052b4a06490b4606540b0546052b4606540b095b054)) = box22839_14_gram31_run32 := by decide +kernel

private theorem box22839_14_gram31_run : box22839_14_gram30_left.bind (run row22839Orientation.signs 56 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b054b4a06490b460b0546052b4a06490b4606540b0546052b4606540b095b054b06260526490b4606540b9a6a6b5b265a054b0626052a6406540b265a574a754a054605275326490954065403210a57460527532735140513250215065405310) = box22839_14_gram31_run32 :=
  run_from_eq row22839Orientation.signs 32 24 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b054b4a06490b460b0546052b4a06490b4606540b0546052b4606540b095b054b06260526490b4606540b9a6a6b5b265a054b0626052a6406540b265a574a754a054605275326490954065403210a57460527532735140513250215065405310 box22839_14_gram31_run0_eq (box22839_14_gram31_run32_eq)

def box22839_14_gram31 : Tree 12 := .close 56 0xa4b5b4a5a5b4a574b46054bab4a5a5b4b054b4a06490b460b0546052b4a06490b4606540b0546052b4606540b095b054b06260526490b4606540b9a6a6b5b265a054b0626052a6406540b265a574a754a054605275326490954065403210a57460527532735140513250215065405310
private theorem box22839_14_gram31_checked : box22839_14_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram31_run (by decide +kernel)

private def box22839_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram30_right.bind (run row22839Orientation.signs 10 0x605275326540321021533210a574405121505310))).map Grid.toRows)
private def box22839_14_gram32_run0 : Option (Grid 12) := box22839_14_gram32_run0Rows.map Grid.ofRows
private theorem box22839_14_gram32_run0_eq : (box22839_14_gram30_right.bind (run row22839Orientation.signs 10 0x605275326540321021533210a574405121505310)) = box22839_14_gram32_run0 := by decide +kernel

private theorem box22839_14_gram32_run : box22839_14_gram30_right.bind (run row22839Orientation.signs 10 0x605275326540321021533210a574405121505310) = box22839_14_gram32_run0 :=
  box22839_14_gram32_run0_eq

private def box22839_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram32_run0 0 0 4 5 (96977522055094) false).map Grid.toRows)
private def box22839_14_gram32_left : Option (Grid 12) := box22839_14_gram32_leftRows.map Grid.ofRows
private theorem box22839_14_gram32_left_eq : splitChild? row22839Orientation.signs box22839_14_gram32_run0 0 0 4 5 (96977522055094) false = box22839_14_gram32_left := by decide +kernel

private def box22839_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram32_run0 0 0 4 5 (96977522055094) true).map Grid.toRows)
private def box22839_14_gram32_right : Option (Grid 12) := box22839_14_gram32_rightRows.map Grid.ofRows
private theorem box22839_14_gram32_right_eq : splitChild? row22839Orientation.signs box22839_14_gram32_run0 0 0 4 5 (96977522055094) true = box22839_14_gram32_right := by decide +kernel

private def box22839_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram32_left.bind (run row22839Orientation.signs 25 0x605464936352645065baa5b6a6b5a640654065baa5b6a6b560526490a6406540a054605264906540a574a754904343514051))).map Grid.toRows)
private def box22839_14_gram33_run0 : Option (Grid 12) := box22839_14_gram33_run0Rows.map Grid.ofRows
private theorem box22839_14_gram33_run0_eq : (box22839_14_gram32_left.bind (run row22839Orientation.signs 25 0x605464936352645065baa5b6a6b5a640654065baa5b6a6b560526490a6406540a054605264906540a574a754904343514051)) = box22839_14_gram33_run0 := by decide +kernel

private theorem box22839_14_gram33_run : box22839_14_gram32_left.bind (run row22839Orientation.signs 25 0x605464936352645065baa5b6a6b5a640654065baa5b6a6b560526490a6406540a054605264906540a574a754904343514051) = box22839_14_gram33_run0 :=
  box22839_14_gram33_run0_eq

def box22839_14_gram33 : Tree 12 := .close 25 0x605464936352645065baa5b6a6b5a640654065baa5b6a6b560526490a6406540a054605264906540a574a754904343514051
private theorem box22839_14_gram33_checked : box22839_14_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram33_run (by decide +kernel)

private def box22839_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram32_right.bind (run row22839Orientation.signs 32 0xb054b4a0b460b095b054b043b9a6a6b5b4a5b395a5b6b9a6a6b56540a5b6a6b56052a6406540a5b6a6b56490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540b354605264906540b495a0546052649095406540a574a7549543a043904360524351405164906540))).map Grid.toRows)
private def box22839_14_gram34_run0 : Option (Grid 12) := box22839_14_gram34_run0Rows.map Grid.ofRows
private theorem box22839_14_gram34_run0_eq : (box22839_14_gram32_right.bind (run row22839Orientation.signs 32 0xb054b4a0b460b095b054b043b9a6a6b5b4a5b395a5b6b9a6a6b56540a5b6a6b56052a6406540a5b6a6b56490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540b354605264906540b495a0546052649095406540a574a7549543a043904360524351405164906540)) = box22839_14_gram34_run0 := by decide +kernel

private def box22839_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram34_run0.bind (run row22839Orientation.signs 30 0xb054b4a0b460b095b054b043b9a6a6b5b4a5b395a5b6b9a6a6b56540a5b6a6b56052a6406540a5b6a6b56490a6406540a5b6a6b560526490a6406540))).map Grid.toRows)
private def box22839_14_gram34_run32 : Option (Grid 12) := box22839_14_gram34_run32Rows.map Grid.ofRows
private theorem box22839_14_gram34_run32_eq : (box22839_14_gram34_run0.bind (run row22839Orientation.signs 30 0xb054b4a0b460b095b054b043b9a6a6b5b4a5b395a5b6b9a6a6b56540a5b6a6b56052a6406540a5b6a6b56490a6406540a5b6a6b560526490a6406540)) = box22839_14_gram34_run32 := by decide +kernel

private theorem box22839_14_gram34_run : box22839_14_gram32_right.bind (run row22839Orientation.signs 62 0xb054b4a0b460b095b054b043b9a6a6b5b4a5b395a5b6b9a6a6b56540a5b6a6b56052a6406540a5b6a6b56490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540b354605264906540b495a0546052649095406540a574a7549543a043904360524351405164906540) = box22839_14_gram34_run32 :=
  run_from_eq row22839Orientation.signs 32 30 0xb054b4a0b460b095b054b043b9a6a6b5b4a5b395a5b6b9a6a6b56540a5b6a6b56052a6406540a5b6a6b56490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540b354605264906540b495a0546052649095406540a574a7549543a043904360524351405164906540 box22839_14_gram34_run0_eq (box22839_14_gram34_run32_eq)

private def box22839_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram34_run32 0 0 0 5 (205554801840813) false).map Grid.toRows)
private def box22839_14_gram34_left : Option (Grid 12) := box22839_14_gram34_leftRows.map Grid.ofRows
private theorem box22839_14_gram34_left_eq : splitChild? row22839Orientation.signs box22839_14_gram34_run32 0 0 0 5 (205554801840813) false = box22839_14_gram34_left := by decide +kernel

private def box22839_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram34_run32 0 0 0 5 (205554801840813) true).map Grid.toRows)
private def box22839_14_gram34_right : Option (Grid 12) := box22839_14_gram34_rightRows.map Grid.ofRows
private theorem box22839_14_gram34_right_eq : splitChild? row22839Orientation.signs box22839_14_gram34_run32 0 0 0 5 (205554801840813) true = box22839_14_gram34_right := by decide +kernel

private def box22839_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram34_left.bind (run row22839Orientation.signs 10 0xa4b5b4a5a5b4a57475327351b4a0b46032505310))).map Grid.toRows)
private def box22839_14_gram35_run0 : Option (Grid 12) := box22839_14_gram35_run0Rows.map Grid.ofRows
private theorem box22839_14_gram35_run0_eq : (box22839_14_gram34_left.bind (run row22839Orientation.signs 10 0xa4b5b4a5a5b4a57475327351b4a0b46032505310)) = box22839_14_gram35_run0 := by decide +kernel

private theorem box22839_14_gram35_run : box22839_14_gram34_left.bind (run row22839Orientation.signs 10 0xa4b5b4a5a5b4a57475327351b4a0b46032505310) = box22839_14_gram35_run0 :=
  box22839_14_gram35_run0_eq

def box22839_14_gram35 : Tree 12 := .close 10 0xa4b5b4a5a5b4a57475327351b4a0b46032505310
private theorem box22839_14_gram35_checked : box22839_14_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram35_run (by decide +kernel)

private def box22839_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram34_right.bind (run row22839Orientation.signs 7 0x40b6b4a5a5b4b0a44051b4a0b460))).map Grid.toRows)
private def box22839_14_gram36_run0 : Option (Grid 12) := box22839_14_gram36_run0Rows.map Grid.ofRows
private theorem box22839_14_gram36_run0_eq : (box22839_14_gram34_right.bind (run row22839Orientation.signs 7 0x40b6b4a5a5b4b0a44051b4a0b460)) = box22839_14_gram36_run0 := by decide +kernel

private theorem box22839_14_gram36_run : box22839_14_gram34_right.bind (run row22839Orientation.signs 7 0x40b6b4a5a5b4b0a44051b4a0b460) = box22839_14_gram36_run0 :=
  box22839_14_gram36_run0_eq

def box22839_14_gram36 : Tree 12 := .close 7 0x40b6b4a5a5b4b0a44051b4a0b460
private theorem box22839_14_gram36_checked : box22839_14_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram36_run (by decide +kernel)

def box22839_14_gram34 : Tree 12 := .split 62 0xb054b4a0b460b095b054b043b9a6a6b5b4a5b395a5b6b9a6a6b56540a5b6a6b56052a6406540a5b6a6b56490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540b354605264906540b495a0546052649095406540a574a7549543a043904360524351405164906540 0 5 (205554801840813) box22839_14_gram35 box22839_14_gram36
private theorem box22839_14_gram34_checked : box22839_14_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram34_run box22839_14_gram34_left_eq box22839_14_gram34_right_eq box22839_14_gram35_checked box22839_14_gram36_checked

def box22839_14_gram32 : Tree 12 := .split 10 0x605275326540321021533210a574405121505310 4 5 (96977522055094) box22839_14_gram33 box22839_14_gram34
private theorem box22839_14_gram32_checked : box22839_14_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram32_run box22839_14_gram32_left_eq box22839_14_gram32_right_eq box22839_14_gram33_checked box22839_14_gram34_checked

def box22839_14_gram30 : Tree 12 := .split 1 0x4051 0 5 (201780181939121) box22839_14_gram31 box22839_14_gram32
private theorem box22839_14_gram30_checked : box22839_14_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram30_run box22839_14_gram30_left_eq box22839_14_gram30_right_eq box22839_14_gram31_checked box22839_14_gram32_checked

private theorem box22839_14_gram37_run : box22839_14_gram29_right.bind (run row22839Orientation.signs 0 0x0) = box22839_14_gram29_right :=
  run_from_zero row22839Orientation.signs 0 box22839_14_gram29_right

private def box22839_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram29_right 0 0 0 5 (201780181939121) false).map Grid.toRows)
private def box22839_14_gram37_left : Option (Grid 12) := box22839_14_gram37_leftRows.map Grid.ofRows
private theorem box22839_14_gram37_left_eq : splitChild? row22839Orientation.signs box22839_14_gram29_right 0 0 0 5 (201780181939121) false = box22839_14_gram37_left := by decide +kernel

private def box22839_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram29_right 0 0 0 5 (201780181939121) true).map Grid.toRows)
private def box22839_14_gram37_right : Option (Grid 12) := box22839_14_gram37_rightRows.map Grid.ofRows
private theorem box22839_14_gram37_right_eq : splitChild? row22839Orientation.signs box22839_14_gram29_right 0 0 0 5 (201780181939121) true = box22839_14_gram37_right := by decide +kernel

private def box22839_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram37_left.bind (run row22839Orientation.signs 10 0xa574753264903210605273514051215065405310))).map Grid.toRows)
private def box22839_14_gram38_run0 : Option (Grid 12) := box22839_14_gram38_run0Rows.map Grid.ofRows
private theorem box22839_14_gram38_run0_eq : (box22839_14_gram37_left.bind (run row22839Orientation.signs 10 0xa574753264903210605273514051215065405310)) = box22839_14_gram38_run0 := by decide +kernel

private theorem box22839_14_gram38_run : box22839_14_gram37_left.bind (run row22839Orientation.signs 10 0xa574753264903210605273514051215065405310) = box22839_14_gram38_run0 :=
  box22839_14_gram38_run0_eq

private def box22839_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram38_run0 0 0 4 5 (106863676397313) false).map Grid.toRows)
private def box22839_14_gram38_left : Option (Grid 12) := box22839_14_gram38_leftRows.map Grid.ofRows
private theorem box22839_14_gram38_left_eq : splitChild? row22839Orientation.signs box22839_14_gram38_run0 0 0 4 5 (106863676397313) false = box22839_14_gram38_left := by decide +kernel

private def box22839_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram38_run0 0 0 4 5 (106863676397313) true).map Grid.toRows)
private def box22839_14_gram38_right : Option (Grid 12) := box22839_14_gram38_rightRows.map Grid.ofRows
private theorem box22839_14_gram38_right_eq : splitChild? row22839Orientation.signs box22839_14_gram38_run0 0 0 4 5 (106863676397313) true = box22839_14_gram38_right := by decide +kernel

private def box22839_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram38_left.bind (run row22839Orientation.signs 32 0x409664b5b4a5a5b4605265baa6b5b4a5a5b4b4a0b460b054b4a0b460b095b054b0626052a6406540b9a6a6b5b495b265a0546052a64095406540a574a754a05490436052435140516540))).map Grid.toRows)
private def box22839_14_gram39_run0 : Option (Grid 12) := box22839_14_gram39_run0Rows.map Grid.ofRows
private theorem box22839_14_gram39_run0_eq : (box22839_14_gram38_left.bind (run row22839Orientation.signs 32 0x409664b5b4a5a5b4605265baa6b5b4a5a5b4b4a0b460b054b4a0b460b095b054b0626052a6406540b9a6a6b5b495b265a0546052a64095406540a574a754a05490436052435140516540)) = box22839_14_gram39_run0 := by decide +kernel

private def box22839_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram39_run0.bind (run row22839Orientation.signs 5 0x409664b5b4a5a5b46052))).map Grid.toRows)
private def box22839_14_gram39_run32 : Option (Grid 12) := box22839_14_gram39_run32Rows.map Grid.ofRows
private theorem box22839_14_gram39_run32_eq : (box22839_14_gram39_run0.bind (run row22839Orientation.signs 5 0x409664b5b4a5a5b46052)) = box22839_14_gram39_run32 := by decide +kernel

private theorem box22839_14_gram39_run : box22839_14_gram38_left.bind (run row22839Orientation.signs 37 0x409664b5b4a5a5b4605265baa6b5b4a5a5b4b4a0b460b054b4a0b460b095b054b0626052a6406540b9a6a6b5b495b265a0546052a64095406540a574a754a05490436052435140516540) = box22839_14_gram39_run32 :=
  run_from_eq row22839Orientation.signs 32 5 0x409664b5b4a5a5b4605265baa6b5b4a5a5b4b4a0b460b054b4a0b460b095b054b0626052a6406540b9a6a6b5b495b265a0546052a64095406540a574a754a05490436052435140516540 box22839_14_gram39_run0_eq (box22839_14_gram39_run32_eq)

def box22839_14_gram39 : Tree 12 := .close 37 0x409664b5b4a5a5b4605265baa6b5b4a5a5b4b4a0b460b054b4a0b460b095b054b0626052a6406540b9a6a6b5b495b265a0546052a64095406540a574a754a05490436052435140516540
private theorem box22839_14_gram39_checked : box22839_14_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram39_run (by decide +kernel)

private def box22839_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram38_right.bind (run row22839Orientation.signs 7 0xb9a6a6b5b354b495a57443519540))).map Grid.toRows)
private def box22839_14_gram40_run0 : Option (Grid 12) := box22839_14_gram40_run0Rows.map Grid.ofRows
private theorem box22839_14_gram40_run0_eq : (box22839_14_gram38_right.bind (run row22839Orientation.signs 7 0xb9a6a6b5b354b495a57443519540)) = box22839_14_gram40_run0 := by decide +kernel

private theorem box22839_14_gram40_run : box22839_14_gram38_right.bind (run row22839Orientation.signs 7 0xb9a6a6b5b354b495a57443519540) = box22839_14_gram40_run0 :=
  box22839_14_gram40_run0_eq

private def box22839_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram40_run0 0 0 0 5 (198005562037428) false).map Grid.toRows)
private def box22839_14_gram40_left : Option (Grid 12) := box22839_14_gram40_leftRows.map Grid.ofRows
private theorem box22839_14_gram40_left_eq : splitChild? row22839Orientation.signs box22839_14_gram40_run0 0 0 0 5 (198005562037428) false = box22839_14_gram40_left := by decide +kernel

private def box22839_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram40_run0 0 0 0 5 (198005562037428) true).map Grid.toRows)
private def box22839_14_gram40_right : Option (Grid 12) := box22839_14_gram40_rightRows.map Grid.ofRows
private theorem box22839_14_gram40_right_eq : splitChild? row22839Orientation.signs box22839_14_gram40_run0 0 0 0 5 (198005562037428) true = box22839_14_gram40_right := by decide +kernel

private def box22839_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram40_left.bind (run row22839Orientation.signs 32 0xa475a5b4a7647621a6b064b0b4a0b460a0b9a7547154b054a054b4a06490b960b460b095a574b054a054619395439143b04390436352605275327351435140513250215065405310))).map Grid.toRows)
private def box22839_14_gram41_run0 : Option (Grid 12) := box22839_14_gram41_run0Rows.map Grid.ofRows
private theorem box22839_14_gram41_run0_eq : (box22839_14_gram40_left.bind (run row22839Orientation.signs 32 0xa475a5b4a7647621a6b064b0b4a0b460a0b9a7547154b054a054b4a06490b960b460b095a574b054a054619395439143b04390436352605275327351435140513250215065405310)) = box22839_14_gram41_run0 := by decide +kernel

private def box22839_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram41_run0.bind (run row22839Orientation.signs 4 0xa475a5b4a7647621))).map Grid.toRows)
private def box22839_14_gram41_run32 : Option (Grid 12) := box22839_14_gram41_run32Rows.map Grid.ofRows
private theorem box22839_14_gram41_run32_eq : (box22839_14_gram41_run0.bind (run row22839Orientation.signs 4 0xa475a5b4a7647621)) = box22839_14_gram41_run32 := by decide +kernel

private theorem box22839_14_gram41_run : box22839_14_gram40_left.bind (run row22839Orientation.signs 36 0xa475a5b4a7647621a6b064b0b4a0b460a0b9a7547154b054a054b4a06490b960b460b095a574b054a054619395439143b04390436352605275327351435140513250215065405310) = box22839_14_gram41_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0xa475a5b4a7647621a6b064b0b4a0b460a0b9a7547154b054a054b4a06490b960b460b095a574b054a054619395439143b04390436352605275327351435140513250215065405310 box22839_14_gram41_run0_eq (box22839_14_gram41_run32_eq)

def box22839_14_gram41 : Tree 12 := .close 36 0xa475a5b4a7647621a6b064b0b4a0b460a0b9a7547154b054a054b4a06490b960b460b095a574b054a054619395439143b04390436352605275327351435140513250215065405310
private theorem box22839_14_gram41_checked : box22839_14_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram41_run (by decide +kernel)

private def box22839_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram40_right.bind (run row22839Orientation.signs 28 0x40b6b4a5a5b4b0a4a574a05475327351b4a0b460a574a754b0547532b4a06490b4603210b095b054a0549543b04390434351405121505310))).map Grid.toRows)
private def box22839_14_gram42_run0 : Option (Grid 12) := box22839_14_gram42_run0Rows.map Grid.ofRows
private theorem box22839_14_gram42_run0_eq : (box22839_14_gram40_right.bind (run row22839Orientation.signs 28 0x40b6b4a5a5b4b0a4a574a05475327351b4a0b460a574a754b0547532b4a06490b4603210b095b054a0549543b04390434351405121505310)) = box22839_14_gram42_run0 := by decide +kernel

private theorem box22839_14_gram42_run : box22839_14_gram40_right.bind (run row22839Orientation.signs 28 0x40b6b4a5a5b4b0a4a574a05475327351b4a0b460a574a754b0547532b4a06490b4603210b095b054a0549543b04390434351405121505310) = box22839_14_gram42_run0 :=
  box22839_14_gram42_run0_eq

def box22839_14_gram42 : Tree 12 := .close 28 0x40b6b4a5a5b4b0a4a574a05475327351b4a0b460a574a754b0547532b4a06490b4603210b095b054a0549543b04390434351405121505310
private theorem box22839_14_gram42_checked : box22839_14_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram42_run (by decide +kernel)

def box22839_14_gram40 : Tree 12 := .split 7 0xb9a6a6b5b354b495a57443519540 0 5 (198005562037428) box22839_14_gram41 box22839_14_gram42
private theorem box22839_14_gram40_checked : box22839_14_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram40_run box22839_14_gram40_left_eq box22839_14_gram40_right_eq box22839_14_gram41_checked box22839_14_gram42_checked

def box22839_14_gram38 : Tree 12 := .split 10 0xa574753264903210605273514051215065405310 4 5 (106863676397313) box22839_14_gram39 box22839_14_gram40
private theorem box22839_14_gram38_checked : box22839_14_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram38_run box22839_14_gram38_left_eq box22839_14_gram38_right_eq box22839_14_gram39_checked box22839_14_gram40_checked

private def box22839_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram37_right.bind (run row22839Orientation.signs 10 0x75323210b4952153954065403210405121505310))).map Grid.toRows)
private def box22839_14_gram43_run0 : Option (Grid 12) := box22839_14_gram43_run0Rows.map Grid.ofRows
private theorem box22839_14_gram43_run0_eq : (box22839_14_gram37_right.bind (run row22839Orientation.signs 10 0x75323210b4952153954065403210405121505310)) = box22839_14_gram43_run0 := by decide +kernel

private theorem box22839_14_gram43_run : box22839_14_gram37_right.bind (run row22839Orientation.signs 10 0x75323210b4952153954065403210405121505310) = box22839_14_gram43_run0 :=
  box22839_14_gram43_run0_eq

private def box22839_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram43_run0 0 0 4 5 (106863676397313) false).map Grid.toRows)
private def box22839_14_gram43_left : Option (Grid 12) := box22839_14_gram43_leftRows.map Grid.ofRows
private theorem box22839_14_gram43_left_eq : splitChild? row22839Orientation.signs box22839_14_gram43_run0 0 0 4 5 (106863676397313) false = box22839_14_gram43_left := by decide +kernel

private def box22839_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_14_gram43_run0 0 0 4 5 (106863676397313) true).map Grid.toRows)
private def box22839_14_gram43_right : Option (Grid 12) := box22839_14_gram43_rightRows.map Grid.ofRows
private theorem box22839_14_gram43_right_eq : splitChild? row22839Orientation.signs box22839_14_gram43_run0 0 0 4 5 (106863676397313) true = box22839_14_gram43_right := by decide +kernel

private def box22839_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram43_left.bind (run row22839Orientation.signs 32 0x54838543854185ba84baa5b4b8a4b854b46084bab4a5a5b4b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b095b0546490b960b460b095b054b04360526540b9a6b354a054985364909540b4958475a574a7439543904343514051))).map Grid.toRows)
private def box22839_14_gram44_run0 : Option (Grid 12) := box22839_14_gram44_run0Rows.map Grid.ofRows
private theorem box22839_14_gram44_run0_eq : (box22839_14_gram43_left.bind (run row22839Orientation.signs 32 0x54838543854185ba84baa5b4b8a4b854b46084bab4a5a5b4b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b095b0546490b960b460b095b054b04360526540b9a6b354a054985364909540b4958475a574a7439543904343514051)) = box22839_14_gram44_run0 := by decide +kernel

private def box22839_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram44_run0.bind (run row22839Orientation.signs 17 0x54838543854185ba84baa5b4b8a4b854b46084bab4a5a5b4b854b054b4a06490b460))).map Grid.toRows)
private def box22839_14_gram44_run32 : Option (Grid 12) := box22839_14_gram44_run32Rows.map Grid.ofRows
private theorem box22839_14_gram44_run32_eq : (box22839_14_gram44_run0.bind (run row22839Orientation.signs 17 0x54838543854185ba84baa5b4b8a4b854b46084bab4a5a5b4b854b054b4a06490b460)) = box22839_14_gram44_run32 := by decide +kernel

private theorem box22839_14_gram44_run : box22839_14_gram43_left.bind (run row22839Orientation.signs 49 0x54838543854185ba84baa5b4b8a4b854b46084bab4a5a5b4b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b095b0546490b960b460b095b054b04360526540b9a6b354a054985364909540b4958475a574a7439543904343514051) = box22839_14_gram44_run32 :=
  run_from_eq row22839Orientation.signs 32 17 0x54838543854185ba84baa5b4b8a4b854b46084bab4a5a5b4b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b095b0546490b960b460b095b054b04360526540b9a6b354a054985364909540b4958475a574a7439543904343514051 box22839_14_gram44_run0_eq (box22839_14_gram44_run32_eq)

def box22839_14_gram44 : Tree 12 := .close 49 0x54838543854185ba84baa5b4b8a4b854b46084bab4a5a5b4b854b054b4a06490b46084bab895b0546052b4a0b960b4606540b095b0546490b960b460b095b054b04360526540b9a6b354a054985364909540b4958475a574a7439543904343514051
private theorem box22839_14_gram44_checked : box22839_14_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box22839_14_gram44_run (by decide +kernel)

private def box22839_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram43_right.bind (run row22839Orientation.signs 32 0xb0a4a084b0548453805385438541b46085ba84baa5b9b4a58475b8a4b854b0548541b4a0b960b460a94084baa5b9a0b4b8a4a974b854a754b054b4a0b960b46084bab895a5b4b054b4a0b960b460b054b4a0b460b095b054b960b460b054a054b460b095a574a754b0549853b043857195416490b9a6a6b5b4958475a5749754b354715495439143904343514051))).map Grid.toRows)
private def box22839_14_gram45_run0 : Option (Grid 12) := box22839_14_gram45_run0Rows.map Grid.ofRows
private theorem box22839_14_gram45_run0_eq : (box22839_14_gram43_right.bind (run row22839Orientation.signs 32 0xb0a4a084b0548453805385438541b46085ba84baa5b9b4a58475b8a4b854b0548541b4a0b960b460a94084baa5b9a0b4b8a4a974b854a754b054b4a0b960b46084bab895a5b4b054b4a0b960b460b054b4a0b460b095b054b960b460b054a054b460b095a574a754b0549853b043857195416490b9a6a6b5b4958475a5749754b354715495439143904343514051)) = box22839_14_gram45_run0 := by decide +kernel

private def box22839_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram45_run0.bind (run row22839Orientation.signs 32 0xb0a4a084b0548453805385438541b46085ba84baa5b9b4a58475b8a4b854b0548541b4a0b960b460a94084baa5b9a0b4b8a4a974b854a754b054b4a0b960b46084bab895a5b4b054b4a0b960b460))).map Grid.toRows)
private def box22839_14_gram45_run32 : Option (Grid 12) := box22839_14_gram45_run32Rows.map Grid.ofRows
private theorem box22839_14_gram45_run32_eq : (box22839_14_gram45_run0.bind (run row22839Orientation.signs 32 0xb0a4a084b0548453805385438541b46085ba84baa5b9b4a58475b8a4b854b0548541b4a0b960b460a94084baa5b9a0b4b8a4a974b854a754b054b4a0b960b46084bab895a5b4b054b4a0b960b460)) = box22839_14_gram45_run32 := by decide +kernel

private def box22839_14_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_14_gram45_run32.bind (run row22839Orientation.signs 7 0xb0a4a084b0548453805385438541))).map Grid.toRows)
private def box22839_14_gram45_run64 : Option (Grid 12) := box22839_14_gram45_run64Rows.map Grid.ofRows
private theorem box22839_14_gram45_run64_eq : (box22839_14_gram45_run32.bind (run row22839Orientation.signs 7 0xb0a4a084b0548453805385438541)) = box22839_14_gram45_run64 := by decide +kernel

private theorem box22839_14_gram45_run : box22839_14_gram43_right.bind (run row22839Orientation.signs 71 0xb0a4a084b0548453805385438541b46085ba84baa5b9b4a58475b8a4b854b0548541b4a0b960b460a94084baa5b9a0b4b8a4a974b854a754b054b4a0b960b46084bab895a5b4b054b4a0b960b460b054b4a0b460b095b054b960b460b054a054b460b095a574a754b0549853b043857195416490b9a6a6b5b4958475a5749754b354715495439143904343514051) = box22839_14_gram45_run64 :=
  run_from_eq row22839Orientation.signs 32 39 0xb0a4a084b0548453805385438541b46085ba84baa5b9b4a58475b8a4b854b0548541b4a0b960b460a94084baa5b9a0b4b8a4a974b854a754b054b4a0b960b46084bab895a5b4b054b4a0b960b460b054b4a0b460b095b054b960b460b054a054b460b095a574a754b0549853b043857195416490b9a6a6b5b4958475a5749754b354715495439143904343514051 box22839_14_gram45_run0_eq (run_from_eq row22839Orientation.signs 32 7 0xb0a4a084b0548453805385438541b46085ba84baa5b9b4a58475b8a4b854b0548541b4a0b960b460a94084baa5b9a0b4b8a4a974b854a754b054b4a0b960b46084bab895a5b4b054b4a0b960b460 box22839_14_gram45_run32_eq (box22839_14_gram45_run64_eq))

def box22839_14_gram45 : Tree 12 := .close 71 0xb0a4a084b0548453805385438541b46085ba84baa5b9b4a58475b8a4b854b0548541b4a0b960b460a94084baa5b9a0b4b8a4a974b854a754b054b4a0b960b46084bab895a5b4b054b4a0b960b460b054b4a0b460b095b054b960b460b054a054b460b095a574a754b0549853b043857195416490b9a6a6b5b4958475a5749754b354715495439143904343514051
private theorem box22839_14_gram45_checked : box22839_14_gram45.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box22839_14_gram45_run (by decide +kernel)

def box22839_14_gram43 : Tree 12 := .split 10 0x75323210b4952153954065403210405121505310 4 5 (106863676397313) box22839_14_gram44 box22839_14_gram45
private theorem box22839_14_gram43_checked : box22839_14_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram43_run box22839_14_gram43_left_eq box22839_14_gram43_right_eq box22839_14_gram44_checked box22839_14_gram45_checked

def box22839_14_gram37 : Tree 12 := .split 0 0x0 0 5 (201780181939121) box22839_14_gram38 box22839_14_gram43
private theorem box22839_14_gram37_checked : box22839_14_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram37_run box22839_14_gram37_left_eq box22839_14_gram37_right_eq box22839_14_gram38_checked box22839_14_gram43_checked

def box22839_14_gram29 : Tree 12 := .split 0 0x0 4 5 (101920599226204) box22839_14_gram30 box22839_14_gram37
private theorem box22839_14_gram29_checked : box22839_14_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram29_run box22839_14_gram29_left_eq box22839_14_gram29_right_eq box22839_14_gram30_checked box22839_14_gram37_checked

def box22839_14_gram23 : Tree 12 := .split 2 0x64904051 0 5 (194230942135736) box22839_14_gram24 box22839_14_gram29
private theorem box22839_14_gram23_checked : box22839_14_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram23_run box22839_14_gram23_left_eq box22839_14_gram23_right_eq box22839_14_gram24_checked box22839_14_gram29_checked

def box22839_14_gram13 : Tree 12 := .split 0 0x0 4 5 (92034444883985) box22839_14_gram14 box22839_14_gram23
theorem box22839_14_gram13_checked : box22839_14_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram13_run box22839_14_gram13_left_eq box22839_14_gram13_right_eq box22839_14_gram14_checked box22839_14_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
