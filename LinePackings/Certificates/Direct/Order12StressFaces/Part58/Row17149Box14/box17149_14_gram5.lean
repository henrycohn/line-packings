module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box14.Bounds

/-! # Gram checks for row 17149 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17149_14_gram5_run : box17149_14_gram1_right.bind (run row17149Orientation.signs 0 0x0) = box17149_14_gram1_right :=
  run_from_zero row17149Orientation.signs 0 box17149_14_gram1_right

private def box17149_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram1_right 0 0 4 5 (73916127129659) false).map Grid.toRows)
private def box17149_14_gram5_left : Option (Grid 12) := box17149_14_gram5_leftRows.map Grid.ofRows
private theorem box17149_14_gram5_left_eq : splitChild? row17149Orientation.signs box17149_14_gram1_right 0 0 4 5 (73916127129659) false = box17149_14_gram5_left := by decide +kernel

private def box17149_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram1_right 0 0 4 5 (73916127129659) true).map Grid.toRows)
private def box17149_14_gram5_right : Option (Grid 12) := box17149_14_gram5_rightRows.map Grid.ofRows
private theorem box17149_14_gram5_right_eq : splitChild? row17149Orientation.signs box17149_14_gram1_right 0 0 4 5 (73916127129659) true = box17149_14_gram5_right := by decide +kernel

private theorem box17149_14_gram6_run : box17149_14_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_14_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_14_gram5_left

private def box17149_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram5_left 0 0 5 6 (164078535502710) false).map Grid.toRows)
private def box17149_14_gram6_left : Option (Grid 12) := box17149_14_gram6_leftRows.map Grid.ofRows
private theorem box17149_14_gram6_left_eq : splitChild? row17149Orientation.signs box17149_14_gram5_left 0 0 5 6 (164078535502710) false = box17149_14_gram6_left := by decide +kernel

private def box17149_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram5_left 0 0 5 6 (164078535502710) true).map Grid.toRows)
private def box17149_14_gram6_right : Option (Grid 12) := box17149_14_gram6_rightRows.map Grid.ofRows
private theorem box17149_14_gram6_right_eq : splitChild? row17149Orientation.signs box17149_14_gram5_left 0 0 5 6 (164078535502710) true = box17149_14_gram6_right := by decide +kernel

private def box17149_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram6_left.bind (run row17149Orientation.signs 1 0x5096))).map Grid.toRows)
private def box17149_14_gram7_run0 : Option (Grid 12) := box17149_14_gram7_run0Rows.map Grid.ofRows
private theorem box17149_14_gram7_run0_eq : (box17149_14_gram6_left.bind (run row17149Orientation.signs 1 0x5096)) = box17149_14_gram7_run0 := by decide +kernel

private theorem box17149_14_gram7_run : box17149_14_gram6_left.bind (run row17149Orientation.signs 1 0x5096) = box17149_14_gram7_run0 :=
  box17149_14_gram7_run0_eq

private def box17149_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram7_run0 0 0 4 5 (51347244694184) false).map Grid.toRows)
private def box17149_14_gram7_left : Option (Grid 12) := box17149_14_gram7_leftRows.map Grid.ofRows
private theorem box17149_14_gram7_left_eq : splitChild? row17149Orientation.signs box17149_14_gram7_run0 0 0 4 5 (51347244694184) false = box17149_14_gram7_left := by decide +kernel

private def box17149_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram7_run0 0 0 4 5 (51347244694184) true).map Grid.toRows)
private def box17149_14_gram7_right : Option (Grid 12) := box17149_14_gram7_rightRows.map Grid.ofRows
private theorem box17149_14_gram7_right_eq : splitChild? row17149Orientation.signs box17149_14_gram7_run0 0 0 4 5 (51347244694184) true = box17149_14_gram7_right := by decide +kernel

private theorem box17149_14_gram8_run : box17149_14_gram7_left.bind (run row17149Orientation.signs 0 0x0) = box17149_14_gram7_left :=
  run_from_zero row17149Orientation.signs 0 box17149_14_gram7_left

private def box17149_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram7_left 0 0 5 6 (145226780024622) false).map Grid.toRows)
private def box17149_14_gram8_left : Option (Grid 12) := box17149_14_gram8_leftRows.map Grid.ofRows
private theorem box17149_14_gram8_left_eq : splitChild? row17149Orientation.signs box17149_14_gram7_left 0 0 5 6 (145226780024622) false = box17149_14_gram8_left := by decide +kernel

private def box17149_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram7_left 0 0 5 6 (145226780024622) true).map Grid.toRows)
private def box17149_14_gram8_right : Option (Grid 12) := box17149_14_gram8_rightRows.map Grid.ofRows
private theorem box17149_14_gram8_right_eq : splitChild? row17149Orientation.signs box17149_14_gram7_left 0 0 5 6 (145226780024622) true = box17149_14_gram8_right := by decide +kernel

private def box17149_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram8_left.bind (run row17149Orientation.signs 4 0xa562a29650969265))).map Grid.toRows)
private def box17149_14_gram9_run0 : Option (Grid 12) := box17149_14_gram9_run0Rows.map Grid.ofRows
private theorem box17149_14_gram9_run0_eq : (box17149_14_gram8_left.bind (run row17149Orientation.signs 4 0xa562a29650969265)) = box17149_14_gram9_run0 := by decide +kernel

private theorem box17149_14_gram9_run : box17149_14_gram8_left.bind (run row17149Orientation.signs 4 0xa562a29650969265) = box17149_14_gram9_run0 :=
  box17149_14_gram9_run0_eq

private def box17149_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram9_run0 0 0 4 5 (40062803476447) false).map Grid.toRows)
private def box17149_14_gram9_left : Option (Grid 12) := box17149_14_gram9_leftRows.map Grid.ofRows
private theorem box17149_14_gram9_left_eq : splitChild? row17149Orientation.signs box17149_14_gram9_run0 0 0 4 5 (40062803476447) false = box17149_14_gram9_left := by decide +kernel

private def box17149_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram9_run0 0 0 4 5 (40062803476447) true).map Grid.toRows)
private def box17149_14_gram9_right : Option (Grid 12) := box17149_14_gram9_rightRows.map Grid.ofRows
private theorem box17149_14_gram9_right_eq : splitChild? row17149Orientation.signs box17149_14_gram9_run0 0 0 4 5 (40062803476447) true = box17149_14_gram9_right := by decide +kernel

private def box17149_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram9_left.bind (run row17149Orientation.signs 22 0x428774a642a6a27676a47654756282a774a6a27676a476547562a8b774a676a4ba54b754765476a574a5a564))).map Grid.toRows)
private def box17149_14_gram10_run0 : Option (Grid 12) := box17149_14_gram10_run0Rows.map Grid.ofRows
private theorem box17149_14_gram10_run0_eq : (box17149_14_gram9_left.bind (run row17149Orientation.signs 22 0x428774a642a6a27676a47654756282a774a6a27676a476547562a8b774a676a4ba54b754765476a574a5a564)) = box17149_14_gram10_run0 := by decide +kernel

private theorem box17149_14_gram10_run : box17149_14_gram9_left.bind (run row17149Orientation.signs 22 0x428774a642a6a27676a47654756282a774a6a27676a476547562a8b774a676a4ba54b754765476a574a5a564) = box17149_14_gram10_run0 :=
  box17149_14_gram10_run0_eq

def box17149_14_gram10 : Tree 12 := .close 22 0x428774a642a6a27676a47654756282a774a6a27676a476547562a8b774a676a4ba54b754765476a574a5a564
private theorem box17149_14_gram10_checked : box17149_14_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box17149_14_gram10_run (by decide +kernel)

private theorem box17149_14_gram11_run : box17149_14_gram9_right.bind (run row17149Orientation.signs 0 0x0) = box17149_14_gram9_right :=
  run_from_zero row17149Orientation.signs 0 box17149_14_gram9_right

private def box17149_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram9_right 0 0 5 6 (135800902285578) false).map Grid.toRows)
private def box17149_14_gram11_left : Option (Grid 12) := box17149_14_gram11_leftRows.map Grid.ofRows
private theorem box17149_14_gram11_left_eq : splitChild? row17149Orientation.signs box17149_14_gram9_right 0 0 5 6 (135800902285578) false = box17149_14_gram11_left := by decide +kernel

private def box17149_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram9_right 0 0 5 6 (135800902285578) true).map Grid.toRows)
private def box17149_14_gram11_right : Option (Grid 12) := box17149_14_gram11_rightRows.map Grid.ofRows
private theorem box17149_14_gram11_right_eq : splitChild? row17149Orientation.signs box17149_14_gram9_right 0 0 5 6 (135800902285578) true = box17149_14_gram11_right := by decide +kernel

private def box17149_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram11_left.bind (run row17149Orientation.signs 32 0xa310a387a064a154a072607240727342514270424031a8212140431082a774a64296a2769465706576a47654407294527542329074a5a295a875926542657065a564))).map Grid.toRows)
private def box17149_14_gram12_run0 : Option (Grid 12) := box17149_14_gram12_run0Rows.map Grid.ofRows
private theorem box17149_14_gram12_run0_eq : (box17149_14_gram11_left.bind (run row17149Orientation.signs 32 0xa310a387a064a154a072607240727342514270424031a8212140431082a774a64296a2769465706576a47654407294527542329074a5a295a875926542657065a564)) = box17149_14_gram12_run0 := by decide +kernel

private def box17149_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram12_run0.bind (run row17149Orientation.signs 1 0xa310))).map Grid.toRows)
private def box17149_14_gram12_run32 : Option (Grid 12) := box17149_14_gram12_run32Rows.map Grid.ofRows
private theorem box17149_14_gram12_run32_eq : (box17149_14_gram12_run0.bind (run row17149Orientation.signs 1 0xa310)) = box17149_14_gram12_run32 := by decide +kernel

private theorem box17149_14_gram12_run : box17149_14_gram11_left.bind (run row17149Orientation.signs 33 0xa310a387a064a154a072607240727342514270424031a8212140431082a774a64296a2769465706576a47654407294527542329074a5a295a875926542657065a564) = box17149_14_gram12_run32 :=
  run_from_eq row17149Orientation.signs 32 1 0xa310a387a064a154a072607240727342514270424031a8212140431082a774a64296a2769465706576a47654407294527542329074a5a295a875926542657065a564 box17149_14_gram12_run0_eq (box17149_14_gram12_run32_eq)

def box17149_14_gram12 : Tree 12 := .close 33 0xa310a387a064a154a072607240727342514270424031a8212140431082a774a64296a2769465706576a47654407294527542329074a5a295a875926542657065a564
private theorem box17149_14_gram12_checked : box17149_14_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box17149_14_gram12_run (by decide +kernel)

private def box17149_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram11_right.bind (run row17149Orientation.signs 32 0xa67476427420428774a540727542843282714031214071304310428774a53274715470545143756240315340431082a75096507674a576a4a8744072756260527342514240314310507674a576a471a4a5644072a56274a5706576a4a254a56240213290429674a5a29594659265a564))).map Grid.toRows)
private def box17149_14_gram13_run0 : Option (Grid 12) := box17149_14_gram13_run0Rows.map Grid.ofRows
private theorem box17149_14_gram13_run0_eq : (box17149_14_gram11_right.bind (run row17149Orientation.signs 32 0xa67476427420428774a540727542843282714031214071304310428774a53274715470545143756240315340431082a75096507674a576a4a8744072756260527342514240314310507674a576a471a4a5644072a56274a5706576a4a254a56240213290429674a5a29594659265a564)) = box17149_14_gram13_run0 := by decide +kernel

private def box17149_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram13_run0.bind (run row17149Orientation.signs 24 0xa67476427420428774a540727542843282714031214071304310428774a53274715470545143756240315340431082a7))).map Grid.toRows)
private def box17149_14_gram13_run32 : Option (Grid 12) := box17149_14_gram13_run32Rows.map Grid.ofRows
private theorem box17149_14_gram13_run32_eq : (box17149_14_gram13_run0.bind (run row17149Orientation.signs 24 0xa67476427420428774a540727542843282714031214071304310428774a53274715470545143756240315340431082a7)) = box17149_14_gram13_run32 := by decide +kernel

private theorem box17149_14_gram13_run : box17149_14_gram11_right.bind (run row17149Orientation.signs 56 0xa67476427420428774a540727542843282714031214071304310428774a53274715470545143756240315340431082a75096507674a576a4a8744072756260527342514240314310507674a576a471a4a5644072a56274a5706576a4a254a56240213290429674a5a29594659265a564) = box17149_14_gram13_run32 :=
  run_from_eq row17149Orientation.signs 32 24 0xa67476427420428774a540727542843282714031214071304310428774a53274715470545143756240315340431082a75096507674a576a4a8744072756260527342514240314310507674a576a471a4a5644072a56274a5706576a4a254a56240213290429674a5a29594659265a564 box17149_14_gram13_run0_eq (box17149_14_gram13_run32_eq)

def box17149_14_gram13 : Tree 12 := .close 56 0xa67476427420428774a540727542843282714031214071304310428774a53274715470545143756240315340431082a75096507674a576a4a8744072756260527342514240314310507674a576a471a4a5644072a56274a5706576a4a254a56240213290429674a5a29594659265a564
private theorem box17149_14_gram13_checked : box17149_14_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box17149_14_gram13_run (by decide +kernel)

def box17149_14_gram11 : Tree 12 := .split 0 0x0 5 6 (135800902285578) box17149_14_gram12 box17149_14_gram13
private theorem box17149_14_gram11_checked : box17149_14_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box17149_14_gram11_run box17149_14_gram11_left_eq box17149_14_gram11_right_eq box17149_14_gram12_checked box17149_14_gram13_checked

def box17149_14_gram9 : Tree 12 := .split 4 0xa562a29650969265 4 5 (40062803476447) box17149_14_gram10 box17149_14_gram11
private theorem box17149_14_gram9_checked : box17149_14_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box17149_14_gram9_run box17149_14_gram9_left_eq box17149_14_gram9_right_eq box17149_14_gram10_checked box17149_14_gram11_checked

private def box17149_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram8_right.bind (run row17149Orientation.signs 4 0xa562a2969265a564))).map Grid.toRows)
private def box17149_14_gram14_run0 : Option (Grid 12) := box17149_14_gram14_run0Rows.map Grid.ofRows
private theorem box17149_14_gram14_run0_eq : (box17149_14_gram8_right.bind (run row17149Orientation.signs 4 0xa562a2969265a564)) = box17149_14_gram14_run0 := by decide +kernel

private theorem box17149_14_gram14_run : box17149_14_gram8_right.bind (run row17149Orientation.signs 4 0xa562a2969265a564) = box17149_14_gram14_run0 :=
  box17149_14_gram14_run0_eq

private def box17149_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram14_run0 0 0 4 5 (40062803476447) false).map Grid.toRows)
private def box17149_14_gram14_left : Option (Grid 12) := box17149_14_gram14_leftRows.map Grid.ofRows
private theorem box17149_14_gram14_left_eq : splitChild? row17149Orientation.signs box17149_14_gram14_run0 0 0 4 5 (40062803476447) false = box17149_14_gram14_left := by decide +kernel

private def box17149_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram14_run0 0 0 4 5 (40062803476447) true).map Grid.toRows)
private def box17149_14_gram14_right : Option (Grid 12) := box17149_14_gram14_rightRows.map Grid.ofRows
private theorem box17149_14_gram14_right_eq : splitChild? row17149Orientation.signs box17149_14_gram14_run0 0 0 4 5 (40062803476447) true = box17149_14_gram14_right := by decide +kernel

private def box17149_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram14_left.bind (run row17149Orientation.signs 32 0x72407420428782b674a676a4b254867240727642704284324031431082a74287a27684b574a576a432744072a5628562764275427342403143103210a8b782a7428782b6a27674a576a4a874ba54b75486724072a562754240312140431082a774a576a4a874a25470544072a562754274a5a254705486b284b2a562754274a5a564b654b254a254))).map Grid.toRows)
private def box17149_14_gram15_run0 : Option (Grid 12) := box17149_14_gram15_run0Rows.map Grid.ofRows
private theorem box17149_14_gram15_run0_eq : (box17149_14_gram14_left.bind (run row17149Orientation.signs 32 0x72407420428782b674a676a4b254867240727642704284324031431082a74287a27684b574a576a432744072a5628562764275427342403143103210a8b782a7428782b6a27674a576a4a874ba54b75486724072a562754240312140431082a774a576a4a874a25470544072a562754274a5a254705486b284b2a562754274a5a564b654b254a254)) = box17149_14_gram15_run0 := by decide +kernel

private def box17149_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram15_run0.bind (run row17149Orientation.signs 32 0x72407420428782b674a676a4b254867240727642704284324031431082a74287a27684b574a576a432744072a5628562764275427342403143103210a8b782a7428782b6a27674a5))).map Grid.toRows)
private def box17149_14_gram15_run32 : Option (Grid 12) := box17149_14_gram15_run32Rows.map Grid.ofRows
private theorem box17149_14_gram15_run32_eq : (box17149_14_gram15_run0.bind (run row17149Orientation.signs 32 0x72407420428782b674a676a4b254867240727642704284324031431082a74287a27684b574a576a432744072a5628562764275427342403143103210a8b782a7428782b6a27674a5)) = box17149_14_gram15_run32 := by decide +kernel

private def box17149_14_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram15_run32.bind (run row17149Orientation.signs 4 0x72407420428782b6))).map Grid.toRows)
private def box17149_14_gram15_run64 : Option (Grid 12) := box17149_14_gram15_run64Rows.map Grid.ofRows
private theorem box17149_14_gram15_run64_eq : (box17149_14_gram15_run32.bind (run row17149Orientation.signs 4 0x72407420428782b6)) = box17149_14_gram15_run64 := by decide +kernel

private theorem box17149_14_gram15_run : box17149_14_gram14_left.bind (run row17149Orientation.signs 68 0x72407420428782b674a676a4b254867240727642704284324031431082a74287a27684b574a576a432744072a5628562764275427342403143103210a8b782a7428782b6a27674a576a4a874ba54b75486724072a562754240312140431082a774a576a4a874a25470544072a562754274a5a254705486b284b2a562754274a5a564b654b254a254) = box17149_14_gram15_run64 :=
  run_from_eq row17149Orientation.signs 32 36 0x72407420428782b674a676a4b254867240727642704284324031431082a74287a27684b574a576a432744072a5628562764275427342403143103210a8b782a7428782b6a27674a576a4a874ba54b75486724072a562754240312140431082a774a576a4a874a25470544072a562754274a5a254705486b284b2a562754274a5a564b654b254a254 box17149_14_gram15_run0_eq (run_from_eq row17149Orientation.signs 32 4 0x72407420428782b674a676a4b254867240727642704284324031431082a74287a27684b574a576a432744072a5628562764275427342403143103210a8b782a7428782b6a27674a5 box17149_14_gram15_run32_eq (box17149_14_gram15_run64_eq))

def box17149_14_gram15 : Tree 12 := .close 68 0x72407420428782b674a676a4b254867240727642704284324031431082a74287a27684b574a576a432744072a5628562764275427342403143103210a8b782a7428782b6a27674a576a4a874ba54b75486724072a562754240312140431082a774a576a4a874a25470544072a562754274a5a254705486b284b2a562754274a5a564b654b254a254
private theorem box17149_14_gram15_checked : box17149_14_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box17149_14_gram15_run (by decide +kernel)

private def box17149_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram14_right.bind (run row17149Orientation.signs 32 0x70424271403174212140713073104310428774a57154407275427342714251427042403121404310428774a5705484b24072a562754240314310321082a7a874a2547054407274a5a562a2547054429674a5a2959465a564))).map Grid.toRows)
private def box17149_14_gram16_run0 : Option (Grid 12) := box17149_14_gram16_run0Rows.map Grid.ofRows
private theorem box17149_14_gram16_run0_eq : (box17149_14_gram14_right.bind (run row17149Orientation.signs 32 0x70424271403174212140713073104310428774a57154407275427342714251427042403121404310428774a5705484b24072a562754240314310321082a7a874a2547054407274a5a562a2547054429674a5a2959465a564)) = box17149_14_gram16_run0 := by decide +kernel

private def box17149_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram16_run0.bind (run row17149Orientation.signs 12 0x70424271403174212140713073104310428774a571544072))).map Grid.toRows)
private def box17149_14_gram16_run32 : Option (Grid 12) := box17149_14_gram16_run32Rows.map Grid.ofRows
private theorem box17149_14_gram16_run32_eq : (box17149_14_gram16_run0.bind (run row17149Orientation.signs 12 0x70424271403174212140713073104310428774a571544072)) = box17149_14_gram16_run32 := by decide +kernel

private theorem box17149_14_gram16_run : box17149_14_gram14_right.bind (run row17149Orientation.signs 44 0x70424271403174212140713073104310428774a57154407275427342714251427042403121404310428774a5705484b24072a562754240314310321082a7a874a2547054407274a5a562a2547054429674a5a2959465a564) = box17149_14_gram16_run32 :=
  run_from_eq row17149Orientation.signs 32 12 0x70424271403174212140713073104310428774a57154407275427342714251427042403121404310428774a5705484b24072a562754240314310321082a7a874a2547054407274a5a562a2547054429674a5a2959465a564 box17149_14_gram16_run0_eq (box17149_14_gram16_run32_eq)

def box17149_14_gram16 : Tree 12 := .close 44 0x70424271403174212140713073104310428774a57154407275427342714251427042403121404310428774a5705484b24072a562754240314310321082a7a874a2547054407274a5a562a2547054429674a5a2959465a564
private theorem box17149_14_gram16_checked : box17149_14_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box17149_14_gram16_run (by decide +kernel)

def box17149_14_gram14 : Tree 12 := .split 4 0xa562a2969265a564 4 5 (40062803476447) box17149_14_gram15 box17149_14_gram16
private theorem box17149_14_gram14_checked : box17149_14_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box17149_14_gram14_run box17149_14_gram14_left_eq box17149_14_gram14_right_eq box17149_14_gram15_checked box17149_14_gram16_checked

def box17149_14_gram8 : Tree 12 := .split 0 0x0 5 6 (145226780024622) box17149_14_gram9 box17149_14_gram14
private theorem box17149_14_gram8_checked : box17149_14_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box17149_14_gram8_run box17149_14_gram8_left_eq box17149_14_gram8_right_eq box17149_14_gram9_checked box17149_14_gram14_checked

private theorem box17149_14_gram17_run : box17149_14_gram7_right.bind (run row17149Orientation.signs 0 0x0) = box17149_14_gram7_right :=
  run_from_zero row17149Orientation.signs 0 box17149_14_gram7_right

private def box17149_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram7_right 0 0 5 6 (145226780024622) false).map Grid.toRows)
private def box17149_14_gram17_left : Option (Grid 12) := box17149_14_gram17_leftRows.map Grid.ofRows
private theorem box17149_14_gram17_left_eq : splitChild? row17149Orientation.signs box17149_14_gram7_right 0 0 5 6 (145226780024622) false = box17149_14_gram17_left := by decide +kernel

private def box17149_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram7_right 0 0 5 6 (145226780024622) true).map Grid.toRows)
private def box17149_14_gram17_right : Option (Grid 12) := box17149_14_gram17_rightRows.map Grid.ofRows
private theorem box17149_14_gram17_right_eq : splitChild? row17149Orientation.signs box17149_14_gram7_right 0 0 5 6 (145226780024622) true = box17149_14_gram17_right := by decide +kernel

private def box17149_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram17_left.bind (run row17149Orientation.signs 2 0x32909265))).map Grid.toRows)
private def box17149_14_gram18_run0 : Option (Grid 12) := box17149_14_gram18_run0Rows.map Grid.ofRows
private theorem box17149_14_gram18_run0_eq : (box17149_14_gram17_left.bind (run row17149Orientation.signs 2 0x32909265)) = box17149_14_gram18_run0 := by decide +kernel

private theorem box17149_14_gram18_run : box17149_14_gram17_left.bind (run row17149Orientation.signs 2 0x32909265) = box17149_14_gram18_run0 :=
  box17149_14_gram18_run0_eq

private def box17149_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram18_run0 0 0 4 5 (62631685911921) false).map Grid.toRows)
private def box17149_14_gram18_left : Option (Grid 12) := box17149_14_gram18_leftRows.map Grid.ofRows
private theorem box17149_14_gram18_left_eq : splitChild? row17149Orientation.signs box17149_14_gram18_run0 0 0 4 5 (62631685911921) false = box17149_14_gram18_left := by decide +kernel

private def box17149_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram18_run0 0 0 4 5 (62631685911921) true).map Grid.toRows)
private def box17149_14_gram18_right : Option (Grid 12) := box17149_14_gram18_rightRows.map Grid.ofRows
private theorem box17149_14_gram18_right_eq : splitChild? row17149Orientation.signs box17149_14_gram18_run0 0 0 4 5 (62631685911921) true = box17149_14_gram18_right := by decide +kernel

private def box17149_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram18_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_14_gram19_run0 : Option (Grid 12) := box17149_14_gram19_run0Rows.map Grid.ofRows
private theorem box17149_14_gram19_run0_eq : (box17149_14_gram18_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_14_gram19_run0 := by decide +kernel

private theorem box17149_14_gram19_run : box17149_14_gram18_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_14_gram19_run0 :=
  box17149_14_gram19_run0_eq

private def box17149_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram19_run0 0 0 5 6 (135800902285578) false).map Grid.toRows)
private def box17149_14_gram19_left : Option (Grid 12) := box17149_14_gram19_leftRows.map Grid.ofRows
private theorem box17149_14_gram19_left_eq : splitChild? row17149Orientation.signs box17149_14_gram19_run0 0 0 5 6 (135800902285578) false = box17149_14_gram19_left := by decide +kernel

private def box17149_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram19_run0 0 0 5 6 (135800902285578) true).map Grid.toRows)
private def box17149_14_gram19_right : Option (Grid 12) := box17149_14_gram19_rightRows.map Grid.ofRows
private theorem box17149_14_gram19_right_eq : splitChild? row17149Orientation.signs box17149_14_gram19_run0 0 0 5 6 (135800902285578) true = box17149_14_gram19_right := by decide +kernel

private def box17149_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram19_left.bind (run row17149Orientation.signs 24 0x51a95076706576a491434072756273425142403194604310507674a576a44072a56274a57065a254a5625096a2959265))).map Grid.toRows)
private def box17149_14_gram20_run0 : Option (Grid 12) := box17149_14_gram20_run0Rows.map Grid.ofRows
private theorem box17149_14_gram20_run0_eq : (box17149_14_gram19_left.bind (run row17149Orientation.signs 24 0x51a95076706576a491434072756273425142403194604310507674a576a44072a56274a57065a254a5625096a2959265)) = box17149_14_gram20_run0 := by decide +kernel

private theorem box17149_14_gram20_run : box17149_14_gram19_left.bind (run row17149Orientation.signs 24 0x51a95076706576a491434072756273425142403194604310507674a576a44072a56274a57065a254a5625096a2959265) = box17149_14_gram20_run0 :=
  box17149_14_gram20_run0_eq

private def box17149_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram20_run0 0 0 4 5 (56989465303052) false).map Grid.toRows)
private def box17149_14_gram20_left : Option (Grid 12) := box17149_14_gram20_leftRows.map Grid.ofRows
private theorem box17149_14_gram20_left_eq : splitChild? row17149Orientation.signs box17149_14_gram20_run0 0 0 4 5 (56989465303052) false = box17149_14_gram20_left := by decide +kernel

private def box17149_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram20_run0 0 0 4 5 (56989465303052) true).map Grid.toRows)
private def box17149_14_gram20_right : Option (Grid 12) := box17149_14_gram20_rightRows.map Grid.ofRows
private theorem box17149_14_gram20_right_eq : splitChild? row17149Orientation.signs box17149_14_gram20_run0 0 0 4 5 (56989465303052) true = box17149_14_gram20_right := by decide +kernel

private def box17149_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram20_left.bind (run row17149Orientation.signs 29 0x4271214071307310428774a571544072754251427042827140312140431082a7429674a571a5a8759465a2654265a564a2547154403171304310))).map Grid.toRows)
private def box17149_14_gram21_run0 : Option (Grid 12) := box17149_14_gram21_run0Rows.map Grid.ofRows
private theorem box17149_14_gram21_run0_eq : (box17149_14_gram20_left.bind (run row17149Orientation.signs 29 0x4271214071307310428774a571544072754251427042827140312140431082a7429674a571a5a8759465a2654265a564a2547154403171304310)) = box17149_14_gram21_run0 := by decide +kernel

private theorem box17149_14_gram21_run : box17149_14_gram20_left.bind (run row17149Orientation.signs 29 0x4271214071307310428774a571544072754251427042827140312140431082a7429674a571a5a8759465a2654265a564a2547154403171304310) = box17149_14_gram21_run0 :=
  box17149_14_gram21_run0_eq

def box17149_14_gram21 : Tree 12 := .close 29 0x4271214071307310428774a571544072754251427042827140312140431082a7429674a571a5a8759465a2654265a564a2547154403171304310
private theorem box17149_14_gram21_checked : box17149_14_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box17149_14_gram21_run (by decide +kernel)

private def box17149_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram20_right.bind (run row17149Orientation.signs 32 0x428774a575627542843282713240214071304310428774a5706576a4327471544072756251428271403121407130431082a742a6507674a571a5a295a265706576a4a874a56484b24072a562514240317130431051a94296509674a5a29594654265a56491436052734240314310))).map Grid.toRows)
private def box17149_14_gram22_run0 : Option (Grid 12) := box17149_14_gram22_run0Rows.map Grid.ofRows
private theorem box17149_14_gram22_run0_eq : (box17149_14_gram20_right.bind (run row17149Orientation.signs 32 0x428774a575627542843282713240214071304310428774a5706576a4327471544072756251428271403121407130431082a742a6507674a571a5a295a265706576a4a874a56484b24072a562514240317130431051a94296509674a5a29594654265a56491436052734240314310)) = box17149_14_gram22_run0 := by decide +kernel

private def box17149_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram22_run0.bind (run row17149Orientation.signs 23 0x428774a575627542843282713240214071304310428774a5706576a4327471544072756251428271403121407130))).map Grid.toRows)
private def box17149_14_gram22_run32 : Option (Grid 12) := box17149_14_gram22_run32Rows.map Grid.ofRows
private theorem box17149_14_gram22_run32_eq : (box17149_14_gram22_run0.bind (run row17149Orientation.signs 23 0x428774a575627542843282713240214071304310428774a5706576a4327471544072756251428271403121407130)) = box17149_14_gram22_run32 := by decide +kernel

private theorem box17149_14_gram22_run : box17149_14_gram20_right.bind (run row17149Orientation.signs 55 0x428774a575627542843282713240214071304310428774a5706576a4327471544072756251428271403121407130431082a742a6507674a571a5a295a265706576a4a874a56484b24072a562514240317130431051a94296509674a5a29594654265a56491436052734240314310) = box17149_14_gram22_run32 :=
  run_from_eq row17149Orientation.signs 32 23 0x428774a575627542843282713240214071304310428774a5706576a4327471544072756251428271403121407130431082a742a6507674a571a5a295a265706576a4a874a56484b24072a562514240317130431051a94296509674a5a29594654265a56491436052734240314310 box17149_14_gram22_run0_eq (box17149_14_gram22_run32_eq)

def box17149_14_gram22 : Tree 12 := .close 55 0x428774a575627542843282713240214071304310428774a5706576a4327471544072756251428271403121407130431082a742a6507674a571a5a295a265706576a4a874a56484b24072a562514240317130431051a94296509674a5a29594654265a56491436052734240314310
private theorem box17149_14_gram22_checked : box17149_14_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box17149_14_gram22_run (by decide +kernel)

def box17149_14_gram20 : Tree 12 := .split 24 0x51a95076706576a491434072756273425142403194604310507674a576a44072a56274a57065a254a5625096a2959265 4 5 (56989465303052) box17149_14_gram21 box17149_14_gram22
private theorem box17149_14_gram20_checked : box17149_14_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box17149_14_gram20_run box17149_14_gram20_left_eq box17149_14_gram20_right_eq box17149_14_gram21_checked box17149_14_gram22_checked

private def box17149_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram19_right.bind (run row17149Orientation.signs 32 0x4271742121407130731074a57154407275427342714251427042403121404310428774a54072756282a7706576a4a874402174a584b2a5624296a29594659265a564))).map Grid.toRows)
private def box17149_14_gram23_run0 : Option (Grid 12) := box17149_14_gram23_run0Rows.map Grid.ofRows
private theorem box17149_14_gram23_run0_eq : (box17149_14_gram19_right.bind (run row17149Orientation.signs 32 0x4271742121407130731074a57154407275427342714251427042403121404310428774a54072756282a7706576a4a874402174a584b2a5624296a29594659265a564)) = box17149_14_gram23_run0 := by decide +kernel

private def box17149_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram23_run0.bind (run row17149Orientation.signs 1 0x4271))).map Grid.toRows)
private def box17149_14_gram23_run32 : Option (Grid 12) := box17149_14_gram23_run32Rows.map Grid.ofRows
private theorem box17149_14_gram23_run32_eq : (box17149_14_gram23_run0.bind (run row17149Orientation.signs 1 0x4271)) = box17149_14_gram23_run32 := by decide +kernel

private theorem box17149_14_gram23_run : box17149_14_gram19_right.bind (run row17149Orientation.signs 33 0x4271742121407130731074a57154407275427342714251427042403121404310428774a54072756282a7706576a4a874402174a584b2a5624296a29594659265a564) = box17149_14_gram23_run32 :=
  run_from_eq row17149Orientation.signs 32 1 0x4271742121407130731074a57154407275427342714251427042403121404310428774a54072756282a7706576a4a874402174a584b2a5624296a29594659265a564 box17149_14_gram23_run0_eq (box17149_14_gram23_run32_eq)

def box17149_14_gram23 : Tree 12 := .close 33 0x4271742121407130731074a57154407275427342714251427042403121404310428774a54072756282a7706576a4a874402174a584b2a5624296a29594659265a564
private theorem box17149_14_gram23_checked : box17149_14_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box17149_14_gram23_run (by decide +kernel)

def box17149_14_gram19 : Tree 12 := .split 1 0xa564 5 6 (135800902285578) box17149_14_gram20 box17149_14_gram23
private theorem box17149_14_gram19_checked : box17149_14_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box17149_14_gram19_run box17149_14_gram19_left_eq box17149_14_gram19_right_eq box17149_14_gram20_checked box17149_14_gram23_checked

private def box17149_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram18_right.bind (run row17149Orientation.signs 32 0x5096507676a4a874407260524031431051a9507674a5756276a491434072a56240319460431074a5a2544072a56275624031431074a576a471a4a2544072a56275624021214074a5706576a4a2544072a56274a57065a254a562a29576a4a5645142))).map Grid.toRows)
private def box17149_14_gram24_run0 : Option (Grid 12) := box17149_14_gram24_run0Rows.map Grid.ofRows
private theorem box17149_14_gram24_run0_eq : (box17149_14_gram18_right.bind (run row17149Orientation.signs 32 0x5096507676a4a874407260524031431051a9507674a5756276a491434072a56240319460431074a5a2544072a56275624031431074a576a471a4a2544072a56275624021214074a5706576a4a2544072a56274a57065a254a562a29576a4a5645142)) = box17149_14_gram24_run0 := by decide +kernel

private def box17149_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram24_run0.bind (run row17149Orientation.signs 17 0x5096507676a4a874407260524031431051a9507674a5756276a491434072a5624031))).map Grid.toRows)
private def box17149_14_gram24_run32 : Option (Grid 12) := box17149_14_gram24_run32Rows.map Grid.ofRows
private theorem box17149_14_gram24_run32_eq : (box17149_14_gram24_run0.bind (run row17149Orientation.signs 17 0x5096507676a4a874407260524031431051a9507674a5756276a491434072a5624031)) = box17149_14_gram24_run32 := by decide +kernel

private theorem box17149_14_gram24_run : box17149_14_gram18_right.bind (run row17149Orientation.signs 49 0x5096507676a4a874407260524031431051a9507674a5756276a491434072a56240319460431074a5a2544072a56275624031431074a576a471a4a2544072a56275624021214074a5706576a4a2544072a56274a57065a254a562a29576a4a5645142) = box17149_14_gram24_run32 :=
  run_from_eq row17149Orientation.signs 32 17 0x5096507676a4a874407260524031431051a9507674a5756276a491434072a56240319460431074a5a2544072a56275624031431074a576a471a4a2544072a56275624021214074a5706576a4a2544072a56274a57065a254a562a29576a4a5645142 box17149_14_gram24_run0_eq (box17149_14_gram24_run32_eq)

private def box17149_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram24_run32 0 0 5 6 (135800902285578) false).map Grid.toRows)
private def box17149_14_gram24_left : Option (Grid 12) := box17149_14_gram24_leftRows.map Grid.ofRows
private theorem box17149_14_gram24_left_eq : splitChild? row17149Orientation.signs box17149_14_gram24_run32 0 0 5 6 (135800902285578) false = box17149_14_gram24_left := by decide +kernel

private def box17149_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram24_run32 0 0 5 6 (135800902285578) true).map Grid.toRows)
private def box17149_14_gram24_right : Option (Grid 12) := box17149_14_gram24_rightRows.map Grid.ofRows
private theorem box17149_14_gram24_right_eq : splitChild? row17149Orientation.signs box17149_14_gram24_run32 0 0 5 6 (135800902285578) true = box17149_14_gram24_right := by decide +kernel

private def box17149_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram24_left.bind (run row17149Orientation.signs 32 0x72407420428774a676a44072764270428432827140313240214071304310428774a570653274715440727562514284328271403121407130431042875096507674a5706576a43274715484b24072a562605251428271403121407130431082a742965096507674a5a2959465926570657154a56275627652734240314310))).map Grid.toRows)
private def box17149_14_gram25_run0 : Option (Grid 12) := box17149_14_gram25_run0Rows.map Grid.ofRows
private theorem box17149_14_gram25_run0_eq : (box17149_14_gram24_left.bind (run row17149Orientation.signs 32 0x72407420428774a676a44072764270428432827140313240214071304310428774a570653274715440727562514284328271403121407130431042875096507674a5706576a43274715484b24072a562605251428271403121407130431082a742965096507674a5a2959465926570657154a56275627652734240314310)) = box17149_14_gram25_run0 := by decide +kernel

private def box17149_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram25_run0.bind (run row17149Orientation.signs 31 0x72407420428774a676a44072764270428432827140313240214071304310428774a570653274715440727562514284328271403121407130431042875096))).map Grid.toRows)
private def box17149_14_gram25_run32 : Option (Grid 12) := box17149_14_gram25_run32Rows.map Grid.ofRows
private theorem box17149_14_gram25_run32_eq : (box17149_14_gram25_run0.bind (run row17149Orientation.signs 31 0x72407420428774a676a44072764270428432827140313240214071304310428774a570653274715440727562514284328271403121407130431042875096)) = box17149_14_gram25_run32 := by decide +kernel

private theorem box17149_14_gram25_run : box17149_14_gram24_left.bind (run row17149Orientation.signs 63 0x72407420428774a676a44072764270428432827140313240214071304310428774a570653274715440727562514284328271403121407130431042875096507674a5706576a43274715484b24072a562605251428271403121407130431082a742965096507674a5a2959465926570657154a56275627652734240314310) = box17149_14_gram25_run32 :=
  run_from_eq row17149Orientation.signs 32 31 0x72407420428774a676a44072764270428432827140313240214071304310428774a570653274715440727562514284328271403121407130431042875096507674a5706576a43274715484b24072a562605251428271403121407130431082a742965096507674a5a2959465926570657154a56275627652734240314310 box17149_14_gram25_run0_eq (box17149_14_gram25_run32_eq)

def box17149_14_gram25 : Tree 12 := .close 63 0x72407420428774a676a44072764270428432827140313240214071304310428774a570653274715440727562514284328271403121407130431042875096507674a5706576a43274715484b24072a562605251428271403121407130431082a742965096507674a5a2959465926570657154a56275627652734240314310
private theorem box17149_14_gram25_checked : box17149_14_gram25.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box17149_14_gram25_run (by decide +kernel)

private def box17149_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram24_right.bind (run row17149Orientation.signs 16 0x428774a584b2a562756282712140712082a7429676a571a59465a2659265a564))).map Grid.toRows)
private def box17149_14_gram26_run0 : Option (Grid 12) := box17149_14_gram26_run0Rows.map Grid.ofRows
private theorem box17149_14_gram26_run0_eq : (box17149_14_gram24_right.bind (run row17149Orientation.signs 16 0x428774a584b2a562756282712140712082a7429676a571a59465a2659265a564)) = box17149_14_gram26_run0 := by decide +kernel

private theorem box17149_14_gram26_run : box17149_14_gram24_right.bind (run row17149Orientation.signs 16 0x428774a584b2a562756282712140712082a7429676a571a59465a2659265a564) = box17149_14_gram26_run0 :=
  box17149_14_gram26_run0_eq

def box17149_14_gram26 : Tree 12 := .close 16 0x428774a584b2a562756282712140712082a7429676a571a59465a2659265a564
private theorem box17149_14_gram26_checked : box17149_14_gram26.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box17149_14_gram26_run (by decide +kernel)

def box17149_14_gram24 : Tree 12 := .split 49 0x5096507676a4a874407260524031431051a9507674a5756276a491434072a56240319460431074a5a2544072a56275624031431074a576a471a4a2544072a56275624021214074a5706576a4a2544072a56274a57065a254a562a29576a4a5645142 5 6 (135800902285578) box17149_14_gram25 box17149_14_gram26
private theorem box17149_14_gram24_checked : box17149_14_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box17149_14_gram24_run box17149_14_gram24_left_eq box17149_14_gram24_right_eq box17149_14_gram25_checked box17149_14_gram26_checked

def box17149_14_gram18 : Tree 12 := .split 2 0x32909265 4 5 (62631685911921) box17149_14_gram19 box17149_14_gram24
private theorem box17149_14_gram18_checked : box17149_14_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box17149_14_gram18_run box17149_14_gram18_left_eq box17149_14_gram18_right_eq box17149_14_gram19_checked box17149_14_gram24_checked

private def box17149_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram17_right.bind (run row17149Orientation.signs 32 0x427174212140713074a571544072756276427342514270424031214043104287705440724031431082a774a571b4a874506470544072a56274a5a2643254705484b2a5625042429674a5a29594659265a564))).map Grid.toRows)
private def box17149_14_gram27_run0 : Option (Grid 12) := box17149_14_gram27_run0Rows.map Grid.ofRows
private theorem box17149_14_gram27_run0_eq : (box17149_14_gram17_right.bind (run row17149Orientation.signs 32 0x427174212140713074a571544072756276427342514270424031214043104287705440724031431082a774a571b4a874506470544072a56274a5a2643254705484b2a5625042429674a5a29594659265a564)) = box17149_14_gram27_run0 := by decide +kernel

private def box17149_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram27_run0.bind (run row17149Orientation.signs 9 0x427174212140713074a57154407275627642))).map Grid.toRows)
private def box17149_14_gram27_run32 : Option (Grid 12) := box17149_14_gram27_run32Rows.map Grid.ofRows
private theorem box17149_14_gram27_run32_eq : (box17149_14_gram27_run0.bind (run row17149Orientation.signs 9 0x427174212140713074a57154407275627642)) = box17149_14_gram27_run32 := by decide +kernel

private theorem box17149_14_gram27_run : box17149_14_gram17_right.bind (run row17149Orientation.signs 41 0x427174212140713074a571544072756276427342514270424031214043104287705440724031431082a774a571b4a874506470544072a56274a5a2643254705484b2a5625042429674a5a29594659265a564) = box17149_14_gram27_run32 :=
  run_from_eq row17149Orientation.signs 32 9 0x427174212140713074a571544072756276427342514270424031214043104287705440724031431082a774a571b4a874506470544072a56274a5a2643254705484b2a5625042429674a5a29594659265a564 box17149_14_gram27_run0_eq (box17149_14_gram27_run32_eq)

def box17149_14_gram27 : Tree 12 := .close 41 0x427174212140713074a571544072756276427342514270424031214043104287705440724031431082a774a571b4a874506470544072a56274a5a2643254705484b2a5625042429674a5a29594659265a564
private theorem box17149_14_gram27_checked : box17149_14_gram27.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_14_gram27_run (by decide +kernel)

def box17149_14_gram17 : Tree 12 := .split 0 0x0 5 6 (145226780024622) box17149_14_gram18 box17149_14_gram27
private theorem box17149_14_gram17_checked : box17149_14_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box17149_14_gram17_run box17149_14_gram17_left_eq box17149_14_gram17_right_eq box17149_14_gram18_checked box17149_14_gram27_checked

def box17149_14_gram7 : Tree 12 := .split 1 0x5096 4 5 (51347244694184) box17149_14_gram8 box17149_14_gram17
private theorem box17149_14_gram7_checked : box17149_14_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box17149_14_gram7_run box17149_14_gram7_left_eq box17149_14_gram7_right_eq box17149_14_gram8_checked box17149_14_gram17_checked

private theorem box17149_14_gram28_run : box17149_14_gram6_right.bind (run row17149Orientation.signs 0 0x0) = box17149_14_gram6_right :=
  run_from_zero row17149Orientation.signs 0 box17149_14_gram6_right

private def box17149_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram6_right 0 0 5 6 (182930290980797) false).map Grid.toRows)
private def box17149_14_gram28_left : Option (Grid 12) := box17149_14_gram28_leftRows.map Grid.ofRows
private theorem box17149_14_gram28_left_eq : splitChild? row17149Orientation.signs box17149_14_gram6_right 0 0 5 6 (182930290980797) false = box17149_14_gram28_left := by decide +kernel

private def box17149_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram6_right 0 0 5 6 (182930290980797) true).map Grid.toRows)
private def box17149_14_gram28_right : Option (Grid 12) := box17149_14_gram28_rightRows.map Grid.ofRows
private theorem box17149_14_gram28_right_eq : splitChild? row17149Orientation.signs box17149_14_gram6_right 0 0 5 6 (182930290980797) true = box17149_14_gram28_right := by decide +kernel

private def box17149_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram28_left.bind (run row17149Orientation.signs 29 0x5264428774a5a56282a754b6a874a264b65484b254b6429674a59465a564b654a254a56254b6a294a564b654946254b6b295b96594659265b654))).map Grid.toRows)
private def box17149_14_gram29_run0 : Option (Grid 12) := box17149_14_gram29_run0Rows.map Grid.ofRows
private theorem box17149_14_gram29_run0_eq : (box17149_14_gram28_left.bind (run row17149Orientation.signs 29 0x5264428774a5a56282a754b6a874a264b65484b254b6429674a59465a564b654a254a56254b6a294a564b654946254b6b295b96594659265b654)) = box17149_14_gram29_run0 := by decide +kernel

private theorem box17149_14_gram29_run : box17149_14_gram28_left.bind (run row17149Orientation.signs 29 0x5264428774a5a56282a754b6a874a264b65484b254b6429674a59465a564b654a254a56254b6a294a564b654946254b6b295b96594659265b654) = box17149_14_gram29_run0 :=
  box17149_14_gram29_run0_eq

def box17149_14_gram29 : Tree 12 := .close 29 0x5264428774a5a56282a754b6a874a264b65484b254b6429674a59465a564b654a254a56254b6a294a564b654946254b6b295b96594659265b654
private theorem box17149_14_gram29_checked : box17149_14_gram29.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box17149_14_gram29_run (by decide +kernel)

private def box17149_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram28_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_14_gram30_run0 : Option (Grid 12) := box17149_14_gram30_run0Rows.map Grid.ofRows
private theorem box17149_14_gram30_run0_eq : (box17149_14_gram28_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_14_gram30_run0 := by decide +kernel

private theorem box17149_14_gram30_run : box17149_14_gram28_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_14_gram30_run0 :=
  box17149_14_gram30_run0_eq

def box17149_14_gram30 : Tree 12 := .close 1 0x6054
private theorem box17149_14_gram30_checked : box17149_14_gram30.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box17149_14_gram30_run (by decide +kernel)

def box17149_14_gram28 : Tree 12 := .split 0 0x0 5 6 (182930290980797) box17149_14_gram29 box17149_14_gram30
private theorem box17149_14_gram28_checked : box17149_14_gram28.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box17149_14_gram28_run box17149_14_gram28_left_eq box17149_14_gram28_right_eq box17149_14_gram29_checked box17149_14_gram30_checked

def box17149_14_gram6 : Tree 12 := .split 0 0x0 5 6 (164078535502710) box17149_14_gram7 box17149_14_gram28
private theorem box17149_14_gram6_checked : box17149_14_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_14_gram6_run box17149_14_gram6_left_eq box17149_14_gram6_right_eq box17149_14_gram7_checked box17149_14_gram28_checked

private def box17149_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram5_right.bind (run row17149Orientation.signs 4 0x9254654251425042))).map Grid.toRows)
private def box17149_14_gram31_run0 : Option (Grid 12) := box17149_14_gram31_run0Rows.map Grid.ofRows
private theorem box17149_14_gram31_run0_eq : (box17149_14_gram5_right.bind (run row17149Orientation.signs 4 0x9254654251425042)) = box17149_14_gram31_run0 := by decide +kernel

private theorem box17149_14_gram31_run : box17149_14_gram5_right.bind (run row17149Orientation.signs 4 0x9254654251425042) = box17149_14_gram31_run0 :=
  box17149_14_gram31_run0_eq

private def box17149_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram31_run0 0 0 4 5 (96485009565133) false).map Grid.toRows)
private def box17149_14_gram31_left : Option (Grid 12) := box17149_14_gram31_leftRows.map Grid.ofRows
private theorem box17149_14_gram31_left_eq : splitChild? row17149Orientation.signs box17149_14_gram31_run0 0 0 4 5 (96485009565133) false = box17149_14_gram31_left := by decide +kernel

private def box17149_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_14_gram31_run0 0 0 4 5 (96485009565133) true).map Grid.toRows)
private def box17149_14_gram31_right : Option (Grid 12) := box17149_14_gram31_rightRows.map Grid.ofRows
private theorem box17149_14_gram31_right_eq : splitChild? row17149Orientation.signs box17149_14_gram31_run0 0 0 4 5 (96485009565133) true = box17149_14_gram31_right := by decide +kernel

private def box17149_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram31_left.bind (run row17149Orientation.signs 32 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a574a5946565a432745064a072a562605273424031431040a674a5a29565a43294a96450649254a072a5626052403191a09460431040a6a295946565a4506492549143a072a5626052403194607120431040a6a29565a4a094506492547054a0724072a562605240319460431074a5a29565a45064925470544072a5624021946021405096409674a5946565a4a294506470544072a562409674a59465926571b465a45064b75470544072a562509674a565a47054a562509674a5a29565a4a564))).map Grid.toRows)
private def box17149_14_gram32_run0 : Option (Grid 12) := box17149_14_gram32_run0Rows.map Grid.ofRows
private theorem box17149_14_gram32_run0_eq : (box17149_14_gram31_left.bind (run row17149Orientation.signs 32 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a574a5946565a432745064a072a562605273424031431040a674a5a29565a43294a96450649254a072a5626052403191a09460431040a6a295946565a4506492549143a072a5626052403194607120431040a6a29565a4a094506492547054a0724072a562605240319460431074a5a29565a45064925470544072a5624021946021405096409674a5946565a4a294506470544072a562409674a59465926571b465a45064b75470544072a562509674a565a47054a562509674a5a29565a4a564)) = box17149_14_gram32_run0 := by decide +kernel

private def box17149_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram32_run0.bind (run row17149Orientation.signs 32 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a574a5946565a432745064a072a562605273424031431040a674a5a29565a43294a96450649254a072a5626052403191a09460431040a6a295946565a4506492549143a072a5626052403194607120431040a6a29565a4a094506492547054a0724072a562605240319460431074a5a29565a45064925470544072a56240219460))).map Grid.toRows)
private def box17149_14_gram32_run32 : Option (Grid 12) := box17149_14_gram32_run32Rows.map Grid.ofRows
private theorem box17149_14_gram32_run32_eq : (box17149_14_gram32_run0.bind (run row17149Orientation.signs 32 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a574a5946565a432745064a072a562605273424031431040a674a5a29565a43294a96450649254a072a5626052403191a09460431040a6a295946565a4506492549143a072a5626052403194607120431040a6a29565a4a094506492547054a0724072a562605240319460431074a5a29565a45064925470544072a56240219460)) = box17149_14_gram32_run32 := by decide +kernel

private def box17149_14_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram32_run32.bind (run row17149Orientation.signs 32 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a574a5946565a432745064a072a562605273424031431040a674a5a29565a43294a96450649254a072a5626052403191a09460431040a6a295946565a450649254))).map Grid.toRows)
private def box17149_14_gram32_run64 : Option (Grid 12) := box17149_14_gram32_run64Rows.map Grid.ofRows
private theorem box17149_14_gram32_run64_eq : (box17149_14_gram32_run32.bind (run row17149Orientation.signs 32 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a574a5946565a432745064a072a562605273424031431040a674a5a29565a43294a96450649254a072a5626052403191a09460431040a6a295946565a450649254)) = box17149_14_gram32_run64 := by decide +kernel

private def box17149_14_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram32_run64.bind (run row17149Orientation.signs 32 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a5))).map Grid.toRows)
private def box17149_14_gram32_run96 : Option (Grid 12) := box17149_14_gram32_run96Rows.map Grid.ofRows
private theorem box17149_14_gram32_run96_eq : (box17149_14_gram32_run64.bind (run row17149Orientation.signs 32 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a5)) = box17149_14_gram32_run96 := by decide +kernel

private def box17149_14_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram32_run96.bind (run row17149Orientation.signs 19 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052))).map Grid.toRows)
private def box17149_14_gram32_run128 : Option (Grid 12) := box17149_14_gram32_run128Rows.map Grid.ofRows
private theorem box17149_14_gram32_run128_eq : (box17149_14_gram32_run96.bind (run row17149Orientation.signs 19 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052)) = box17149_14_gram32_run128 := by decide +kernel

private theorem box17149_14_gram32_run : box17149_14_gram31_left.bind (run row17149Orientation.signs 147 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a574a5946565a432745064a072a562605273424031431040a674a5a29565a43294a96450649254a072a5626052403191a09460431040a6a295946565a4506492549143a072a5626052403194607120431040a6a29565a4a094506492547054a0724072a562605240319460431074a5a29565a45064925470544072a5624021946021405096409674a5946565a4a294506470544072a562409674a59465926571b465a45064b75470544072a562509674a565a47054a562509674a5a29565a4a564) = box17149_14_gram32_run128 :=
  run_from_eq row17149Orientation.signs 32 115 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a574a5946565a432745064a072a562605273424031431040a674a5a29565a43294a96450649254a072a5626052403191a09460431040a6a295946565a4506492549143a072a5626052403194607120431040a6a29565a4a094506492547054a0724072a562605240319460431074a5a29565a45064925470544072a5624021946021405096409674a5946565a4a294506470544072a562409674a59465926571b465a45064b75470544072a562509674a565a47054a562509674a5a29565a4a564 box17149_14_gram32_run0_eq (run_from_eq row17149Orientation.signs 32 83 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a574a5946565a432745064a072a562605273424031431040a674a5a29565a43294a96450649254a072a5626052403191a09460431040a6a295946565a4506492549143a072a5626052403194607120431040a6a29565a4a094506492547054a0724072a562605240319460431074a5a29565a45064925470544072a56240219460 box17149_14_gram32_run32_eq (run_from_eq row17149Orientation.signs 32 51 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a574a5946565a432745064a072a562605273424031431040a674a5a29565a43294a96450649254a072a5626052403191a09460431040a6a295946565a450649254 box17149_14_gram32_run64_eq (run_from_eq row17149Orientation.signs 32 19 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a5 box17149_14_gram32_run96_eq (box17149_14_gram32_run128_eq))))

def box17149_14_gram32 : Tree 12 := .close 147 0xa57151a071307310a097509697a571a565a4a094a964a164615497439043a562615290526052703151a09460713073104310a09740a6509697a571a5a295a094a964a16450649254615470549743a562615260527342403194605140431051a940a6509697a574a5946565a432745064a072a562605273424031431040a674a5a29565a43294a96450649254a072a5626052403191a09460431040a6a295946565a4506492549143a072a5626052403194607120431040a6a29565a4a094506492547054a0724072a562605240319460431074a5a29565a45064925470544072a5624021946021405096409674a5946565a4a294506470544072a562409674a59465926571b465a45064b75470544072a562509674a565a47054a562509674a5a29565a4a564
private theorem box17149_14_gram32_checked : box17149_14_gram32.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box17149_14_gram32_run (by decide +kernel)

private def box17149_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_14_gram31_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_14_gram33_run0 : Option (Grid 12) := box17149_14_gram33_run0Rows.map Grid.ofRows
private theorem box17149_14_gram33_run0_eq : (box17149_14_gram31_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_14_gram33_run0 := by decide +kernel

private theorem box17149_14_gram33_run : box17149_14_gram31_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_14_gram33_run0 :=
  box17149_14_gram33_run0_eq

def box17149_14_gram33 : Tree 12 := .close 1 0x6054
private theorem box17149_14_gram33_checked : box17149_14_gram33.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box17149_14_gram33_run (by decide +kernel)

def box17149_14_gram31 : Tree 12 := .split 4 0x9254654251425042 4 5 (96485009565133) box17149_14_gram32 box17149_14_gram33
private theorem box17149_14_gram31_checked : box17149_14_gram31.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_14_gram31_run box17149_14_gram31_left_eq box17149_14_gram31_right_eq box17149_14_gram32_checked box17149_14_gram33_checked

def box17149_14_gram5 : Tree 12 := .split 0 0x0 4 5 (73916127129659) box17149_14_gram6 box17149_14_gram31
theorem box17149_14_gram5_checked : box17149_14_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_14_gram5_run box17149_14_gram5_left_eq box17149_14_gram5_right_eq box17149_14_gram6_checked box17149_14_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
