module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box15.Bounds

/-! # Gram checks for row 17149 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17149_15_gram5_run : box17149_15_gram1_right.bind (run row17149Orientation.signs 0 0x0) = box17149_15_gram1_right :=
  run_from_zero row17149Orientation.signs 0 box17149_15_gram1_right

private def box17149_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram1_right 0 0 4 5 (74442475305144) false).map Grid.toRows)
private def box17149_15_gram5_left : Option (Grid 12) := box17149_15_gram5_leftRows.map Grid.ofRows
private theorem box17149_15_gram5_left_eq : splitChild? row17149Orientation.signs box17149_15_gram1_right 0 0 4 5 (74442475305144) false = box17149_15_gram5_left := by decide +kernel

private def box17149_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram1_right 0 0 4 5 (74442475305144) true).map Grid.toRows)
private def box17149_15_gram5_right : Option (Grid 12) := box17149_15_gram5_rightRows.map Grid.ofRows
private theorem box17149_15_gram5_right_eq : splitChild? row17149Orientation.signs box17149_15_gram1_right 0 0 4 5 (74442475305144) true = box17149_15_gram5_right := by decide +kernel

private theorem box17149_15_gram6_run : box17149_15_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_15_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_15_gram5_left

private def box17149_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram5_left 0 0 5 6 (164178800243236) false).map Grid.toRows)
private def box17149_15_gram6_left : Option (Grid 12) := box17149_15_gram6_leftRows.map Grid.ofRows
private theorem box17149_15_gram6_left_eq : splitChild? row17149Orientation.signs box17149_15_gram5_left 0 0 5 6 (164178800243236) false = box17149_15_gram6_left := by decide +kernel

private def box17149_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram5_left 0 0 5 6 (164178800243236) true).map Grid.toRows)
private def box17149_15_gram6_right : Option (Grid 12) := box17149_15_gram6_rightRows.map Grid.ofRows
private theorem box17149_15_gram6_right_eq : splitChild? row17149Orientation.signs box17149_15_gram5_left 0 0 5 6 (164178800243236) true = box17149_15_gram6_right := by decide +kernel

private def box17149_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram6_left.bind (run row17149Orientation.signs 1 0x5096))).map Grid.toRows)
private def box17149_15_gram7_run0 : Option (Grid 12) := box17149_15_gram7_run0Rows.map Grid.ofRows
private theorem box17149_15_gram7_run0_eq : (box17149_15_gram6_left.bind (run row17149Orientation.signs 1 0x5096)) = box17149_15_gram7_run0 := by decide +kernel

private theorem box17149_15_gram7_run : box17149_15_gram6_left.bind (run row17149Orientation.signs 1 0x5096) = box17149_15_gram7_run0 :=
  box17149_15_gram7_run0_eq

private def box17149_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram7_run0 0 0 4 5 (52159423629373) false).map Grid.toRows)
private def box17149_15_gram7_left : Option (Grid 12) := box17149_15_gram7_leftRows.map Grid.ofRows
private theorem box17149_15_gram7_left_eq : splitChild? row17149Orientation.signs box17149_15_gram7_run0 0 0 4 5 (52159423629373) false = box17149_15_gram7_left := by decide +kernel

private def box17149_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram7_run0 0 0 4 5 (52159423629373) true).map Grid.toRows)
private def box17149_15_gram7_right : Option (Grid 12) := box17149_15_gram7_rightRows.map Grid.ofRows
private theorem box17149_15_gram7_right_eq : splitChild? row17149Orientation.signs box17149_15_gram7_run0 0 0 4 5 (52159423629373) true = box17149_15_gram7_right := by decide +kernel

private theorem box17149_15_gram8_run : box17149_15_gram7_left.bind (run row17149Orientation.signs 0 0x0) = box17149_15_gram7_left :=
  run_from_zero row17149Orientation.signs 0 box17149_15_gram7_left

private def box17149_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram7_left 0 0 5 6 (145862244755083) false).map Grid.toRows)
private def box17149_15_gram8_left : Option (Grid 12) := box17149_15_gram8_leftRows.map Grid.ofRows
private theorem box17149_15_gram8_left_eq : splitChild? row17149Orientation.signs box17149_15_gram7_left 0 0 5 6 (145862244755083) false = box17149_15_gram8_left := by decide +kernel

private def box17149_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram7_left 0 0 5 6 (145862244755083) true).map Grid.toRows)
private def box17149_15_gram8_right : Option (Grid 12) := box17149_15_gram8_rightRows.map Grid.ofRows
private theorem box17149_15_gram8_right_eq : splitChild? row17149Orientation.signs box17149_15_gram7_left 0 0 5 6 (145862244755083) true = box17149_15_gram8_right := by decide +kernel

private def box17149_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram8_left.bind (run row17149Orientation.signs 9 0x74a676a4a56274a6a2965096926550627652))).map Grid.toRows)
private def box17149_15_gram9_run0 : Option (Grid 12) := box17149_15_gram9_run0Rows.map Grid.ofRows
private theorem box17149_15_gram9_run0_eq : (box17149_15_gram8_left.bind (run row17149Orientation.signs 9 0x74a676a4a56274a6a2965096926550627652)) = box17149_15_gram9_run0 := by decide +kernel

private theorem box17149_15_gram9_run : box17149_15_gram8_left.bind (run row17149Orientation.signs 9 0x74a676a4a56274a6a2965096926550627652) = box17149_15_gram9_run0 :=
  box17149_15_gram9_run0_eq

private def box17149_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram9_run0 0 0 4 5 (41017897791487) false).map Grid.toRows)
private def box17149_15_gram9_left : Option (Grid 12) := box17149_15_gram9_leftRows.map Grid.ofRows
private theorem box17149_15_gram9_left_eq : splitChild? row17149Orientation.signs box17149_15_gram9_run0 0 0 4 5 (41017897791487) false = box17149_15_gram9_left := by decide +kernel

private def box17149_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram9_run0 0 0 4 5 (41017897791487) true).map Grid.toRows)
private def box17149_15_gram9_right : Option (Grid 12) := box17149_15_gram9_rightRows.map Grid.ofRows
private theorem box17149_15_gram9_right_eq : splitChild? row17149Orientation.signs box17149_15_gram9_run0 0 0 4 5 (41017897791487) true = box17149_15_gram9_right := by decide +kernel

private def box17149_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram9_left.bind (run row17149Orientation.signs 32 0x72407420428774a676a4765484b240727562754270424031431082a774a642a6a27676a47654b25470544072756240314310a8b774a642a6a27676a4ba54b7547654407275424021214076a574a5a2954265706576a4a564))).map Grid.toRows)
private def box17149_15_gram10_run0 : Option (Grid 12) := box17149_15_gram10_run0Rows.map Grid.ofRows
private theorem box17149_15_gram10_run0_eq : (box17149_15_gram9_left.bind (run row17149Orientation.signs 32 0x72407420428774a676a4765484b240727562754270424031431082a774a642a6a27676a47654b25470544072756240314310a8b774a642a6a27676a4ba54b7547654407275424021214076a574a5a2954265706576a4a564)) = box17149_15_gram10_run0 := by decide +kernel

private def box17149_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram10_run0.bind (run row17149Orientation.signs 12 0x72407420428774a676a4765484b240727562754270424031))).map Grid.toRows)
private def box17149_15_gram10_run32 : Option (Grid 12) := box17149_15_gram10_run32Rows.map Grid.ofRows
private theorem box17149_15_gram10_run32_eq : (box17149_15_gram10_run0.bind (run row17149Orientation.signs 12 0x72407420428774a676a4765484b240727562754270424031)) = box17149_15_gram10_run32 := by decide +kernel

private theorem box17149_15_gram10_run : box17149_15_gram9_left.bind (run row17149Orientation.signs 44 0x72407420428774a676a4765484b240727562754270424031431082a774a642a6a27676a47654b25470544072756240314310a8b774a642a6a27676a4ba54b7547654407275424021214076a574a5a2954265706576a4a564) = box17149_15_gram10_run32 :=
  run_from_eq row17149Orientation.signs 32 12 0x72407420428774a676a4765484b240727562754270424031431082a774a642a6a27676a47654b25470544072756240314310a8b774a642a6a27676a4ba54b7547654407275424021214076a574a5a2954265706576a4a564 box17149_15_gram10_run0_eq (box17149_15_gram10_run32_eq)

def box17149_15_gram10 : Tree 12 := .close 44 0x72407420428774a676a4765484b240727562754270424031431082a774a642a6a27676a47654b25470544072756240314310a8b774a642a6a27676a4ba54b7547654407275424021214076a574a5a2954265706576a4a564
private theorem box17149_15_gram10_checked : box17149_15_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box17149_15_gram10_run (by decide +kernel)

private theorem box17149_15_gram11_run : box17149_15_gram9_right.bind (run row17149Orientation.signs 0 0x0) = box17149_15_gram9_right :=
  run_from_zero row17149Orientation.signs 0 box17149_15_gram9_right

private def box17149_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram9_right 0 0 5 6 (136703967011007) false).map Grid.toRows)
private def box17149_15_gram11_left : Option (Grid 12) := box17149_15_gram11_leftRows.map Grid.ofRows
private theorem box17149_15_gram11_left_eq : splitChild? row17149Orientation.signs box17149_15_gram9_right 0 0 5 6 (136703967011007) false = box17149_15_gram11_left := by decide +kernel

private def box17149_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram9_right 0 0 5 6 (136703967011007) true).map Grid.toRows)
private def box17149_15_gram11_right : Option (Grid 12) := box17149_15_gram11_rightRows.map Grid.ofRows
private theorem box17149_15_gram11_right_eq : splitChild? row17149Orientation.signs box17149_15_gram9_right 0 0 5 6 (136703967011007) true = box17149_15_gram11_right := by decide +kernel

private def box17149_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram11_left.bind (run row17149Orientation.signs 30 0x72407420428774a676a476544072756270424031431082a774a64296a276946576a476544072945276a574a5a875926542657065a564a56240212140))).map Grid.toRows)
private def box17149_15_gram12_run0 : Option (Grid 12) := box17149_15_gram12_run0Rows.map Grid.ofRows
private theorem box17149_15_gram12_run0_eq : (box17149_15_gram11_left.bind (run row17149Orientation.signs 30 0x72407420428774a676a476544072756270424031431082a774a64296a276946576a476544072945276a574a5a875926542657065a564a56240212140)) = box17149_15_gram12_run0 := by decide +kernel

private theorem box17149_15_gram12_run : box17149_15_gram11_left.bind (run row17149Orientation.signs 30 0x72407420428774a676a476544072756270424031431082a774a64296a276946576a476544072945276a574a5a875926542657065a564a56240212140) = box17149_15_gram12_run0 :=
  box17149_15_gram12_run0_eq

def box17149_15_gram12 : Tree 12 := .close 30 0x72407420428774a676a476544072756270424031431082a774a64296a276946576a476544072945276a574a5a875926542657065a564a56240212140
private theorem box17149_15_gram12_checked : box17149_15_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box17149_15_gram12_run (by decide +kernel)

private def box17149_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram11_right.bind (run row17149Orientation.signs 32 0xa67476427420428774a576a44072a5627542843282714031214071304310428774a53274a254715484b24072a56275627542734251427042403121407130431082a74287a276b295706576a4a874b95440319460431082a7507674a5a874a2544072a56275624031431074a576a4a25470544072a56274a5a25484b2a5624021329021404296a295946592657065a564))).map Grid.toRows)
private def box17149_15_gram13_run0 : Option (Grid 12) := box17149_15_gram13_run0Rows.map Grid.ofRows
private theorem box17149_15_gram13_run0_eq : (box17149_15_gram11_right.bind (run row17149Orientation.signs 32 0xa67476427420428774a576a44072a5627542843282714031214071304310428774a53274a254715484b24072a56275627542734251427042403121407130431082a74287a276b295706576a4a874b95440319460431082a7507674a5a874a2544072a56275624031431074a576a4a25470544072a56274a5a25484b2a5624021329021404296a295946592657065a564)) = box17149_15_gram13_run0 := by decide +kernel

private def box17149_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram13_run0.bind (run row17149Orientation.signs 32 0xa67476427420428774a576a44072a5627542843282714031214071304310428774a53274a254715484b24072a56275627542734251427042403121407130431082a74287a276b295706576a4a874b954))).map Grid.toRows)
private def box17149_15_gram13_run32 : Option (Grid 12) := box17149_15_gram13_run32Rows.map Grid.ofRows
private theorem box17149_15_gram13_run32_eq : (box17149_15_gram13_run0.bind (run row17149Orientation.signs 32 0xa67476427420428774a576a44072a5627542843282714031214071304310428774a53274a254715484b24072a56275627542734251427042403121407130431082a74287a276b295706576a4a874b954)) = box17149_15_gram13_run32 := by decide +kernel

private def box17149_15_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram13_run32.bind (run row17149Orientation.signs 8 0xa67476427420428774a576a44072a562))).map Grid.toRows)
private def box17149_15_gram13_run64 : Option (Grid 12) := box17149_15_gram13_run64Rows.map Grid.ofRows
private theorem box17149_15_gram13_run64_eq : (box17149_15_gram13_run32.bind (run row17149Orientation.signs 8 0xa67476427420428774a576a44072a562)) = box17149_15_gram13_run64 := by decide +kernel

private theorem box17149_15_gram13_run : box17149_15_gram11_right.bind (run row17149Orientation.signs 72 0xa67476427420428774a576a44072a5627542843282714031214071304310428774a53274a254715484b24072a56275627542734251427042403121407130431082a74287a276b295706576a4a874b95440319460431082a7507674a5a874a2544072a56275624031431074a576a4a25470544072a56274a5a25484b2a5624021329021404296a295946592657065a564) = box17149_15_gram13_run64 :=
  run_from_eq row17149Orientation.signs 32 40 0xa67476427420428774a576a44072a5627542843282714031214071304310428774a53274a254715484b24072a56275627542734251427042403121407130431082a74287a276b295706576a4a874b95440319460431082a7507674a5a874a2544072a56275624031431074a576a4a25470544072a56274a5a25484b2a5624021329021404296a295946592657065a564 box17149_15_gram13_run0_eq (run_from_eq row17149Orientation.signs 32 8 0xa67476427420428774a576a44072a5627542843282714031214071304310428774a53274a254715484b24072a56275627542734251427042403121407130431082a74287a276b295706576a4a874b954 box17149_15_gram13_run32_eq (box17149_15_gram13_run64_eq))

def box17149_15_gram13 : Tree 12 := .close 72 0xa67476427420428774a576a44072a5627542843282714031214071304310428774a53274a254715484b24072a56275627542734251427042403121407130431082a74287a276b295706576a4a874b95440319460431082a7507674a5a874a2544072a56275624031431074a576a4a25470544072a56274a5a25484b2a5624021329021404296a295946592657065a564
private theorem box17149_15_gram13_checked : box17149_15_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box17149_15_gram13_run (by decide +kernel)

def box17149_15_gram11 : Tree 12 := .split 0 0x0 5 6 (136703967011007) box17149_15_gram12 box17149_15_gram13
private theorem box17149_15_gram11_checked : box17149_15_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box17149_15_gram11_run box17149_15_gram11_left_eq box17149_15_gram11_right_eq box17149_15_gram12_checked box17149_15_gram13_checked

def box17149_15_gram9 : Tree 12 := .split 9 0x74a676a4a56274a6a2965096926550627652 4 5 (41017897791487) box17149_15_gram10 box17149_15_gram11
private theorem box17149_15_gram9_checked : box17149_15_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box17149_15_gram9_run box17149_15_gram9_left_eq box17149_15_gram9_right_eq box17149_15_gram10_checked box17149_15_gram11_checked

private def box17149_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram8_right.bind (run row17149Orientation.signs 8 0x40212140402174a5a562a2969265a564))).map Grid.toRows)
private def box17149_15_gram14_run0 : Option (Grid 12) := box17149_15_gram14_run0Rows.map Grid.ofRows
private theorem box17149_15_gram14_run0_eq : (box17149_15_gram8_right.bind (run row17149Orientation.signs 8 0x40212140402174a5a562a2969265a564)) = box17149_15_gram14_run0 := by decide +kernel

private theorem box17149_15_gram14_run : box17149_15_gram8_right.bind (run row17149Orientation.signs 8 0x40212140402174a5a562a2969265a564) = box17149_15_gram14_run0 :=
  box17149_15_gram14_run0_eq

private def box17149_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram14_run0 0 0 4 5 (41017897791487) false).map Grid.toRows)
private def box17149_15_gram14_left : Option (Grid 12) := box17149_15_gram14_leftRows.map Grid.ofRows
private theorem box17149_15_gram14_left_eq : splitChild? row17149Orientation.signs box17149_15_gram14_run0 0 0 4 5 (41017897791487) false = box17149_15_gram14_left := by decide +kernel

private def box17149_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram14_run0 0 0 4 5 (41017897791487) true).map Grid.toRows)
private def box17149_15_gram14_right : Option (Grid 12) := box17149_15_gram14_rightRows.map Grid.ofRows
private theorem box17149_15_gram14_right_eq : splitChild? row17149Orientation.signs box17149_15_gram14_run0 0 0 4 5 (41017897791487) true = box17149_15_gram14_right := by decide +kernel

private def box17149_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram14_left.bind (run row17149Orientation.signs 32 0x76a4764242717421214071307310428782b684b574a5b2547154867240728562864275427342514270424031214071204310321082a7428774a576a4a874705486724072a56275424031431082a7507674a576a4a874a25470544072a56275424021214074a5a254705484b24072a56274a5a564b254a2547054))).map Grid.toRows)
private def box17149_15_gram15_run0 : Option (Grid 12) := box17149_15_gram15_run0Rows.map Grid.ofRows
private theorem box17149_15_gram15_run0_eq : (box17149_15_gram14_left.bind (run row17149Orientation.signs 32 0x76a4764242717421214071307310428782b684b574a5b2547154867240728562864275427342514270424031214071204310321082a7428774a576a4a874705486724072a56275424031431082a7507674a576a4a874a25470544072a56275424021214074a5a254705484b24072a56274a5a564b254a2547054)) = box17149_15_gram15_run0 := by decide +kernel

private def box17149_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram15_run0.bind (run row17149Orientation.signs 29 0x76a4764242717421214071307310428782b684b574a5b2547154867240728562864275427342514270424031214071204310321082a7428774a5))).map Grid.toRows)
private def box17149_15_gram15_run32 : Option (Grid 12) := box17149_15_gram15_run32Rows.map Grid.ofRows
private theorem box17149_15_gram15_run32_eq : (box17149_15_gram15_run0.bind (run row17149Orientation.signs 29 0x76a4764242717421214071307310428782b684b574a5b2547154867240728562864275427342514270424031214071204310321082a7428774a5)) = box17149_15_gram15_run32 := by decide +kernel

private theorem box17149_15_gram15_run : box17149_15_gram14_left.bind (run row17149Orientation.signs 61 0x76a4764242717421214071307310428782b684b574a5b2547154867240728562864275427342514270424031214071204310321082a7428774a576a4a874705486724072a56275424031431082a7507674a576a4a874a25470544072a56275424021214074a5a254705484b24072a56274a5a564b254a2547054) = box17149_15_gram15_run32 :=
  run_from_eq row17149Orientation.signs 32 29 0x76a4764242717421214071307310428782b684b574a5b2547154867240728562864275427342514270424031214071204310321082a7428774a576a4a874705486724072a56275424031431082a7507674a576a4a874a25470544072a56275424021214074a5a254705484b24072a56274a5a564b254a2547054 box17149_15_gram15_run0_eq (box17149_15_gram15_run32_eq)

def box17149_15_gram15 : Tree 12 := .close 61 0x76a4764242717421214071307310428782b684b574a5b2547154867240728562864275427342514270424031214071204310321082a7428774a576a4a874705486724072a56275424031431082a7507674a576a4a874a25470544072a56275424021214074a5a254705484b24072a56274a5a564b254a2547054
private theorem box17149_15_gram15_checked : box17149_15_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box17149_15_gram15_run (by decide +kernel)

private def box17149_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram14_right.bind (run row17149Orientation.signs 32 0x42717421214071307310428774a571547542734271425142704240312140431032104287705440724031431082a774a5a87470544072a56274a5a254705484b2a562429674a5a2959465a564))).map Grid.toRows)
private def box17149_15_gram16_run0 : Option (Grid 12) := box17149_15_gram16_run0Rows.map Grid.ofRows
private theorem box17149_15_gram16_run0_eq : (box17149_15_gram14_right.bind (run row17149Orientation.signs 32 0x42717421214071307310428774a571547542734271425142704240312140431032104287705440724031431082a774a5a87470544072a56274a5a254705484b2a562429674a5a2959465a564)) = box17149_15_gram16_run0 := by decide +kernel

private def box17149_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram16_run0.bind (run row17149Orientation.signs 6 0x427174212140713073104287))).map Grid.toRows)
private def box17149_15_gram16_run32 : Option (Grid 12) := box17149_15_gram16_run32Rows.map Grid.ofRows
private theorem box17149_15_gram16_run32_eq : (box17149_15_gram16_run0.bind (run row17149Orientation.signs 6 0x427174212140713073104287)) = box17149_15_gram16_run32 := by decide +kernel

private theorem box17149_15_gram16_run : box17149_15_gram14_right.bind (run row17149Orientation.signs 38 0x42717421214071307310428774a571547542734271425142704240312140431032104287705440724031431082a774a5a87470544072a56274a5a254705484b2a562429674a5a2959465a564) = box17149_15_gram16_run32 :=
  run_from_eq row17149Orientation.signs 32 6 0x42717421214071307310428774a571547542734271425142704240312140431032104287705440724031431082a774a5a87470544072a56274a5a254705484b2a562429674a5a2959465a564 box17149_15_gram16_run0_eq (box17149_15_gram16_run32_eq)

def box17149_15_gram16 : Tree 12 := .close 38 0x42717421214071307310428774a571547542734271425142704240312140431032104287705440724031431082a774a5a87470544072a56274a5a254705484b2a562429674a5a2959465a564
private theorem box17149_15_gram16_checked : box17149_15_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box17149_15_gram16_run (by decide +kernel)

def box17149_15_gram14 : Tree 12 := .split 8 0x40212140402174a5a562a2969265a564 4 5 (41017897791487) box17149_15_gram15 box17149_15_gram16
private theorem box17149_15_gram14_checked : box17149_15_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box17149_15_gram14_run box17149_15_gram14_left_eq box17149_15_gram14_right_eq box17149_15_gram15_checked box17149_15_gram16_checked

def box17149_15_gram8 : Tree 12 := .split 0 0x0 5 6 (145862244755083) box17149_15_gram9 box17149_15_gram14
private theorem box17149_15_gram8_checked : box17149_15_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box17149_15_gram8_run box17149_15_gram8_left_eq box17149_15_gram8_right_eq box17149_15_gram9_checked box17149_15_gram14_checked

private theorem box17149_15_gram17_run : box17149_15_gram7_right.bind (run row17149Orientation.signs 0 0x0) = box17149_15_gram7_right :=
  run_from_zero row17149Orientation.signs 0 box17149_15_gram7_right

private def box17149_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram7_right 0 0 5 6 (145862244755083) false).map Grid.toRows)
private def box17149_15_gram17_left : Option (Grid 12) := box17149_15_gram17_leftRows.map Grid.ofRows
private theorem box17149_15_gram17_left_eq : splitChild? row17149Orientation.signs box17149_15_gram7_right 0 0 5 6 (145862244755083) false = box17149_15_gram17_left := by decide +kernel

private def box17149_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram7_right 0 0 5 6 (145862244755083) true).map Grid.toRows)
private def box17149_15_gram17_right : Option (Grid 12) := box17149_15_gram17_rightRows.map Grid.ofRows
private theorem box17149_15_gram17_right_eq : splitChild? row17149Orientation.signs box17149_15_gram7_right 0 0 5 6 (145862244755083) true = box17149_15_gram17_right := by decide +kernel

private def box17149_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram17_left.bind (run row17149Orientation.signs 5 0xa2943290509694659265))).map Grid.toRows)
private def box17149_15_gram18_run0 : Option (Grid 12) := box17149_15_gram18_run0Rows.map Grid.ofRows
private theorem box17149_15_gram18_run0_eq : (box17149_15_gram17_left.bind (run row17149Orientation.signs 5 0xa2943290509694659265)) = box17149_15_gram18_run0 := by decide +kernel

private theorem box17149_15_gram18_run : box17149_15_gram17_left.bind (run row17149Orientation.signs 5 0xa2943290509694659265) = box17149_15_gram18_run0 :=
  box17149_15_gram18_run0_eq

private def box17149_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram18_run0 0 0 4 5 (63300949467258) false).map Grid.toRows)
private def box17149_15_gram18_left : Option (Grid 12) := box17149_15_gram18_leftRows.map Grid.ofRows
private theorem box17149_15_gram18_left_eq : splitChild? row17149Orientation.signs box17149_15_gram18_run0 0 0 4 5 (63300949467258) false = box17149_15_gram18_left := by decide +kernel

private def box17149_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram18_run0 0 0 4 5 (63300949467258) true).map Grid.toRows)
private def box17149_15_gram18_right : Option (Grid 12) := box17149_15_gram18_rightRows.map Grid.ofRows
private theorem box17149_15_gram18_right_eq : splitChild? row17149Orientation.signs box17149_15_gram18_run0 0 0 4 5 (63300949467258) true = box17149_15_gram18_right := by decide +kernel

private def box17149_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram18_left.bind (run row17149Orientation.signs 5 0x402174a57065a564a562))).map Grid.toRows)
private def box17149_15_gram19_run0 : Option (Grid 12) := box17149_15_gram19_run0Rows.map Grid.ofRows
private theorem box17149_15_gram19_run0_eq : (box17149_15_gram18_left.bind (run row17149Orientation.signs 5 0x402174a57065a564a562)) = box17149_15_gram19_run0 := by decide +kernel

private theorem box17149_15_gram19_run : box17149_15_gram18_left.bind (run row17149Orientation.signs 5 0x402174a57065a564a562) = box17149_15_gram19_run0 :=
  box17149_15_gram19_run0_eq

private def box17149_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram19_run0 0 0 5 6 (136703967011007) false).map Grid.toRows)
private def box17149_15_gram19_left : Option (Grid 12) := box17149_15_gram19_leftRows.map Grid.ofRows
private theorem box17149_15_gram19_left_eq : splitChild? row17149Orientation.signs box17149_15_gram19_run0 0 0 5 6 (136703967011007) false = box17149_15_gram19_left := by decide +kernel

private def box17149_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram19_run0 0 0 5 6 (136703967011007) true).map Grid.toRows)
private def box17149_15_gram19_right : Option (Grid 12) := box17149_15_gram19_rightRows.map Grid.ofRows
private theorem box17149_15_gram19_right_eq : splitChild? row17149Orientation.signs box17149_15_gram19_run0 0 0 5 6 (136703967011007) true = box17149_15_gram19_right := by decide +kernel

private def box17149_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram19_left.bind (run row17149Orientation.signs 32 0x5096507674a575624031431051a976a4407273424031431074a5a562756240314310706576a4a2949143403194604310407274a5a562a2945142429694659265706550627652))).map Grid.toRows)
private def box17149_15_gram20_run0 : Option (Grid 12) := box17149_15_gram20_run0Rows.map Grid.ofRows
private theorem box17149_15_gram20_run0_eq : (box17149_15_gram19_left.bind (run row17149Orientation.signs 32 0x5096507674a575624031431051a976a4407273424031431074a5a562756240314310706576a4a2949143403194604310407274a5a562a2945142429694659265706550627652)) = box17149_15_gram20_run0 := by decide +kernel

private def box17149_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram20_run0.bind (run row17149Orientation.signs 3 0x5096507674a5))).map Grid.toRows)
private def box17149_15_gram20_run32 : Option (Grid 12) := box17149_15_gram20_run32Rows.map Grid.ofRows
private theorem box17149_15_gram20_run32_eq : (box17149_15_gram20_run0.bind (run row17149Orientation.signs 3 0x5096507674a5)) = box17149_15_gram20_run32 := by decide +kernel

private theorem box17149_15_gram20_run : box17149_15_gram19_left.bind (run row17149Orientation.signs 35 0x5096507674a575624031431051a976a4407273424031431074a5a562756240314310706576a4a2949143403194604310407274a5a562a2945142429694659265706550627652) = box17149_15_gram20_run32 :=
  run_from_eq row17149Orientation.signs 32 3 0x5096507674a575624031431051a976a4407273424031431074a5a562756240314310706576a4a2949143403194604310407274a5a562a2945142429694659265706550627652 box17149_15_gram20_run0_eq (box17149_15_gram20_run32_eq)

private def box17149_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram20_run32 0 0 4 5 (57730186548315) false).map Grid.toRows)
private def box17149_15_gram20_left : Option (Grid 12) := box17149_15_gram20_leftRows.map Grid.ofRows
private theorem box17149_15_gram20_left_eq : splitChild? row17149Orientation.signs box17149_15_gram20_run32 0 0 4 5 (57730186548315) false = box17149_15_gram20_left := by decide +kernel

private def box17149_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram20_run32 0 0 4 5 (57730186548315) true).map Grid.toRows)
private def box17149_15_gram20_right : Option (Grid 12) := box17149_15_gram20_rightRows.map Grid.ofRows
private theorem box17149_15_gram20_right_eq : splitChild? row17149Orientation.signs box17149_15_gram20_run32 0 0 4 5 (57730186548315) true = box17149_15_gram20_right := by decide +kernel

private def box17149_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram20_left.bind (run row17149Orientation.signs 32 0x407274624271403174212140713073104310428774a5706576a47654715484b24072754251428271403121407130431082a742965096507676a574a571a5a8759465a26542657065a564715440726052403171304310))).map Grid.toRows)
private def box17149_15_gram21_run0 : Option (Grid 12) := box17149_15_gram21_run0Rows.map Grid.ofRows
private theorem box17149_15_gram21_run0_eq : (box17149_15_gram20_left.bind (run row17149Orientation.signs 32 0x407274624271403174212140713073104310428774a5706576a47654715484b24072754251428271403121407130431082a742965096507676a574a571a5a8759465a26542657065a564715440726052403171304310)) = box17149_15_gram21_run0 := by decide +kernel

private def box17149_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram21_run0.bind (run row17149Orientation.signs 11 0x407274624271403174212140713073104310428774a5))).map Grid.toRows)
private def box17149_15_gram21_run32 : Option (Grid 12) := box17149_15_gram21_run32Rows.map Grid.ofRows
private theorem box17149_15_gram21_run32_eq : (box17149_15_gram21_run0.bind (run row17149Orientation.signs 11 0x407274624271403174212140713073104310428774a5)) = box17149_15_gram21_run32 := by decide +kernel

private theorem box17149_15_gram21_run : box17149_15_gram20_left.bind (run row17149Orientation.signs 43 0x407274624271403174212140713073104310428774a5706576a47654715484b24072754251428271403121407130431082a742965096507676a574a571a5a8759465a26542657065a564715440726052403171304310) = box17149_15_gram21_run32 :=
  run_from_eq row17149Orientation.signs 32 11 0x407274624271403174212140713073104310428774a5706576a47654715484b24072754251428271403121407130431082a742965096507676a574a571a5a8759465a26542657065a564715440726052403171304310 box17149_15_gram21_run0_eq (box17149_15_gram21_run32_eq)

def box17149_15_gram21 : Tree 12 := .close 43 0x407274624271403174212140713073104310428774a5706576a47654715484b24072754251428271403121407130431082a742965096507676a574a571a5a8759465a26542657065a564715440726052403171304310
private theorem box17149_15_gram21_checked : box17149_15_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box17149_15_gram21_run (by decide +kernel)

private def box17149_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram20_right.bind (run row17149Orientation.signs 32 0x76a476427421214071307310428774a5706576a4715440727542514284328271403121407130431042875096507674a5706576a4327471544072a5627562605240317130431051a982a7507674a576a4a874a254914384b24072a562429674a5a2959465a564))).map Grid.toRows)
private def box17149_15_gram22_run0 : Option (Grid 12) := box17149_15_gram22_run0Rows.map Grid.ofRows
private theorem box17149_15_gram22_run0_eq : (box17149_15_gram20_right.bind (run row17149Orientation.signs 32 0x76a476427421214071307310428774a5706576a4715440727542514284328271403121407130431042875096507674a5706576a4327471544072a5627562605240317130431051a982a7507674a576a4a874a254914384b24072a562429674a5a2959465a564)) = box17149_15_gram22_run0 := by decide +kernel

private def box17149_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram22_run0.bind (run row17149Orientation.signs 19 0x76a476427421214071307310428774a5706576a4715440727542514284328271403121407130))).map Grid.toRows)
private def box17149_15_gram22_run32 : Option (Grid 12) := box17149_15_gram22_run32Rows.map Grid.ofRows
private theorem box17149_15_gram22_run32_eq : (box17149_15_gram22_run0.bind (run row17149Orientation.signs 19 0x76a476427421214071307310428774a5706576a4715440727542514284328271403121407130)) = box17149_15_gram22_run32 := by decide +kernel

private theorem box17149_15_gram22_run : box17149_15_gram20_right.bind (run row17149Orientation.signs 51 0x76a476427421214071307310428774a5706576a4715440727542514284328271403121407130431042875096507674a5706576a4327471544072a5627562605240317130431051a982a7507674a576a4a874a254914384b24072a562429674a5a2959465a564) = box17149_15_gram22_run32 :=
  run_from_eq row17149Orientation.signs 32 19 0x76a476427421214071307310428774a5706576a4715440727542514284328271403121407130431042875096507674a5706576a4327471544072a5627562605240317130431051a982a7507674a576a4a874a254914384b24072a562429674a5a2959465a564 box17149_15_gram22_run0_eq (box17149_15_gram22_run32_eq)

def box17149_15_gram22 : Tree 12 := .close 51 0x76a476427421214071307310428774a5706576a4715440727542514284328271403121407130431042875096507674a5706576a4327471544072a5627562605240317130431051a982a7507674a576a4a874a254914384b24072a562429674a5a2959465a564
private theorem box17149_15_gram22_checked : box17149_15_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box17149_15_gram22_run (by decide +kernel)

def box17149_15_gram20 : Tree 12 := .split 35 0x5096507674a575624031431051a976a4407273424031431074a5a562756240314310706576a4a2949143403194604310407274a5a562a2945142429694659265706550627652 4 5 (57730186548315) box17149_15_gram21 box17149_15_gram22
private theorem box17149_15_gram20_checked : box17149_15_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box17149_15_gram20_run box17149_15_gram20_left_eq box17149_15_gram20_right_eq box17149_15_gram21_checked box17149_15_gram22_checked

private def box17149_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram19_right.bind (run row17149Orientation.signs 32 0x72407420428774a540727562764270428432827140313240214071304310428774a53274715470545143407275627342403153407130431082a7507674a5706576a4a8744072756251424031431074a576a484b250924072a56240212140429674a5b295a295b96594659265706576a4a5644072a562))).map Grid.toRows)
private def box17149_15_gram23_run0 : Option (Grid 12) := box17149_15_gram23_run0Rows.map Grid.ofRows
private theorem box17149_15_gram23_run0_eq : (box17149_15_gram19_right.bind (run row17149Orientation.signs 32 0x72407420428774a540727562764270428432827140313240214071304310428774a53274715470545143407275627342403153407130431082a7507674a5706576a4a8744072756251424031431074a576a484b250924072a56240212140429674a5b295a295b96594659265706576a4a5644072a562)) = box17149_15_gram23_run0 := by decide +kernel

private def box17149_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram23_run0.bind (run row17149Orientation.signs 27 0x72407420428774a540727562764270428432827140313240214071304310428774a53274715470545143407275627342403153407130))).map Grid.toRows)
private def box17149_15_gram23_run32 : Option (Grid 12) := box17149_15_gram23_run32Rows.map Grid.ofRows
private theorem box17149_15_gram23_run32_eq : (box17149_15_gram23_run0.bind (run row17149Orientation.signs 27 0x72407420428774a540727562764270428432827140313240214071304310428774a53274715470545143407275627342403153407130)) = box17149_15_gram23_run32 := by decide +kernel

private theorem box17149_15_gram23_run : box17149_15_gram19_right.bind (run row17149Orientation.signs 59 0x72407420428774a540727562764270428432827140313240214071304310428774a53274715470545143407275627342403153407130431082a7507674a5706576a4a8744072756251424031431074a576a484b250924072a56240212140429674a5b295a295b96594659265706576a4a5644072a562) = box17149_15_gram23_run32 :=
  run_from_eq row17149Orientation.signs 32 27 0x72407420428774a540727562764270428432827140313240214071304310428774a53274715470545143407275627342403153407130431082a7507674a5706576a4a8744072756251424031431074a576a484b250924072a56240212140429674a5b295a295b96594659265706576a4a5644072a562 box17149_15_gram23_run0_eq (box17149_15_gram23_run32_eq)

def box17149_15_gram23 : Tree 12 := .close 59 0x72407420428774a540727562764270428432827140313240214071304310428774a53274715470545143407275627342403153407130431082a7507674a5706576a4a8744072756251424031431074a576a484b250924072a56240212140429674a5b295a295b96594659265706576a4a5644072a562
private theorem box17149_15_gram23_checked : box17149_15_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box17149_15_gram23_run (by decide +kernel)

def box17149_15_gram19 : Tree 12 := .split 5 0x402174a57065a564a562 5 6 (136703967011007) box17149_15_gram20 box17149_15_gram23
private theorem box17149_15_gram19_checked : box17149_15_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box17149_15_gram19_run box17149_15_gram19_left_eq box17149_15_gram19_right_eq box17149_15_gram20_checked box17149_15_gram23_checked

private def box17149_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram18_right.bind (run row17149Orientation.signs 32 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a532747154407275625142843282714031914021407120431051a94296327440319460914021404310428774a576a47154705440724031431051a9428742965096756260527342827140319460914021407120431082a7507674a576a4a8747154914384b240727562514240312140431051a9429674a576a4403191a0946043109143a0724072756240319460431074a576a471a4a094a254a0724072a5624021214074a5706576a4a2544072a5624021214074a5a2959465706576a4a564a562))).map Grid.toRows)
private def box17149_15_gram24_run0 : Option (Grid 12) := box17149_15_gram24_run0Rows.map Grid.ofRows
private theorem box17149_15_gram24_run0_eq : (box17149_15_gram18_right.bind (run row17149Orientation.signs 32 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a532747154407275625142843282714031914021407120431051a94296327440319460914021404310428774a576a47154705440724031431051a9428742965096756260527342827140319460914021407120431082a7507674a576a4a8747154914384b240727562514240312140431051a9429674a576a4403191a0946043109143a0724072756240319460431074a576a471a4a094a254a0724072a5624021214074a5706576a4a2544072a5624021214074a5a2959465706576a4a564a562)) = box17149_15_gram24_run0 := by decide +kernel

private def box17149_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram24_run0.bind (run row17149Orientation.signs 32 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a532747154407275625142843282714031914021407120431051a94296327440319460914021404310428774a576a47154705440724031431051a9428742965096756260527342827140319460914021407120431082a7507674a576a4a8747154914384b240727562514240312140431051a9429674a576a4403191a094604310))).map Grid.toRows)
private def box17149_15_gram24_run32 : Option (Grid 12) := box17149_15_gram24_run32Rows.map Grid.ofRows
private theorem box17149_15_gram24_run32_eq : (box17149_15_gram24_run0.bind (run row17149Orientation.signs 32 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a532747154407275625142843282714031914021407120431051a94296327440319460914021404310428774a576a47154705440724031431051a9428742965096756260527342827140319460914021407120431082a7507674a576a4a8747154914384b240727562514240312140431051a9429674a576a4403191a094604310)) = box17149_15_gram24_run32 := by decide +kernel

private def box17149_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram24_run32.bind (run row17149Orientation.signs 32 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a532747154407275625142843282714031914021407120431051a94296327440319460914021404310428774a576a47154705440724031431051a9428742965096))).map Grid.toRows)
private def box17149_15_gram24_run64 : Option (Grid 12) := box17149_15_gram24_run64Rows.map Grid.ofRows
private theorem box17149_15_gram24_run64_eq : (box17149_15_gram24_run32.bind (run row17149Orientation.signs 32 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a532747154407275625142843282714031914021407120431051a94296327440319460914021404310428774a576a47154705440724031431051a9428742965096)) = box17149_15_gram24_run64 := by decide +kernel

private def box17149_15_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram24_run64.bind (run row17149Orientation.signs 32 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a5))).map Grid.toRows)
private def box17149_15_gram24_run96 : Option (Grid 12) := box17149_15_gram24_run96Rows.map Grid.ofRows
private theorem box17149_15_gram24_run96_eq : (box17149_15_gram24_run64.bind (run row17149Orientation.signs 32 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a5)) = box17149_15_gram24_run96 := by decide +kernel

private theorem box17149_15_gram24_run : box17149_15_gram18_right.bind (run row17149Orientation.signs 128 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a532747154407275625142843282714031914021407120431051a94296327440319460914021404310428774a576a47154705440724031431051a9428742965096756260527342827140319460914021407120431082a7507674a576a4a8747154914384b240727562514240312140431051a9429674a576a4403191a0946043109143a0724072756240319460431074a576a471a4a094a254a0724072a5624021214074a5706576a4a2544072a5624021214074a5a2959465706576a4a564a562) = box17149_15_gram24_run96 :=
  run_from_eq row17149Orientation.signs 32 96 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a532747154407275625142843282714031914021407120431051a94296327440319460914021404310428774a576a47154705440724031431051a9428742965096756260527342827140319460914021407120431082a7507674a576a4a8747154914384b240727562514240312140431051a9429674a576a4403191a0946043109143a0724072756240319460431074a576a471a4a094a254a0724072a5624021214074a5706576a4a2544072a5624021214074a5a2959465706576a4a564a562 box17149_15_gram24_run0_eq (run_from_eq row17149Orientation.signs 32 64 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a532747154407275625142843282714031914021407120431051a94296327440319460914021404310428774a576a47154705440724031431051a9428742965096756260527342827140319460914021407120431082a7507674a576a4a8747154914384b240727562514240312140431051a9429674a576a4403191a094604310 box17149_15_gram24_run32_eq (run_from_eq row17149Orientation.signs 32 32 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a532747154407275625142843282714031914021407120431051a94296327440319460914021404310428774a576a47154705440724031431051a9428742965096 box17149_15_gram24_run64_eq (box17149_15_gram24_run96_eq)))

private def box17149_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram24_run96 0 0 5 6 (136703967011007) false).map Grid.toRows)
private def box17149_15_gram24_left : Option (Grid 12) := box17149_15_gram24_leftRows.map Grid.ofRows
private theorem box17149_15_gram24_left_eq : splitChild? row17149Orientation.signs box17149_15_gram24_run96 0 0 5 6 (136703967011007) false = box17149_15_gram24_left := by decide +kernel

private def box17149_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_15_gram24_run96 0 0 5 6 (136703967011007) true).map Grid.toRows)
private def box17149_15_gram24_right : Option (Grid 12) := box17149_15_gram24_rightRows.map Grid.ofRows
private theorem box17149_15_gram24_right_eq : splitChild? row17149Orientation.signs box17149_15_gram24_run96 0 0 5 6 (136703967011007) true = box17149_15_gram24_right := by decide +kernel

private def box17149_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram24_left.bind (run row17149Orientation.signs 32 0x40727462765275a1a57140315140a130713074204310a097a387428774a642965096507671a5976594659265a094a364a8549743904384b2607240729762a5628562756286427642734251427042843282714031946063403240214071304310))).map Grid.toRows)
private def box17149_15_gram25_run0 : Option (Grid 12) := box17149_15_gram25_run0Rows.map Grid.ofRows
private theorem box17149_15_gram25_run0_eq : (box17149_15_gram24_left.bind (run row17149Orientation.signs 32 0x40727462765275a1a57140315140a130713074204310a097a387428774a642965096507671a5976594659265a094a364a8549743904384b2607240729762a5628562756286427642734251427042843282714031946063403240214071304310)) = box17149_15_gram25_run0 := by decide +kernel

private def box17149_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram25_run0.bind (run row17149Orientation.signs 16 0x40727462765275a1a57140315140a130713074204310a097a387428774a64296))).map Grid.toRows)
private def box17149_15_gram25_run32 : Option (Grid 12) := box17149_15_gram25_run32Rows.map Grid.ofRows
private theorem box17149_15_gram25_run32_eq : (box17149_15_gram25_run0.bind (run row17149Orientation.signs 16 0x40727462765275a1a57140315140a130713074204310a097a387428774a64296)) = box17149_15_gram25_run32 := by decide +kernel

private theorem box17149_15_gram25_run : box17149_15_gram24_left.bind (run row17149Orientation.signs 48 0x40727462765275a1a57140315140a130713074204310a097a387428774a642965096507671a5976594659265a094a364a8549743904384b2607240729762a5628562756286427642734251427042843282714031946063403240214071304310) = box17149_15_gram25_run32 :=
  run_from_eq row17149Orientation.signs 32 16 0x40727462765275a1a57140315140a130713074204310a097a387428774a642965096507671a5976594659265a094a364a8549743904384b2607240729762a5628562756286427642734251427042843282714031946063403240214071304310 box17149_15_gram25_run0_eq (box17149_15_gram25_run32_eq)

def box17149_15_gram25 : Tree 12 := .close 48 0x40727462765275a1a57140315140a130713074204310a097a387428774a642965096507671a5976594659265a094a364a8549743904384b2607240729762a5628562756286427642734251427042843282714031946063403240214071304310
private theorem box17149_15_gram25_checked : box17149_15_gram25.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box17149_15_gram25_run (by decide +kernel)

private def box17149_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram24_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_15_gram26_run0 : Option (Grid 12) := box17149_15_gram26_run0Rows.map Grid.ofRows
private theorem box17149_15_gram26_run0_eq : (box17149_15_gram24_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_15_gram26_run0 := by decide +kernel

private theorem box17149_15_gram26_run : box17149_15_gram24_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_15_gram26_run0 :=
  box17149_15_gram26_run0_eq

def box17149_15_gram26 : Tree 12 := .close 1 0x6054
private theorem box17149_15_gram26_checked : box17149_15_gram26.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box17149_15_gram26_run (by decide +kernel)

def box17149_15_gram24 : Tree 12 := .split 128 0x4287429676a43274b25471548672407251427042843282714031946021407130431042873274715440725142704284328271403121407120431051a9428774a532747154407275625142843282714031914021407120431051a94296327440319460914021404310428774a576a47154705440724031431051a9428742965096756260527342827140319460914021407120431082a7507674a576a4a8747154914384b240727562514240312140431051a9429674a576a4403191a0946043109143a0724072756240319460431074a576a471a4a094a254a0724072a5624021214074a5706576a4a2544072a5624021214074a5a2959465706576a4a564a562 5 6 (136703967011007) box17149_15_gram25 box17149_15_gram26
private theorem box17149_15_gram24_checked : box17149_15_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box17149_15_gram24_run box17149_15_gram24_left_eq box17149_15_gram24_right_eq box17149_15_gram25_checked box17149_15_gram26_checked

def box17149_15_gram18 : Tree 12 := .split 5 0xa2943290509694659265 4 5 (63300949467258) box17149_15_gram19 box17149_15_gram24
private theorem box17149_15_gram18_checked : box17149_15_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box17149_15_gram18_run box17149_15_gram18_left_eq box17149_15_gram18_right_eq box17149_15_gram19_checked box17149_15_gram24_checked

private def box17149_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram17_right.bind (run row17149Orientation.signs 15 0x625454626542428774a5a56282a7a87484b2429674a5a29594659265a564))).map Grid.toRows)
private def box17149_15_gram27_run0 : Option (Grid 12) := box17149_15_gram27_run0Rows.map Grid.ofRows
private theorem box17149_15_gram27_run0_eq : (box17149_15_gram17_right.bind (run row17149Orientation.signs 15 0x625454626542428774a5a56282a7a87484b2429674a5a29594659265a564)) = box17149_15_gram27_run0 := by decide +kernel

private theorem box17149_15_gram27_run : box17149_15_gram17_right.bind (run row17149Orientation.signs 15 0x625454626542428774a5a56282a7a87484b2429674a5a29594659265a564) = box17149_15_gram27_run0 :=
  box17149_15_gram27_run0_eq

def box17149_15_gram27 : Tree 12 := .close 15 0x625454626542428774a5a56282a7a87484b2429674a5a29594659265a564
private theorem box17149_15_gram27_checked : box17149_15_gram27.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_15_gram27_run (by decide +kernel)

def box17149_15_gram17 : Tree 12 := .split 0 0x0 5 6 (145862244755083) box17149_15_gram18 box17149_15_gram27
private theorem box17149_15_gram17_checked : box17149_15_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box17149_15_gram17_run box17149_15_gram17_left_eq box17149_15_gram17_right_eq box17149_15_gram18_checked box17149_15_gram27_checked

def box17149_15_gram7 : Tree 12 := .split 1 0x5096 4 5 (52159423629373) box17149_15_gram8 box17149_15_gram17
private theorem box17149_15_gram7_checked : box17149_15_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box17149_15_gram7_run box17149_15_gram7_left_eq box17149_15_gram7_right_eq box17149_15_gram8_checked box17149_15_gram17_checked

private def box17149_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram6_right.bind (run row17149Orientation.signs 32 0x625454626542428782b674a5426565a4a56484b28672a5627542428754b682b674a5b2959265426565a4a564b654a2548672a56276ba82a754b6a2b64296a276b9659465b265926565b4ba64a564b754b65476ba54b676a465a4ba64a564b754b65454b674a5a564b65454b6b6545462))).map Grid.toRows)
private def box17149_15_gram28_run0 : Option (Grid 12) := box17149_15_gram28_run0Rows.map Grid.ofRows
private theorem box17149_15_gram28_run0_eq : (box17149_15_gram6_right.bind (run row17149Orientation.signs 32 0x625454626542428782b674a5426565a4a56484b28672a5627542428754b682b674a5b2959265426565a4a564b654a2548672a56276ba82a754b6a2b64296a276b9659465b265926565b4ba64a564b754b65476ba54b676a465a4ba64a564b754b65454b674a5a564b65454b6b6545462)) = box17149_15_gram28_run0 := by decide +kernel

private def box17149_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram28_run0.bind (run row17149Orientation.signs 24 0x625454626542428782b674a5426565a4a56484b28672a5627542428754b682b674a5b2959265426565a4a564b654a254))).map Grid.toRows)
private def box17149_15_gram28_run32 : Option (Grid 12) := box17149_15_gram28_run32Rows.map Grid.ofRows
private theorem box17149_15_gram28_run32_eq : (box17149_15_gram28_run0.bind (run row17149Orientation.signs 24 0x625454626542428782b674a5426565a4a56484b28672a5627542428754b682b674a5b2959265426565a4a564b654a254)) = box17149_15_gram28_run32 := by decide +kernel

private theorem box17149_15_gram28_run : box17149_15_gram6_right.bind (run row17149Orientation.signs 56 0x625454626542428782b674a5426565a4a56484b28672a5627542428754b682b674a5b2959265426565a4a564b654a2548672a56276ba82a754b6a2b64296a276b9659465b265926565b4ba64a564b754b65476ba54b676a465a4ba64a564b754b65454b674a5a564b65454b6b6545462) = box17149_15_gram28_run32 :=
  run_from_eq row17149Orientation.signs 32 24 0x625454626542428782b674a5426565a4a56484b28672a5627542428754b682b674a5b2959265426565a4a564b654a2548672a56276ba82a754b6a2b64296a276b9659465b265926565b4ba64a564b754b65476ba54b676a465a4ba64a564b754b65454b674a5a564b65454b6b6545462 box17149_15_gram28_run0_eq (box17149_15_gram28_run32_eq)

def box17149_15_gram28 : Tree 12 := .close 56 0x625454626542428782b674a5426565a4a56484b28672a5627542428754b682b674a5b2959265426565a4a564b654a2548672a56276ba82a754b6a2b64296a276b9659465b265926565b4ba64a564b754b65476ba54b676a465a4ba64a564b754b65454b674a5a564b65454b6b6545462
private theorem box17149_15_gram28_checked : box17149_15_gram28.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box17149_15_gram28_run (by decide +kernel)

def box17149_15_gram6 : Tree 12 := .split 0 0x0 5 6 (164178800243236) box17149_15_gram7 box17149_15_gram28
private theorem box17149_15_gram6_checked : box17149_15_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_15_gram6_run box17149_15_gram6_left_eq box17149_15_gram6_right_eq box17149_15_gram7_checked box17149_15_gram28_checked

private def box17149_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_15_gram5_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_15_gram29_run0 : Option (Grid 12) := box17149_15_gram29_run0Rows.map Grid.ofRows
private theorem box17149_15_gram29_run0_eq : (box17149_15_gram5_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_15_gram29_run0 := by decide +kernel

private theorem box17149_15_gram29_run : box17149_15_gram5_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_15_gram29_run0 :=
  box17149_15_gram29_run0_eq

def box17149_15_gram29 : Tree 12 := .close 1 0x6054
private theorem box17149_15_gram29_checked : box17149_15_gram29.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box17149_15_gram29_run (by decide +kernel)

def box17149_15_gram5 : Tree 12 := .split 0 0x0 4 5 (74442475305144) box17149_15_gram6 box17149_15_gram29
theorem box17149_15_gram5_checked : box17149_15_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_15_gram5_run box17149_15_gram5_left_eq box17149_15_gram5_right_eq box17149_15_gram6_checked box17149_15_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
