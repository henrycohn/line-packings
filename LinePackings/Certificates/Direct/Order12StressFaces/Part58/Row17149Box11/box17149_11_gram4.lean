module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box11.Bounds

/-! # Gram checks for row 17149 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17149_11_gram4_run : box17149_11_gram3_left.bind (run row17149Orientation.signs 0 0x0) = box17149_11_gram3_left :=
  run_from_zero row17149Orientation.signs 0 box17149_11_gram3_left

private def box17149_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram3_left 0 0 5 6 (163923384742731) false).map Grid.toRows)
private def box17149_11_gram4_left : Option (Grid 12) := box17149_11_gram4_leftRows.map Grid.ofRows
private theorem box17149_11_gram4_left_eq : splitChild? row17149Orientation.signs box17149_11_gram3_left 0 0 5 6 (163923384742731) false = box17149_11_gram4_left := by decide +kernel

private def box17149_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram3_left 0 0 5 6 (163923384742731) true).map Grid.toRows)
private def box17149_11_gram4_right : Option (Grid 12) := box17149_11_gram4_rightRows.map Grid.ofRows
private theorem box17149_11_gram4_right_eq : splitChild? row17149Orientation.signs box17149_11_gram3_left 0 0 5 6 (163923384742731) true = box17149_11_gram4_right := by decide +kernel

private theorem box17149_11_gram5_run : box17149_11_gram4_left.bind (run row17149Orientation.signs 0 0x0) = box17149_11_gram4_left :=
  run_from_zero row17149Orientation.signs 0 box17149_11_gram4_left

private def box17149_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram4_left 0 0 4 5 (48336613357174) false).map Grid.toRows)
private def box17149_11_gram5_left : Option (Grid 12) := box17149_11_gram5_leftRows.map Grid.ofRows
private theorem box17149_11_gram5_left_eq : splitChild? row17149Orientation.signs box17149_11_gram4_left 0 0 4 5 (48336613357174) false = box17149_11_gram5_left := by decide +kernel

private def box17149_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram4_left 0 0 4 5 (48336613357174) true).map Grid.toRows)
private def box17149_11_gram5_right : Option (Grid 12) := box17149_11_gram5_rightRows.map Grid.ofRows
private theorem box17149_11_gram5_right_eq : splitChild? row17149Orientation.signs box17149_11_gram4_left 0 0 4 5 (48336613357174) true = box17149_11_gram5_right := by decide +kernel

private theorem box17149_11_gram6_run : box17149_11_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_11_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_11_gram5_left

private def box17149_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram5_left 0 0 5 6 (143580538783001) false).map Grid.toRows)
private def box17149_11_gram6_left : Option (Grid 12) := box17149_11_gram6_leftRows.map Grid.ofRows
private theorem box17149_11_gram6_left_eq : splitChild? row17149Orientation.signs box17149_11_gram5_left 0 0 5 6 (143580538783001) false = box17149_11_gram6_left := by decide +kernel

private def box17149_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram5_left 0 0 5 6 (143580538783001) true).map Grid.toRows)
private def box17149_11_gram6_right : Option (Grid 12) := box17149_11_gram6_rightRows.map Grid.ofRows
private theorem box17149_11_gram6_right_eq : splitChild? row17149Orientation.signs box17149_11_gram5_left 0 0 5 6 (143580538783001) true = box17149_11_gram6_right := by decide +kernel

private def box17149_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram6_left.bind (run row17149Orientation.signs 13 0x74a6706576a474a676a474a676a4a56274a6a296509692657652))).map Grid.toRows)
private def box17149_11_gram7_run0 : Option (Grid 12) := box17149_11_gram7_run0Rows.map Grid.ofRows
private theorem box17149_11_gram7_run0_eq : (box17149_11_gram6_left.bind (run row17149Orientation.signs 13 0x74a6706576a474a676a474a676a4a56274a6a296509692657652)) = box17149_11_gram7_run0 := by decide +kernel

private theorem box17149_11_gram7_run : box17149_11_gram6_left.bind (run row17149Orientation.signs 13 0x74a6706576a474a676a474a676a4a56274a6a296509692657652) = box17149_11_gram7_run0 :=
  box17149_11_gram7_run0_eq

private def box17149_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram7_run0 0 0 4 5 (36916291881136) false).map Grid.toRows)
private def box17149_11_gram7_left : Option (Grid 12) := box17149_11_gram7_leftRows.map Grid.ofRows
private theorem box17149_11_gram7_left_eq : splitChild? row17149Orientation.signs box17149_11_gram7_run0 0 0 4 5 (36916291881136) false = box17149_11_gram7_left := by decide +kernel

private def box17149_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram7_run0 0 0 4 5 (36916291881136) true).map Grid.toRows)
private def box17149_11_gram7_right : Option (Grid 12) := box17149_11_gram7_rightRows.map Grid.ofRows
private theorem box17149_11_gram7_right_eq : splitChild? row17149Orientation.signs box17149_11_gram7_run0 0 0 4 5 (36916291881136) true = box17149_11_gram7_right := by decide +kernel

private def box17149_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram7_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a4765484b2754282712140712082a774a6a27676a47654b25471544072754251424021214074a6429676a5a875946571b476a4a564b754407294524021))).map Grid.toRows)
private def box17149_11_gram8_run0 : Option (Grid 12) := box17149_11_gram8_run0Rows.map Grid.ofRows
private theorem box17149_11_gram8_run0_eq : (box17149_11_gram7_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a4765484b2754282712140712082a774a6a27676a47654b25471544072754251424021214074a6429676a5a875946571b476a4a564b754407294524021)) = box17149_11_gram8_run0 := by decide +kernel

private def box17149_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram8_run0.bind (run row17149Orientation.signs 3 0x428774a642a6))).map Grid.toRows)
private def box17149_11_gram8_run32 : Option (Grid 12) := box17149_11_gram8_run32Rows.map Grid.ofRows
private theorem box17149_11_gram8_run32_eq : (box17149_11_gram8_run0.bind (run row17149Orientation.signs 3 0x428774a642a6)) = box17149_11_gram8_run32 := by decide +kernel

private theorem box17149_11_gram8_run : box17149_11_gram7_left.bind (run row17149Orientation.signs 35 0x428774a642a6a27676a4765484b2754282712140712082a774a6a27676a47654b25471544072754251424021214074a6429676a5a875946571b476a4a564b754407294524021) = box17149_11_gram8_run32 :=
  run_from_eq row17149Orientation.signs 32 3 0x428774a642a6a27676a4765484b2754282712140712082a774a6a27676a47654b25471544072754251424021214074a6429676a5a875946571b476a4a564b754407294524021 box17149_11_gram8_run0_eq (box17149_11_gram8_run32_eq)

def box17149_11_gram8 : Tree 12 := .close 35 0x428774a642a6a27676a4765484b2754282712140712082a774a6a27676a47654b25471544072754251424021214074a6429676a5a875946571b476a4a564b754407294524021
private theorem box17149_11_gram8_checked : box17149_11_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box17149_11_gram8_run (by decide +kernel)

private theorem box17149_11_gram9_run : box17149_11_gram7_right.bind (run row17149Orientation.signs 0 0x0) = box17149_11_gram7_right :=
  run_from_zero row17149Orientation.signs 0 box17149_11_gram7_right

private def box17149_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram7_right 0 0 5 6 (133409115803136) false).map Grid.toRows)
private def box17149_11_gram9_left : Option (Grid 12) := box17149_11_gram9_leftRows.map Grid.ofRows
private theorem box17149_11_gram9_left_eq : splitChild? row17149Orientation.signs box17149_11_gram7_right 0 0 5 6 (133409115803136) false = box17149_11_gram9_left := by decide +kernel

private def box17149_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram7_right 0 0 5 6 (133409115803136) true).map Grid.toRows)
private def box17149_11_gram9_right : Option (Grid 12) := box17149_11_gram9_rightRows.map Grid.ofRows
private theorem box17149_11_gram9_right_eq : splitChild? row17149Orientation.signs box17149_11_gram7_right 0 0 5 6 (133409115803136) true = box17149_11_gram9_right := by decide +kernel

private def box17149_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram9_left.bind (run row17149Orientation.signs 18 0x70424031431074a64296946576a47654407274a676a594a5926542657065a56440212140))).map Grid.toRows)
private def box17149_11_gram10_run0 : Option (Grid 12) := box17149_11_gram10_run0Rows.map Grid.ofRows
private theorem box17149_11_gram10_run0_eq : (box17149_11_gram9_left.bind (run row17149Orientation.signs 18 0x70424031431074a64296946576a47654407274a676a594a5926542657065a56440212140)) = box17149_11_gram10_run0 := by decide +kernel

private theorem box17149_11_gram10_run : box17149_11_gram9_left.bind (run row17149Orientation.signs 18 0x70424031431074a64296946576a47654407274a676a594a5926542657065a56440212140) = box17149_11_gram10_run0 :=
  box17149_11_gram10_run0_eq

def box17149_11_gram10 : Tree 12 := .close 18 0x70424031431074a64296946576a47654407274a676a594a5926542657065a56440212140
private theorem box17149_11_gram10_checked : box17149_11_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box17149_11_gram10_run (by decide +kernel)

private def box17149_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram9_right.bind (run row17149Orientation.signs 32 0x428774a676a476547562843282713240214071307310431082a7a27674a576a4327471547054407275427342514250424031214071204310429674a59465706576a4a5644072a56294527542329074a5a29592654265706571b476a4a564b754a56240212140))).map Grid.toRows)
private def box17149_11_gram11_run0 : Option (Grid 12) := box17149_11_gram11_run0Rows.map Grid.ofRows
private theorem box17149_11_gram11_run0_eq : (box17149_11_gram9_right.bind (run row17149Orientation.signs 32 0x428774a676a476547562843282713240214071307310431082a7a27674a576a4327471547054407275427342514250424031214071204310429674a59465706576a4a5644072a56294527542329074a5a29592654265706571b476a4a564b754a56240212140)) = box17149_11_gram11_run0 := by decide +kernel

private def box17149_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram11_run0.bind (run row17149Orientation.signs 19 0x428774a676a476547562843282713240214071307310431082a7a27674a576a4327471547054))).map Grid.toRows)
private def box17149_11_gram11_run32 : Option (Grid 12) := box17149_11_gram11_run32Rows.map Grid.ofRows
private theorem box17149_11_gram11_run32_eq : (box17149_11_gram11_run0.bind (run row17149Orientation.signs 19 0x428774a676a476547562843282713240214071307310431082a7a27674a576a4327471547054)) = box17149_11_gram11_run32 := by decide +kernel

private theorem box17149_11_gram11_run : box17149_11_gram9_right.bind (run row17149Orientation.signs 51 0x428774a676a476547562843282713240214071307310431082a7a27674a576a4327471547054407275427342514250424031214071204310429674a59465706576a4a5644072a56294527542329074a5a29592654265706571b476a4a564b754a56240212140) = box17149_11_gram11_run32 :=
  run_from_eq row17149Orientation.signs 32 19 0x428774a676a476547562843282713240214071307310431082a7a27674a576a4327471547054407275427342514250424031214071204310429674a59465706576a4a5644072a56294527542329074a5a29592654265706571b476a4a564b754a56240212140 box17149_11_gram11_run0_eq (box17149_11_gram11_run32_eq)

def box17149_11_gram11 : Tree 12 := .close 51 0x428774a676a476547562843282713240214071307310431082a7a27674a576a4327471547054407275427342514250424031214071204310429674a59465706576a4a5644072a56294527542329074a5a29592654265706571b476a4a564b754a56240212140
private theorem box17149_11_gram11_checked : box17149_11_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box17149_11_gram11_run (by decide +kernel)

def box17149_11_gram9 : Tree 12 := .split 0 0x0 5 6 (133409115803136) box17149_11_gram10 box17149_11_gram11
private theorem box17149_11_gram9_checked : box17149_11_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box17149_11_gram9_run box17149_11_gram9_left_eq box17149_11_gram9_right_eq box17149_11_gram10_checked box17149_11_gram11_checked

def box17149_11_gram7 : Tree 12 := .split 13 0x74a6706576a474a676a474a676a4a56274a6a296509692657652 4 5 (36916291881136) box17149_11_gram8 box17149_11_gram9
private theorem box17149_11_gram7_checked : box17149_11_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box17149_11_gram7_run box17149_11_gram7_left_eq box17149_11_gram7_right_eq box17149_11_gram8_checked box17149_11_gram9_checked

private def box17149_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram6_right.bind (run row17149Orientation.signs 7 0x40212140a562a29650969265a564))).map Grid.toRows)
private def box17149_11_gram12_run0 : Option (Grid 12) := box17149_11_gram12_run0Rows.map Grid.ofRows
private theorem box17149_11_gram12_run0_eq : (box17149_11_gram6_right.bind (run row17149Orientation.signs 7 0x40212140a562a29650969265a564)) = box17149_11_gram12_run0 := by decide +kernel

private theorem box17149_11_gram12_run : box17149_11_gram6_right.bind (run row17149Orientation.signs 7 0x40212140a562a29650969265a564) = box17149_11_gram12_run0 :=
  box17149_11_gram12_run0_eq

private def box17149_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram12_run0 0 0 4 5 (36916291881136) false).map Grid.toRows)
private def box17149_11_gram12_left : Option (Grid 12) := box17149_11_gram12_leftRows.map Grid.ofRows
private theorem box17149_11_gram12_left_eq : splitChild? row17149Orientation.signs box17149_11_gram12_run0 0 0 4 5 (36916291881136) false = box17149_11_gram12_left := by decide +kernel

private def box17149_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram12_run0 0 0 4 5 (36916291881136) true).map Grid.toRows)
private def box17149_11_gram12_right : Option (Grid 12) := box17149_11_gram12_rightRows.map Grid.ofRows
private theorem box17149_11_gram12_right_eq : splitChild? row17149Orientation.signs box17149_11_gram12_run0 0 0 4 5 (36916291881136) true = box17149_11_gram12_right := by decide +kernel

private def box17149_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram12_left.bind (run row17149Orientation.signs 31 0x76a476427420428774a5a56275424031431082a7a27676a4a87440724031431074a570544072a562754274a5a254705484b2a562754274a5a564b254a254))).map Grid.toRows)
private def box17149_11_gram13_run0 : Option (Grid 12) := box17149_11_gram13_run0Rows.map Grid.ofRows
private theorem box17149_11_gram13_run0_eq : (box17149_11_gram12_left.bind (run row17149Orientation.signs 31 0x76a476427420428774a5a56275424031431082a7a27676a4a87440724031431074a570544072a562754274a5a254705484b2a562754274a5a564b254a254)) = box17149_11_gram13_run0 := by decide +kernel

private theorem box17149_11_gram13_run : box17149_11_gram12_left.bind (run row17149Orientation.signs 31 0x76a476427420428774a5a56275424031431082a7a27676a4a87440724031431074a570544072a562754274a5a254705484b2a562754274a5a564b254a254) = box17149_11_gram13_run0 :=
  box17149_11_gram13_run0_eq

def box17149_11_gram13 : Tree 12 := .close 31 0x76a476427420428774a5a56275424031431082a7a27676a4a87440724031431074a570544072a562754274a5a254705484b2a562754274a5a564b254a254
private theorem box17149_11_gram13_checked : box17149_11_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box17149_11_gram13_run (by decide +kernel)

private def box17149_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram12_right.bind (run row17149Orientation.signs 32 0x7420428774a54072a562754284328271403132402140713073104310428774a53274a25471547054407275427342514250424031214071204310321082a7507674a576a4a8744072a56275424031431074a5a25470544072a5624031431074a5a25470544072a562a276507671b476a4b754705474a5a564))).map Grid.toRows)
private def box17149_11_gram14_run0 : Option (Grid 12) := box17149_11_gram14_run0Rows.map Grid.ofRows
private theorem box17149_11_gram14_run0_eq : (box17149_11_gram12_right.bind (run row17149Orientation.signs 32 0x7420428774a54072a562754284328271403132402140713073104310428774a53274a25471547054407275427342514250424031214071204310321082a7507674a576a4a8744072a56275424031431074a5a25470544072a5624031431074a5a25470544072a562a276507671b476a4b754705474a5a564)) = box17149_11_gram14_run0 := by decide +kernel

private def box17149_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram14_run0.bind (run row17149Orientation.signs 28 0x7420428774a54072a562754284328271403132402140713073104310428774a53274a2547154705440727542734251425042403121407120))).map Grid.toRows)
private def box17149_11_gram14_run32 : Option (Grid 12) := box17149_11_gram14_run32Rows.map Grid.ofRows
private theorem box17149_11_gram14_run32_eq : (box17149_11_gram14_run0.bind (run row17149Orientation.signs 28 0x7420428774a54072a562754284328271403132402140713073104310428774a53274a2547154705440727542734251425042403121407120)) = box17149_11_gram14_run32 := by decide +kernel

private theorem box17149_11_gram14_run : box17149_11_gram12_right.bind (run row17149Orientation.signs 60 0x7420428774a54072a562754284328271403132402140713073104310428774a53274a25471547054407275427342514250424031214071204310321082a7507674a576a4a8744072a56275424031431074a5a25470544072a5624031431074a5a25470544072a562a276507671b476a4b754705474a5a564) = box17149_11_gram14_run32 :=
  run_from_eq row17149Orientation.signs 32 28 0x7420428774a54072a562754284328271403132402140713073104310428774a53274a25471547054407275427342514250424031214071204310321082a7507674a576a4a8744072a56275424031431074a5a25470544072a5624031431074a5a25470544072a562a276507671b476a4b754705474a5a564 box17149_11_gram14_run0_eq (box17149_11_gram14_run32_eq)

def box17149_11_gram14 : Tree 12 := .close 60 0x7420428774a54072a562754284328271403132402140713073104310428774a53274a25471547054407275427342514250424031214071204310321082a7507674a576a4a8744072a56275424031431074a5a25470544072a5624031431074a5a25470544072a562a276507671b476a4b754705474a5a564
private theorem box17149_11_gram14_checked : box17149_11_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box17149_11_gram14_run (by decide +kernel)

def box17149_11_gram12 : Tree 12 := .split 7 0x40212140a562a29650969265a564 4 5 (36916291881136) box17149_11_gram13 box17149_11_gram14
private theorem box17149_11_gram12_checked : box17149_11_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box17149_11_gram12_run box17149_11_gram12_left_eq box17149_11_gram12_right_eq box17149_11_gram13_checked box17149_11_gram14_checked

def box17149_11_gram6 : Tree 12 := .split 0 0x0 5 6 (143580538783001) box17149_11_gram7 box17149_11_gram12
private theorem box17149_11_gram6_checked : box17149_11_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_11_gram6_run box17149_11_gram6_left_eq box17149_11_gram6_right_eq box17149_11_gram7_checked box17149_11_gram12_checked

private theorem box17149_11_gram15_run : box17149_11_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_11_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_11_gram5_right

private def box17149_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram5_right 0 0 5 6 (143580538783001) false).map Grid.toRows)
private def box17149_11_gram15_left : Option (Grid 12) := box17149_11_gram15_leftRows.map Grid.ofRows
private theorem box17149_11_gram15_left_eq : splitChild? row17149Orientation.signs box17149_11_gram5_right 0 0 5 6 (143580538783001) false = box17149_11_gram15_left := by decide +kernel

private def box17149_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram5_right 0 0 5 6 (143580538783001) true).map Grid.toRows)
private def box17149_11_gram15_right : Option (Grid 12) := box17149_11_gram15_rightRows.map Grid.ofRows
private theorem box17149_11_gram15_right_eq : splitChild? row17149Orientation.signs box17149_11_gram5_right 0 0 5 6 (143580538783001) true = box17149_11_gram15_right := by decide +kernel

private def box17149_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram15_left.bind (run row17149Orientation.signs 4 0xa296509692657652))).map Grid.toRows)
private def box17149_11_gram16_run0 : Option (Grid 12) := box17149_11_gram16_run0Rows.map Grid.ofRows
private theorem box17149_11_gram16_run0_eq : (box17149_11_gram15_left.bind (run row17149Orientation.signs 4 0xa296509692657652)) = box17149_11_gram16_run0 := by decide +kernel

private theorem box17149_11_gram16_run : box17149_11_gram15_left.bind (run row17149Orientation.signs 4 0xa296509692657652) = box17149_11_gram16_run0 :=
  box17149_11_gram16_run0_eq

private def box17149_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram16_run0 0 0 4 5 (59756934833212) false).map Grid.toRows)
private def box17149_11_gram16_left : Option (Grid 12) := box17149_11_gram16_leftRows.map Grid.ofRows
private theorem box17149_11_gram16_left_eq : splitChild? row17149Orientation.signs box17149_11_gram16_run0 0 0 4 5 (59756934833212) false = box17149_11_gram16_left := by decide +kernel

private def box17149_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram16_run0 0 0 4 5 (59756934833212) true).map Grid.toRows)
private def box17149_11_gram16_right : Option (Grid 12) := box17149_11_gram16_rightRows.map Grid.ofRows
private theorem box17149_11_gram16_right_eq : splitChild? row17149Orientation.signs box17149_11_gram16_run0 0 0 4 5 (59756934833212) true = box17149_11_gram16_right := by decide +kernel

private def box17149_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram16_left.bind (run row17149Orientation.signs 5 0x74a676a4402174a6a564))).map Grid.toRows)
private def box17149_11_gram17_run0 : Option (Grid 12) := box17149_11_gram17_run0Rows.map Grid.ofRows
private theorem box17149_11_gram17_run0_eq : (box17149_11_gram16_left.bind (run row17149Orientation.signs 5 0x74a676a4402174a6a564)) = box17149_11_gram17_run0 := by decide +kernel

private theorem box17149_11_gram17_run : box17149_11_gram16_left.bind (run row17149Orientation.signs 5 0x74a676a4402174a6a564) = box17149_11_gram17_run0 :=
  box17149_11_gram17_run0_eq

private def box17149_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram17_run0 0 0 5 6 (133409115803136) false).map Grid.toRows)
private def box17149_11_gram17_left : Option (Grid 12) := box17149_11_gram17_leftRows.map Grid.ofRows
private theorem box17149_11_gram17_left_eq : splitChild? row17149Orientation.signs box17149_11_gram17_run0 0 0 5 6 (133409115803136) false = box17149_11_gram17_left := by decide +kernel

private def box17149_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram17_run0 0 0 5 6 (133409115803136) true).map Grid.toRows)
private def box17149_11_gram17_right : Option (Grid 12) := box17149_11_gram17_rightRows.map Grid.ofRows
private theorem box17149_11_gram17_right_eq : splitChild? row17149Orientation.signs box17149_11_gram17_run0 0 0 5 6 (133409115803136) true = box17149_11_gram17_right := by decide +kernel

private def box17149_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram17_left.bind (run row17149Orientation.signs 32 0x82a1a271827121407130a154715440727542734251427042403121404310429674a5a2959465706576a4a5644072a5629452329074a65096a29592654265706571b476a4b754765240212140))).map Grid.toRows)
private def box17149_11_gram18_run0 : Option (Grid 12) := box17149_11_gram18_run0Rows.map Grid.ofRows
private theorem box17149_11_gram18_run0_eq : (box17149_11_gram17_left.bind (run row17149Orientation.signs 32 0x82a1a271827121407130a154715440727542734251427042403121404310429674a5a2959465706576a4a5644072a5629452329074a65096a29592654265706571b476a4b754765240212140)) = box17149_11_gram18_run0 := by decide +kernel

private def box17149_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram18_run0.bind (run row17149Orientation.signs 6 0x82a1a271827121407130a154))).map Grid.toRows)
private def box17149_11_gram18_run32 : Option (Grid 12) := box17149_11_gram18_run32Rows.map Grid.ofRows
private theorem box17149_11_gram18_run32_eq : (box17149_11_gram18_run0.bind (run row17149Orientation.signs 6 0x82a1a271827121407130a154)) = box17149_11_gram18_run32 := by decide +kernel

private theorem box17149_11_gram18_run : box17149_11_gram17_left.bind (run row17149Orientation.signs 38 0x82a1a271827121407130a154715440727542734251427042403121404310429674a5a2959465706576a4a5644072a5629452329074a65096a29592654265706571b476a4b754765240212140) = box17149_11_gram18_run32 :=
  run_from_eq row17149Orientation.signs 32 6 0x82a1a271827121407130a154715440727542734251427042403121404310429674a5a2959465706576a4a5644072a5629452329074a65096a29592654265706571b476a4b754765240212140 box17149_11_gram18_run0_eq (box17149_11_gram18_run32_eq)

def box17149_11_gram18 : Tree 12 := .close 38 0x82a1a271827121407130a154715440727542734251427042403121404310429674a5a2959465706576a4a5644072a5629452329074a65096a29592654265706571b476a4b754765240212140
private theorem box17149_11_gram18_checked : box17149_11_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box17149_11_gram18_run (by decide +kernel)

private def box17149_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram17_right.bind (run row17149Orientation.signs 32 0xa57475627642a5715140713074204287507674a54072a56275625142704284328271403121407130431074a576a43274a254715470544072a56275627342514240312140431082a7507674a576a471a4a874a2544072a5624031431074a5706576a4a25450924072a562402132902140429674a5a29594659265706576a4a564a56240212140))).map Grid.toRows)
private def box17149_11_gram19_run0 : Option (Grid 12) := box17149_11_gram19_run0Rows.map Grid.ofRows
private theorem box17149_11_gram19_run0_eq : (box17149_11_gram17_right.bind (run row17149Orientation.signs 32 0xa57475627642a5715140713074204287507674a54072a56275625142704284328271403121407130431074a576a43274a254715470544072a56275627342514240312140431082a7507674a576a471a4a874a2544072a5624031431074a5706576a4a25450924072a562402132902140429674a5a29594659265706576a4a564a56240212140)) = box17149_11_gram19_run0 := by decide +kernel

private def box17149_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram19_run0.bind (run row17149Orientation.signs 32 0xa57475627642a5715140713074204287507674a54072a56275625142704284328271403121407130431074a576a43274a254715470544072a562756273425142403121404310))).map Grid.toRows)
private def box17149_11_gram19_run32 : Option (Grid 12) := box17149_11_gram19_run32Rows.map Grid.ofRows
private theorem box17149_11_gram19_run32_eq : (box17149_11_gram19_run0.bind (run row17149Orientation.signs 32 0xa57475627642a5715140713074204287507674a54072a56275625142704284328271403121407130431074a576a43274a254715470544072a562756273425142403121404310)) = box17149_11_gram19_run32 := by decide +kernel

private def box17149_11_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram19_run32.bind (run row17149Orientation.signs 3 0xa57475627642))).map Grid.toRows)
private def box17149_11_gram19_run64 : Option (Grid 12) := box17149_11_gram19_run64Rows.map Grid.ofRows
private theorem box17149_11_gram19_run64_eq : (box17149_11_gram19_run32.bind (run row17149Orientation.signs 3 0xa57475627642)) = box17149_11_gram19_run64 := by decide +kernel

private theorem box17149_11_gram19_run : box17149_11_gram17_right.bind (run row17149Orientation.signs 67 0xa57475627642a5715140713074204287507674a54072a56275625142704284328271403121407130431074a576a43274a254715470544072a56275627342514240312140431082a7507674a576a471a4a874a2544072a5624031431074a5706576a4a25450924072a562402132902140429674a5a29594659265706576a4a564a56240212140) = box17149_11_gram19_run64 :=
  run_from_eq row17149Orientation.signs 32 35 0xa57475627642a5715140713074204287507674a54072a56275625142704284328271403121407130431074a576a43274a254715470544072a56275627342514240312140431082a7507674a576a471a4a874a2544072a5624031431074a5706576a4a25450924072a562402132902140429674a5a29594659265706576a4a564a56240212140 box17149_11_gram19_run0_eq (run_from_eq row17149Orientation.signs 32 3 0xa57475627642a5715140713074204287507674a54072a56275625142704284328271403121407130431074a576a43274a254715470544072a562756273425142403121404310 box17149_11_gram19_run32_eq (box17149_11_gram19_run64_eq))

def box17149_11_gram19 : Tree 12 := .close 67 0xa57475627642a5715140713074204287507674a54072a56275625142704284328271403121407130431074a576a43274a254715470544072a56275627342514240312140431082a7507674a576a471a4a874a2544072a5624031431074a5706576a4a25450924072a562402132902140429674a5a29594659265706576a4a564a56240212140
private theorem box17149_11_gram19_checked : box17149_11_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_11_gram19_run (by decide +kernel)

def box17149_11_gram17 : Tree 12 := .split 5 0x74a676a4402174a6a564 5 6 (133409115803136) box17149_11_gram18 box17149_11_gram19
private theorem box17149_11_gram17_checked : box17149_11_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box17149_11_gram17_run box17149_11_gram17_left_eq box17149_11_gram17_right_eq box17149_11_gram18_checked box17149_11_gram19_checked

private def box17149_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram16_right.bind (run row17149Orientation.signs 28 0xa29474a5a56240319460431071a4a294407240219460214074a5706576a44072a56274a5706576a4a294a5624021946074a6a2959465a564))).map Grid.toRows)
private def box17149_11_gram20_run0 : Option (Grid 12) := box17149_11_gram20_run0Rows.map Grid.ofRows
private theorem box17149_11_gram20_run0_eq : (box17149_11_gram16_right.bind (run row17149Orientation.signs 28 0xa29474a5a56240319460431071a4a294407240219460214074a5706576a44072a56274a5706576a4a294a5624021946074a6a2959465a564)) = box17149_11_gram20_run0 := by decide +kernel

private theorem box17149_11_gram20_run : box17149_11_gram16_right.bind (run row17149Orientation.signs 28 0xa29474a5a56240319460431071a4a294407240219460214074a5706576a44072a56274a5706576a4a294a5624021946074a6a2959465a564) = box17149_11_gram20_run0 :=
  box17149_11_gram20_run0_eq

private def box17149_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram20_run0 0 0 5 6 (133409115803136) false).map Grid.toRows)
private def box17149_11_gram20_left : Option (Grid 12) := box17149_11_gram20_leftRows.map Grid.ofRows
private theorem box17149_11_gram20_left_eq : splitChild? row17149Orientation.signs box17149_11_gram20_run0 0 0 5 6 (133409115803136) false = box17149_11_gram20_left := by decide +kernel

private def box17149_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram20_run0 0 0 5 6 (133409115803136) true).map Grid.toRows)
private def box17149_11_gram20_right : Option (Grid 12) := box17149_11_gram20_rightRows.map Grid.ofRows
private theorem box17149_11_gram20_right_eq : splitChild? row17149Orientation.signs box17149_11_gram20_run0 0 0 5 6 (133409115803136) true = box17149_11_gram20_right := by decide +kernel

private def box17149_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram20_left.bind (run row17149Orientation.signs 32 0x74a576a4a2944072a56240319460431074a5a2944072a562756240319460431074a576a4a2944072756240319460431074a576a44072a56275624031431074a5706576a4a2944072a562329042965096507674a594659265a254a5627652))).map Grid.toRows)
private def box17149_11_gram21_run0 : Option (Grid 12) := box17149_11_gram21_run0Rows.map Grid.ofRows
private theorem box17149_11_gram21_run0_eq : (box17149_11_gram20_left.bind (run row17149Orientation.signs 32 0x74a576a4a2944072a56240319460431074a5a2944072a562756240319460431074a576a4a2944072756240319460431074a576a44072a56275624031431074a5706576a4a2944072a562329042965096507674a594659265a254a5627652)) = box17149_11_gram21_run0 := by decide +kernel

private def box17149_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram21_run0.bind (run row17149Orientation.signs 15 0x74a576a4a2944072a56240319460431074a5a2944072a562756240319460))).map Grid.toRows)
private def box17149_11_gram21_run32 : Option (Grid 12) := box17149_11_gram21_run32Rows.map Grid.ofRows
private theorem box17149_11_gram21_run32_eq : (box17149_11_gram21_run0.bind (run row17149Orientation.signs 15 0x74a576a4a2944072a56240319460431074a5a2944072a562756240319460)) = box17149_11_gram21_run32 := by decide +kernel

private theorem box17149_11_gram21_run : box17149_11_gram20_left.bind (run row17149Orientation.signs 47 0x74a576a4a2944072a56240319460431074a5a2944072a562756240319460431074a576a4a2944072756240319460431074a576a44072a56275624031431074a5706576a4a2944072a562329042965096507674a594659265a254a5627652) = box17149_11_gram21_run32 :=
  run_from_eq row17149Orientation.signs 32 15 0x74a576a4a2944072a56240319460431074a5a2944072a562756240319460431074a576a4a2944072756240319460431074a576a44072a56275624031431074a5706576a4a2944072a562329042965096507674a594659265a254a5627652 box17149_11_gram21_run0_eq (box17149_11_gram21_run32_eq)

private def box17149_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram21_run32 0 0 4 5 (65467095571231) false).map Grid.toRows)
private def box17149_11_gram21_left : Option (Grid 12) := box17149_11_gram21_leftRows.map Grid.ofRows
private theorem box17149_11_gram21_left_eq : splitChild? row17149Orientation.signs box17149_11_gram21_run32 0 0 4 5 (65467095571231) false = box17149_11_gram21_left := by decide +kernel

private def box17149_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram21_run32 0 0 4 5 (65467095571231) true).map Grid.toRows)
private def box17149_11_gram21_right : Option (Grid 12) := box17149_11_gram21_rightRows.map Grid.ofRows
private theorem box17149_11_gram21_right_eq : splitChild? row17149Orientation.signs box17149_11_gram21_run32 0 0 4 5 (65467095571231) true = box17149_11_gram21_right := by decide +kernel

private def box17149_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram21_left.bind (run row17149Orientation.signs 28 0x304143707430731074a571a5a5b45174a15471544072ba6251427042403121407130431042a674a5a295a265a564b2547342704240314310))).map Grid.toRows)
private def box17149_11_gram22_run0 : Option (Grid 12) := box17149_11_gram22_run0Rows.map Grid.ofRows
private theorem box17149_11_gram22_run0_eq : (box17149_11_gram21_left.bind (run row17149Orientation.signs 28 0x304143707430731074a571a5a5b45174a15471544072ba6251427042403121407130431042a674a5a295a265a564b2547342704240314310)) = box17149_11_gram22_run0 := by decide +kernel

private theorem box17149_11_gram22_run : box17149_11_gram21_left.bind (run row17149Orientation.signs 28 0x304143707430731074a571a5a5b45174a15471544072ba6251427042403121407130431042a674a5a295a265a564b2547342704240314310) = box17149_11_gram22_run0 :=
  box17149_11_gram22_run0_eq

def box17149_11_gram22 : Tree 12 := .close 28 0x304143707430731074a571a5a5b45174a15471544072ba6251427042403121407130431042a674a5a295a265a564b2547342704240314310
private theorem box17149_11_gram22_checked : box17149_11_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box17149_11_gram22_run (by decide +kernel)

private def box17149_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram21_right.bind (run row17149Orientation.signs 32 0xa18781a571a585b451b45174a854a15484b2b18285628432a571827132405140214071307310431086a75096507674a576a4a8743274b254715484b24072a56260527342514270424031214043104296507674a5a2959465a5644072a562756240314310))).map Grid.toRows)
private def box17149_11_gram23_run0 : Option (Grid 12) := box17149_11_gram23_run0Rows.map Grid.ofRows
private theorem box17149_11_gram23_run0_eq : (box17149_11_gram21_right.bind (run row17149Orientation.signs 32 0xa18781a571a585b451b45174a854a15484b2b18285628432a571827132405140214071307310431086a75096507674a576a4a8743274b254715484b24072a56260527342514270424031214043104296507674a5a2959465a5644072a562756240314310)) = box17149_11_gram23_run0 := by decide +kernel

private def box17149_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram23_run0.bind (run row17149Orientation.signs 18 0xa18781a571a585b451b45174a854a15484b2b18285628432a57182713240514021407130))).map Grid.toRows)
private def box17149_11_gram23_run32 : Option (Grid 12) := box17149_11_gram23_run32Rows.map Grid.ofRows
private theorem box17149_11_gram23_run32_eq : (box17149_11_gram23_run0.bind (run row17149Orientation.signs 18 0xa18781a571a585b451b45174a854a15484b2b18285628432a57182713240514021407130)) = box17149_11_gram23_run32 := by decide +kernel

private theorem box17149_11_gram23_run : box17149_11_gram21_right.bind (run row17149Orientation.signs 50 0xa18781a571a585b451b45174a854a15484b2b18285628432a571827132405140214071307310431086a75096507674a576a4a8743274b254715484b24072a56260527342514270424031214043104296507674a5a2959465a5644072a562756240314310) = box17149_11_gram23_run32 :=
  run_from_eq row17149Orientation.signs 32 18 0xa18781a571a585b451b45174a854a15484b2b18285628432a571827132405140214071307310431086a75096507674a576a4a8743274b254715484b24072a56260527342514270424031214043104296507674a5a2959465a5644072a562756240314310 box17149_11_gram23_run0_eq (box17149_11_gram23_run32_eq)

def box17149_11_gram23 : Tree 12 := .close 50 0xa18781a571a585b451b45174a854a15484b2b18285628432a571827132405140214071307310431086a75096507674a576a4a8743274b254715484b24072a56260527342514270424031214043104296507674a5a2959465a5644072a562756240314310
private theorem box17149_11_gram23_checked : box17149_11_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box17149_11_gram23_run (by decide +kernel)

def box17149_11_gram21 : Tree 12 := .split 47 0x74a576a4a2944072a56240319460431074a5a2944072a562756240319460431074a576a4a2944072756240319460431074a576a44072a56275624031431074a5706576a4a2944072a562329042965096507674a594659265a254a5627652 4 5 (65467095571231) box17149_11_gram22 box17149_11_gram23
private theorem box17149_11_gram21_checked : box17149_11_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box17149_11_gram21_run box17149_11_gram21_left_eq box17149_11_gram21_right_eq box17149_11_gram22_checked box17149_11_gram23_checked

private def box17149_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram20_right.bind (run row17149Orientation.signs 32 0x4271214071307310428771545142704284328271403121407120431082a774a571a5a8743274a264705484b250924072a5627342514250424031329021404310429674a5a29594659265a5644072a56240314310))).map Grid.toRows)
private def box17149_11_gram24_run0 : Option (Grid 12) := box17149_11_gram24_run0Rows.map Grid.ofRows
private theorem box17149_11_gram24_run0_eq : (box17149_11_gram20_right.bind (run row17149Orientation.signs 32 0x4271214071307310428771545142704284328271403121407120431082a774a571a5a8743274a264705484b250924072a5627342514250424031329021404310429674a5a29594659265a5644072a56240314310)) = box17149_11_gram24_run0 := by decide +kernel

private def box17149_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram24_run0.bind (run row17149Orientation.signs 10 0x4271214071307310428771545142704284328271))).map Grid.toRows)
private def box17149_11_gram24_run32 : Option (Grid 12) := box17149_11_gram24_run32Rows.map Grid.ofRows
private theorem box17149_11_gram24_run32_eq : (box17149_11_gram24_run0.bind (run row17149Orientation.signs 10 0x4271214071307310428771545142704284328271)) = box17149_11_gram24_run32 := by decide +kernel

private theorem box17149_11_gram24_run : box17149_11_gram20_right.bind (run row17149Orientation.signs 42 0x4271214071307310428771545142704284328271403121407120431082a774a571a5a8743274a264705484b250924072a5627342514250424031329021404310429674a5a29594659265a5644072a56240314310) = box17149_11_gram24_run32 :=
  run_from_eq row17149Orientation.signs 32 10 0x4271214071307310428771545142704284328271403121407120431082a774a571a5a8743274a264705484b250924072a5627342514250424031329021404310429674a5a29594659265a5644072a56240314310 box17149_11_gram24_run0_eq (box17149_11_gram24_run32_eq)

def box17149_11_gram24 : Tree 12 := .close 42 0x4271214071307310428771545142704284328271403121407120431082a774a571a5a8743274a264705484b250924072a5627342514250424031329021404310429674a5a29594659265a5644072a56240314310
private theorem box17149_11_gram24_checked : box17149_11_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box17149_11_gram24_run (by decide +kernel)

def box17149_11_gram20 : Tree 12 := .split 28 0xa29474a5a56240319460431071a4a294407240219460214074a5706576a44072a56274a5706576a4a294a5624021946074a6a2959465a564 5 6 (133409115803136) box17149_11_gram21 box17149_11_gram24
private theorem box17149_11_gram20_checked : box17149_11_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box17149_11_gram20_run box17149_11_gram20_left_eq box17149_11_gram20_right_eq box17149_11_gram21_checked box17149_11_gram24_checked

def box17149_11_gram16 : Tree 12 := .split 4 0xa296509692657652 4 5 (59756934833212) box17149_11_gram17 box17149_11_gram20
private theorem box17149_11_gram16_checked : box17149_11_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box17149_11_gram16_run box17149_11_gram16_left_eq box17149_11_gram16_right_eq box17149_11_gram17_checked box17149_11_gram20_checked

private def box17149_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram15_right.bind (run row17149Orientation.signs 32 0x76a4764274204287407284328271403121407120431082a774a5a8743274715470434072a5627342514240312140431032104031431071a4a254705440722140507674a576a470544072a562507674a576a4a2547054a5624021214074a5a294a5624021214042965096a29594659265a564))).map Grid.toRows)
private def box17149_11_gram25_run0 : Option (Grid 12) := box17149_11_gram25_run0Rows.map Grid.ofRows
private theorem box17149_11_gram25_run0_eq : (box17149_11_gram15_right.bind (run row17149Orientation.signs 32 0x76a4764274204287407284328271403121407120431082a774a5a8743274715470434072a5627342514240312140431032104031431071a4a254705440722140507674a576a470544072a562507674a576a4a2547054a5624021214074a5a294a5624021214042965096a29594659265a564)) = box17149_11_gram25_run0 := by decide +kernel

private def box17149_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram25_run0.bind (run row17149Orientation.signs 25 0x76a4764274204287407284328271403121407120431082a774a5a8743274715470434072a562734251424031214043103210))).map Grid.toRows)
private def box17149_11_gram25_run32 : Option (Grid 12) := box17149_11_gram25_run32Rows.map Grid.ofRows
private theorem box17149_11_gram25_run32_eq : (box17149_11_gram25_run0.bind (run row17149Orientation.signs 25 0x76a4764274204287407284328271403121407120431082a774a5a8743274715470434072a562734251424031214043103210)) = box17149_11_gram25_run32 := by decide +kernel

private theorem box17149_11_gram25_run : box17149_11_gram15_right.bind (run row17149Orientation.signs 57 0x76a4764274204287407284328271403121407120431082a774a5a8743274715470434072a5627342514240312140431032104031431071a4a254705440722140507674a576a470544072a562507674a576a4a2547054a5624021214074a5a294a5624021214042965096a29594659265a564) = box17149_11_gram25_run32 :=
  run_from_eq row17149Orientation.signs 32 25 0x76a4764274204287407284328271403121407120431082a774a5a8743274715470434072a5627342514240312140431032104031431071a4a254705440722140507674a576a470544072a562507674a576a4a2547054a5624021214074a5a294a5624021214042965096a29594659265a564 box17149_11_gram25_run0_eq (box17149_11_gram25_run32_eq)

def box17149_11_gram25 : Tree 12 := .close 57 0x76a4764274204287407284328271403121407120431082a774a5a8743274715470434072a5627342514240312140431032104031431071a4a254705440722140507674a576a470544072a562507674a576a4a2547054a5624021214074a5a294a5624021214042965096a29594659265a564
private theorem box17149_11_gram25_checked : box17149_11_gram25.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box17149_11_gram25_run (by decide +kernel)

def box17149_11_gram15 : Tree 12 := .split 0 0x0 5 6 (143580538783001) box17149_11_gram16 box17149_11_gram25
private theorem box17149_11_gram15_checked : box17149_11_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_11_gram15_run box17149_11_gram15_left_eq box17149_11_gram15_right_eq box17149_11_gram16_checked box17149_11_gram25_checked

def box17149_11_gram5 : Tree 12 := .split 0 0x0 4 5 (48336613357174) box17149_11_gram6 box17149_11_gram15
private theorem box17149_11_gram5_checked : box17149_11_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_11_gram5_run box17149_11_gram5_left_eq box17149_11_gram5_right_eq box17149_11_gram6_checked box17149_11_gram15_checked

private theorem box17149_11_gram26_run : box17149_11_gram4_right.bind (run row17149Orientation.signs 0 0x0) = box17149_11_gram4_right :=
  run_from_zero row17149Orientation.signs 0 box17149_11_gram4_right

private def box17149_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram4_right 0 0 4 5 (47042443960248) false).map Grid.toRows)
private def box17149_11_gram26_left : Option (Grid 12) := box17149_11_gram26_leftRows.map Grid.ofRows
private theorem box17149_11_gram26_left_eq : splitChild? row17149Orientation.signs box17149_11_gram4_right 0 0 4 5 (47042443960248) false = box17149_11_gram26_left := by decide +kernel

private def box17149_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram4_right 0 0 4 5 (47042443960248) true).map Grid.toRows)
private def box17149_11_gram26_right : Option (Grid 12) := box17149_11_gram26_rightRows.map Grid.ofRows
private theorem box17149_11_gram26_right_eq : splitChild? row17149Orientation.signs box17149_11_gram4_right 0 0 4 5 (47042443960248) true = box17149_11_gram26_right := by decide +kernel

private def box17149_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram26_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_11_gram27_run0 : Option (Grid 12) := box17149_11_gram27_run0Rows.map Grid.ofRows
private theorem box17149_11_gram27_run0_eq : (box17149_11_gram26_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_11_gram27_run0 := by decide +kernel

private theorem box17149_11_gram27_run : box17149_11_gram26_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_11_gram27_run0 :=
  box17149_11_gram27_run0_eq

private def box17149_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram27_run0 0 0 5 6 (184266230702461) false).map Grid.toRows)
private def box17149_11_gram27_left : Option (Grid 12) := box17149_11_gram27_leftRows.map Grid.ofRows
private theorem box17149_11_gram27_left_eq : splitChild? row17149Orientation.signs box17149_11_gram27_run0 0 0 5 6 (184266230702461) false = box17149_11_gram27_left := by decide +kernel

private def box17149_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram27_run0 0 0 5 6 (184266230702461) true).map Grid.toRows)
private def box17149_11_gram27_right : Option (Grid 12) := box17149_11_gram27_rightRows.map Grid.ofRows
private theorem box17149_11_gram27_right_eq : splitChild? row17149Orientation.signs box17149_11_gram27_run0 0 0 5 6 (184266230702461) true = box17149_11_gram27_right := by decide +kernel

private def box17149_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram27_left.bind (run row17149Orientation.signs 32 0x507270527042504275a14031514071307310431051a9428774a550647154705440727542734251425042403191a021404310321051a950a9428774a5a09470549143a0724072a562754240319460431082a774a5a874a25470544072a562754251424031431050a974a5a2547054a0724072a56274a571b4b754a2547054a5624021214074a5a29484b2a562946240212140a29642965096b295b96594659265))).map Grid.toRows)
private def box17149_11_gram28_run0 : Option (Grid 12) := box17149_11_gram28_run0Rows.map Grid.ofRows
private theorem box17149_11_gram28_run0_eq : (box17149_11_gram27_left.bind (run row17149Orientation.signs 32 0x507270527042504275a14031514071307310431051a9428774a550647154705440727542734251425042403191a021404310321051a950a9428774a5a09470549143a0724072a562754240319460431082a774a5a874a25470544072a562754251424031431050a974a5a2547054a0724072a56274a571b4b754a2547054a5624021214074a5a29484b2a562946240212140a29642965096b295b96594659265)) = box17149_11_gram28_run0 := by decide +kernel

private def box17149_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram28_run0.bind (run row17149Orientation.signs 32 0x507270527042504275a14031514071307310431051a9428774a550647154705440727542734251425042403191a021404310321051a950a9428774a5a09470549143a0724072a562754240319460431082a774a5a874a25470544072a5627542))).map Grid.toRows)
private def box17149_11_gram28_run32 : Option (Grid 12) := box17149_11_gram28_run32Rows.map Grid.ofRows
private theorem box17149_11_gram28_run32_eq : (box17149_11_gram28_run0.bind (run row17149Orientation.signs 32 0x507270527042504275a14031514071307310431051a9428774a550647154705440727542734251425042403191a021404310321051a950a9428774a5a09470549143a0724072a562754240319460431082a774a5a874a25470544072a5627542)) = box17149_11_gram28_run32 := by decide +kernel

private def box17149_11_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram28_run32.bind (run row17149Orientation.signs 16 0x507270527042504275a14031514071307310431051a9428774a5506471547054))).map Grid.toRows)
private def box17149_11_gram28_run64 : Option (Grid 12) := box17149_11_gram28_run64Rows.map Grid.ofRows
private theorem box17149_11_gram28_run64_eq : (box17149_11_gram28_run32.bind (run row17149Orientation.signs 16 0x507270527042504275a14031514071307310431051a9428774a5506471547054)) = box17149_11_gram28_run64 := by decide +kernel

private theorem box17149_11_gram28_run : box17149_11_gram27_left.bind (run row17149Orientation.signs 80 0x507270527042504275a14031514071307310431051a9428774a550647154705440727542734251425042403191a021404310321051a950a9428774a5a09470549143a0724072a562754240319460431082a774a5a874a25470544072a562754251424031431050a974a5a2547054a0724072a56274a571b4b754a2547054a5624021214074a5a29484b2a562946240212140a29642965096b295b96594659265) = box17149_11_gram28_run64 :=
  run_from_eq row17149Orientation.signs 32 48 0x507270527042504275a14031514071307310431051a9428774a550647154705440727542734251425042403191a021404310321051a950a9428774a5a09470549143a0724072a562754240319460431082a774a5a874a25470544072a562754251424031431050a974a5a2547054a0724072a56274a571b4b754a2547054a5624021214074a5a29484b2a562946240212140a29642965096b295b96594659265 box17149_11_gram28_run0_eq (run_from_eq row17149Orientation.signs 32 16 0x507270527042504275a14031514071307310431051a9428774a550647154705440727542734251425042403191a021404310321051a950a9428774a5a09470549143a0724072a562754240319460431082a774a5a874a25470544072a5627542 box17149_11_gram28_run32_eq (box17149_11_gram28_run64_eq))

def box17149_11_gram28 : Tree 12 := .close 80 0x507270527042504275a14031514071307310431051a9428774a550647154705440727542734251425042403191a021404310321051a950a9428774a5a09470549143a0724072a562754240319460431082a774a5a874a25470544072a562754251424031431050a974a5a2547054a0724072a56274a571b4b754a2547054a5624021214074a5a29484b2a562946240212140a29642965096b295b96594659265
private theorem box17149_11_gram28_checked : box17149_11_gram28.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box17149_11_gram28_run (by decide +kernel)

private def box17149_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram27_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_11_gram29_run0 : Option (Grid 12) := box17149_11_gram29_run0Rows.map Grid.ofRows
private theorem box17149_11_gram29_run0_eq : (box17149_11_gram27_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_11_gram29_run0 := by decide +kernel

private theorem box17149_11_gram29_run : box17149_11_gram27_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_11_gram29_run0 :=
  box17149_11_gram29_run0_eq

def box17149_11_gram29 : Tree 12 := .close 1 0x6054
private theorem box17149_11_gram29_checked : box17149_11_gram29.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box17149_11_gram29_run (by decide +kernel)

def box17149_11_gram27 : Tree 12 := .split 1 0xa564 5 6 (184266230702461) box17149_11_gram28 box17149_11_gram29
private theorem box17149_11_gram27_checked : box17149_11_gram27.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box17149_11_gram27_run box17149_11_gram27_left_eq box17149_11_gram27_right_eq box17149_11_gram28_checked box17149_11_gram29_checked

private def box17149_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram26_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_11_gram30_run0 : Option (Grid 12) := box17149_11_gram30_run0Rows.map Grid.ofRows
private theorem box17149_11_gram30_run0_eq : (box17149_11_gram26_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_11_gram30_run0 := by decide +kernel

private theorem box17149_11_gram30_run : box17149_11_gram26_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_11_gram30_run0 :=
  box17149_11_gram30_run0_eq

def box17149_11_gram30 : Tree 12 := .close 1 0x6054
private theorem box17149_11_gram30_checked : box17149_11_gram30.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box17149_11_gram30_run (by decide +kernel)

def box17149_11_gram26 : Tree 12 := .split 0 0x0 4 5 (47042443960248) box17149_11_gram27 box17149_11_gram30
private theorem box17149_11_gram26_checked : box17149_11_gram26.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_11_gram26_run box17149_11_gram26_left_eq box17149_11_gram26_right_eq box17149_11_gram27_checked box17149_11_gram30_checked

def box17149_11_gram4 : Tree 12 := .split 0 0x0 5 6 (163923384742731) box17149_11_gram5 box17149_11_gram26
theorem box17149_11_gram4_checked : box17149_11_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_11_gram4_run box17149_11_gram4_left_eq box17149_11_gram4_right_eq box17149_11_gram5_checked box17149_11_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
