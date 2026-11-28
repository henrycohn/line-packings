module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1113_left.bind (run row17503Orientation.signs 8 0x91a454a1a941903153a891a451a49381a371a94191a851a882a5718387a1))).map Grid.toRows)
private def box17503_12_gram1114_run0 : Option (Grid 11) := box17503_12_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1114_run0_eq : (box17503_12_gram1113_left.bind (run row17503Orientation.signs 8 0x91a454a1a941903153a891a451a49381a371a94191a851a882a5718387a1)) = box17503_12_gram1114_run0 := by decide +kernel

private def box17503_12_gram1114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1114_run0.bind (run row17503Orientation.signs 7 0x91a454a1a941903153a891a451a4))).map Grid.toRows)
private def box17503_12_gram1114_run8 : Option (Grid 11) := box17503_12_gram1114_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1114_run8_eq : (box17503_12_gram1114_run0.bind (run row17503Orientation.signs 7 0x91a454a1a941903153a891a451a4)) = box17503_12_gram1114_run8 := by decide +kernel

private theorem box17503_12_gram1114_run : box17503_12_gram1113_left.bind (run row17503Orientation.signs 15 0x91a454a1a941903153a891a451a49381a371a94191a851a882a5718387a1) = box17503_12_gram1114_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a454a1a941903153a891a451a49381a371a94191a851a882a5718387a1 box17503_12_gram1114_run0_eq (box17503_12_gram1114_run8_eq)

private def box17503_12_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1114_run8 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1114_left : Option (Grid 11) := box17503_12_gram1114_leftRows.map Grid.ofRows
private theorem box17503_12_gram1114_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1114_run8 0 0 1 8 (127412003606019) false = box17503_12_gram1114_left := by decide +kernel

private def box17503_12_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1114_run8 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1114_right : Option (Grid 11) := box17503_12_gram1114_rightRows.map Grid.ofRows
private theorem box17503_12_gram1114_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1114_run8 0 0 1 8 (127412003606019) true = box17503_12_gram1114_right := by decide +kernel

private def box17503_12_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1114_left.bind (run row17503Orientation.signs 6 0x50434381408184a1a0818031))).map Grid.toRows)
private def box17503_12_gram1115_run0 : Option (Grid 11) := box17503_12_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1115_run0_eq : (box17503_12_gram1114_left.bind (run row17503Orientation.signs 6 0x50434381408184a1a0818031)) = box17503_12_gram1115_run0 := by decide +kernel

private theorem box17503_12_gram1115_run : box17503_12_gram1114_left.bind (run row17503Orientation.signs 6 0x50434381408184a1a0818031) = box17503_12_gram1115_run0 :=
  box17503_12_gram1115_run0_eq

private def box17503_12_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1115_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1115_left : Option (Grid 11) := box17503_12_gram1115_leftRows.map Grid.ofRows
private theorem box17503_12_gram1115_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1115_run0 0 0 1 10 (162524551325042) false = box17503_12_gram1115_left := by decide +kernel

private def box17503_12_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1115_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1115_right : Option (Grid 11) := box17503_12_gram1115_rightRows.map Grid.ofRows
private theorem box17503_12_gram1115_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1115_run0 0 0 1 10 (162524551325042) true = box17503_12_gram1115_right := by decide +kernel

private def box17503_12_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1115_left.bind (run row17503Orientation.signs 8 0x84906194908164a991a484a1a941a031))).map Grid.toRows)
private def box17503_12_gram1116_run0 : Option (Grid 11) := box17503_12_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1116_run0_eq : (box17503_12_gram1115_left.bind (run row17503Orientation.signs 8 0x84906194908164a991a484a1a941a031)) = box17503_12_gram1116_run0 := by decide +kernel

private theorem box17503_12_gram1116_run : box17503_12_gram1115_left.bind (run row17503Orientation.signs 8 0x84906194908164a991a484a1a941a031) = box17503_12_gram1116_run0 :=
  box17503_12_gram1116_run0_eq

private def box17503_12_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1116_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram1116_left : Option (Grid 11) := box17503_12_gram1116_leftRows.map Grid.ofRows
private theorem box17503_12_gram1116_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1116_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram1116_left := by decide +kernel

private def box17503_12_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1116_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram1116_right : Option (Grid 11) := box17503_12_gram1116_rightRows.map Grid.ofRows
private theorem box17503_12_gram1116_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1116_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram1116_right := by decide +kernel

private def box17503_12_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1116_left.bind (run row17503Orientation.signs 8 0xa085506260818671657161a950a85198a098619460849081a941648095a891a495a360528671a94175a891a861a850a8a09891a4718387a184a1a981a081))).map Grid.toRows)
private def box17503_12_gram1117_run0 : Option (Grid 11) := box17503_12_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1117_run0_eq : (box17503_12_gram1116_left.bind (run row17503Orientation.signs 8 0xa085506260818671657161a950a85198a098619460849081a941648095a891a495a360528671a94175a891a861a850a8a09891a4718387a184a1a981a081)) = box17503_12_gram1117_run0 := by decide +kernel

private def box17503_12_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1117_run0.bind (run row17503Orientation.signs 8 0xa085506260818671657161a950a85198a098619460849081a941648095a891a495a360528671a94175a891a861a8))).map Grid.toRows)
private def box17503_12_gram1117_run8 : Option (Grid 11) := box17503_12_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1117_run8_eq : (box17503_12_gram1117_run0.bind (run row17503Orientation.signs 8 0xa085506260818671657161a950a85198a098619460849081a941648095a891a495a360528671a94175a891a861a8)) = box17503_12_gram1117_run8 := by decide +kernel

private def box17503_12_gram1117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1117_run8.bind (run row17503Orientation.signs 8 0xa085506260818671657161a950a85198a098619460849081a941648095a8))).map Grid.toRows)
private def box17503_12_gram1117_run16 : Option (Grid 11) := box17503_12_gram1117_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1117_run16_eq : (box17503_12_gram1117_run8.bind (run row17503Orientation.signs 8 0xa085506260818671657161a950a85198a098619460849081a941648095a8)) = box17503_12_gram1117_run16 := by decide +kernel

private def box17503_12_gram1117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1117_run16.bind (run row17503Orientation.signs 7 0xa085506260818671657161a950a8))).map Grid.toRows)
private def box17503_12_gram1117_run24 : Option (Grid 11) := box17503_12_gram1117_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1117_run24_eq : (box17503_12_gram1117_run16.bind (run row17503Orientation.signs 7 0xa085506260818671657161a950a8)) = box17503_12_gram1117_run24 := by decide +kernel

private theorem box17503_12_gram1117_run : box17503_12_gram1116_left.bind (run row17503Orientation.signs 31 0xa085506260818671657161a950a85198a098619460849081a941648095a891a495a360528671a94175a891a861a850a8a09891a4718387a184a1a981a081) = box17503_12_gram1117_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa085506260818671657161a950a85198a098619460849081a941648095a891a495a360528671a94175a891a861a850a8a09891a4718387a184a1a981a081 box17503_12_gram1117_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa085506260818671657161a950a85198a098619460849081a941648095a891a495a360528671a94175a891a861a8 box17503_12_gram1117_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa085506260818671657161a950a85198a098619460849081a941648095a8 box17503_12_gram1117_run16_eq (box17503_12_gram1117_run24_eq)))

def box17503_12_gram1117 : Tree 11 := .close 31 0xa085506260818671657161a950a85198a098619460849081a941648095a891a495a360528671a94175a891a861a850a8a09891a4718387a184a1a981a081
private theorem box17503_12_gram1117_checked : box17503_12_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1116_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1117_run (by decide +kernel)

private def box17503_12_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1116_right.bind (run row17503Orientation.signs 8 0x91a4619464a96052a94153a891a850a8))).map Grid.toRows)
private def box17503_12_gram1118_run0 : Option (Grid 11) := box17503_12_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1118_run0_eq : (box17503_12_gram1116_right.bind (run row17503Orientation.signs 8 0x91a4619464a96052a94153a891a850a8)) = box17503_12_gram1118_run0 := by decide +kernel

private theorem box17503_12_gram1118_run : box17503_12_gram1116_right.bind (run row17503Orientation.signs 8 0x91a4619464a96052a94153a891a850a8) = box17503_12_gram1118_run0 :=
  box17503_12_gram1118_run0_eq

private def box17503_12_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1118_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1118_left : Option (Grid 11) := box17503_12_gram1118_leftRows.map Grid.ofRows
private theorem box17503_12_gram1118_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1118_run0 0 0 1 8 (115346340908974) false = box17503_12_gram1118_left := by decide +kernel

private def box17503_12_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1118_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1118_right : Option (Grid 11) := box17503_12_gram1118_rightRows.map Grid.ofRows
private theorem box17503_12_gram1118_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1118_run0 0 0 1 8 (115346340908974) true = box17503_12_gram1118_right := by decide +kernel

private def box17503_12_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1118_left.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081867142518490a98064802150612053a851a850a85198a098608495a354a384a1a38193814381a0819081408186718031))).map Grid.toRows)
private def box17503_12_gram1119_run0 : Option (Grid 11) := box17503_12_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1119_run0_eq : (box17503_12_gram1118_left.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081867142518490a98064802150612053a851a850a85198a098608495a354a384a1a38193814381a0819081408186718031)) = box17503_12_gram1119_run0 := by decide +kernel

private def box17503_12_gram1119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1119_run0.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081867142518490a98064802150612053a851a850a85198a098608495a354a384a1))).map Grid.toRows)
private def box17503_12_gram1119_run8 : Option (Grid 11) := box17503_12_gram1119_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1119_run8_eq : (box17503_12_gram1119_run0.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081867142518490a98064802150612053a851a850a85198a098608495a354a384a1)) = box17503_12_gram1119_run8 := by decide +kernel

private def box17503_12_gram1119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1119_run8.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081867142518490a98064802150612053a8))).map Grid.toRows)
private def box17503_12_gram1119_run16 : Option (Grid 11) := box17503_12_gram1119_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1119_run16_eq : (box17503_12_gram1119_run8.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081867142518490a98064802150612053a8)) = box17503_12_gram1119_run16 := by decide +kernel

private def box17503_12_gram1119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1119_run16.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081))).map Grid.toRows)
private def box17503_12_gram1119_run24 : Option (Grid 11) := box17503_12_gram1119_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1119_run24_eq : (box17503_12_gram1119_run16.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081)) = box17503_12_gram1119_run24 := by decide +kernel

private def box17503_12_gram1119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1119_run24.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671a2516480428021804250215065206120))).map Grid.toRows)
private def box17503_12_gram1119_run32 : Option (Grid 11) := box17503_12_gram1119_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1119_run32_eq : (box17503_12_gram1119_run24.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671a2516480428021804250215065206120)) = box17503_12_gram1119_run32 := by decide +kernel

private def box17503_12_gram1119_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1119_run32.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671))).map Grid.toRows)
private def box17503_12_gram1119_run40 : Option (Grid 11) := box17503_12_gram1119_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1119_run40_eq : (box17503_12_gram1119_run32.bind (run row17503Orientation.signs 8 0x9621928091806180218092408240613084204296619460949062605292a190818671)) = box17503_12_gram1119_run40 := by decide +kernel

private def box17503_12_gram1119_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1119_run40.bind (run row17503Orientation.signs 8 0x962192809180618021809240824061308420))).map Grid.toRows)
private def box17503_12_gram1119_run48 : Option (Grid 11) := box17503_12_gram1119_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1119_run48_eq : (box17503_12_gram1119_run40.bind (run row17503Orientation.signs 8 0x962192809180618021809240824061308420)) = box17503_12_gram1119_run48 := by decide +kernel

private def box17503_12_gram1119_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1119_run48.bind (run row17503Orientation.signs 1 0x9621))).map Grid.toRows)
private def box17503_12_gram1119_run56 : Option (Grid 11) := box17503_12_gram1119_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1119_run56_eq : (box17503_12_gram1119_run48.bind (run row17503Orientation.signs 1 0x9621)) = box17503_12_gram1119_run56 := by decide +kernel

private theorem box17503_12_gram1119_run : box17503_12_gram1118_left.bind (run row17503Orientation.signs 57 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081867142518490a98064802150612053a851a850a85198a098608495a354a384a1a38193814381a0819081408186718031) = box17503_12_gram1119_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081867142518490a98064802150612053a851a850a85198a098608495a354a384a1a38193814381a0819081408186718031 box17503_12_gram1119_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081867142518490a98064802150612053a851a850a85198a098608495a354a384a1 box17503_12_gram1119_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081867142518490a98064802150612053a8 box17503_12_gram1119_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081 box17503_12_gram1119_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x9621928091806180218092408240613084204296619460949062605292a190818671a2516480428021804250215065206120 box17503_12_gram1119_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x9621928091806180218092408240613084204296619460949062605292a190818671 box17503_12_gram1119_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x962192809180618021809240824061308420 box17503_12_gram1119_run48_eq (box17503_12_gram1119_run56_eq)))))))

def box17503_12_gram1119 : Tree 11 := .close 57 0x9621928091806180218092408240613084204296619460949062605292a190818671a251648042802180425021506520612050a891a46194608442536052a0814081867142518490a98064802150612053a851a850a85198a098608495a354a384a1a38193814381a0819081408186718031
private theorem box17503_12_gram1119_checked : box17503_12_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1118_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1119_run (by decide +kernel)

private def box17503_12_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1118_right.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a94184906480215075a853a891a851a850a85198a09886a791a495a354a3718387a184a1a981a38193814381a081908140818031))).map Grid.toRows)
private def box17503_12_gram1120_run0 : Option (Grid 11) := box17503_12_gram1120_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1120_run0_eq : (box17503_12_gram1118_right.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a94184906480215075a853a891a851a850a85198a09886a791a495a354a3718387a184a1a981a38193814381a081908140818031)) = box17503_12_gram1120_run0 := by decide +kernel

private def box17503_12_gram1120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1120_run0.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a94184906480215075a853a891a851a850a85198a09886a791a495a354a3718387a184a1))).map Grid.toRows)
private def box17503_12_gram1120_run8 : Option (Grid 11) := box17503_12_gram1120_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1120_run8_eq : (box17503_12_gram1120_run0.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a94184906480215075a853a891a851a850a85198a09886a791a495a354a3718387a184a1)) = box17503_12_gram1120_run8 := by decide +kernel

private def box17503_12_gram1120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1120_run8.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a94184906480215075a853a891a851a850a85198))).map Grid.toRows)
private def box17503_12_gram1120_run16 : Option (Grid 11) := box17503_12_gram1120_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1120_run16_eq : (box17503_12_gram1120_run8.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a94184906480215075a853a891a851a850a85198)) = box17503_12_gram1120_run16 := by decide +kernel

private def box17503_12_gram1120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1120_run16.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a9418490))).map Grid.toRows)
private def box17503_12_gram1120_run24 : Option (Grid 11) := box17503_12_gram1120_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1120_run24_eq : (box17503_12_gram1120_run16.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a9418490)) = box17503_12_gram1120_run24 := by decide +kernel

private def box17503_12_gram1120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1120_run24.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194))).map Grid.toRows)
private def box17503_12_gram1120_run32 : Option (Grid 11) := box17503_12_gram1120_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1120_run32_eq : (box17503_12_gram1120_run24.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194)) = box17503_12_gram1120_run32 := by decide +kernel

private def box17503_12_gram1120_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1120_run32.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a251))).map Grid.toRows)
private def box17503_12_gram1120_run40 : Option (Grid 11) := box17503_12_gram1120_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1120_run40_eq : (box17503_12_gram1120_run32.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605292a1938190816081408186716571a251)) = box17503_12_gram1120_run40 := by decide +kernel

private def box17503_12_gram1120_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1120_run40.bind (run row17503Orientation.signs 7 0x2096609492a34093a25390626052))).map Grid.toRows)
private def box17503_12_gram1120_run48 : Option (Grid 11) := box17503_12_gram1120_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1120_run48_eq : (box17503_12_gram1120_run40.bind (run row17503Orientation.signs 7 0x2096609492a34093a25390626052)) = box17503_12_gram1120_run48 := by decide +kernel

private theorem box17503_12_gram1120_run : box17503_12_gram1118_right.bind (run row17503Orientation.signs 55 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a94184906480215075a853a891a851a850a85198a09886a791a495a354a3718387a184a1a981a38193814381a081908140818031) = box17503_12_gram1120_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a94184906480215075a853a891a851a850a85198a09886a791a495a354a3718387a184a1a981a38193814381a081908140818031 box17503_12_gram1120_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a94184906480215075a853a891a851a850a85198a09886a791a495a354a3718387a184a1 box17503_12_gram1120_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a94184906480215075a853a891a851a850a85198 box17503_12_gram1120_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a9418490 box17503_12_gram1120_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194 box17503_12_gram1120_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x2096609492a34093a2539062605292a1938190816081408186716571a251 box17503_12_gram1120_run40_eq (box17503_12_gram1120_run48_eq))))))

def box17503_12_gram1120 : Tree 11 := .close 55 0x2096609492a34093a2539062605292a1938190816081408186716571a25184906480215065206120321091a46194608450436052438190814081a94184906480215075a853a891a851a850a85198a09886a791a495a354a3718387a184a1a981a38193814381a081908140818031
private theorem box17503_12_gram1120_checked : box17503_12_gram1120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1118_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1120_run (by decide +kernel)

def box17503_12_gram1118 : Tree 11 := .split 8 0x91a4619464a96052a94153a891a850a8 1 8 (115346340908974) box17503_12_gram1119 box17503_12_gram1120
private theorem box17503_12_gram1118_checked : box17503_12_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1116_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1118_run box17503_12_gram1118_left_eq box17503_12_gram1118_right_eq box17503_12_gram1119_checked box17503_12_gram1120_checked

def box17503_12_gram1116 : Tree 11 := .split 8 0x84906194908164a991a484a1a941a031 8 10 (-137670265682879) box17503_12_gram1117 box17503_12_gram1118
private theorem box17503_12_gram1116_checked : box17503_12_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1115_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1116_run box17503_12_gram1116_left_eq box17503_12_gram1116_right_eq box17503_12_gram1117_checked box17503_12_gram1118_checked

private def box17503_12_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1115_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296938192714251a9416480519891a495a354a360528491978193814381a94191a850a886a791a4718387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_12_gram1121_run0 : Option (Grid 11) := box17503_12_gram1121_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1121_run0_eq : (box17503_12_gram1115_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296938192714251a9416480519891a495a354a360528491978193814381a94191a850a886a791a4718387a184a140a1a981a081a371a031)) = box17503_12_gram1121_run0 := by decide +kernel

private def box17503_12_gram1121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1121_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296938192714251a9416480519891a495a354a360528491978193814381a94191a850a886a791a4))).map Grid.toRows)
private def box17503_12_gram1121_run8 : Option (Grid 11) := box17503_12_gram1121_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1121_run8_eq : (box17503_12_gram1121_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296938192714251a9416480519891a495a354a360528491978193814381a94191a850a886a791a4)) = box17503_12_gram1121_run8 := by decide +kernel

private def box17503_12_gram1121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1121_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296938192714251a9416480519891a495a354a360528491))).map Grid.toRows)
private def box17503_12_gram1121_run16 : Option (Grid 11) := box17503_12_gram1121_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1121_run16_eq : (box17503_12_gram1121_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296938192714251a9416480519891a495a354a360528491)) = box17503_12_gram1121_run16 := by decide +kernel

private def box17503_12_gram1121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1121_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296938192714251))).map Grid.toRows)
private def box17503_12_gram1121_run24 : Option (Grid 11) := box17503_12_gram1121_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1121_run24_eq : (box17503_12_gram1121_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296938192714251)) = box17503_12_gram1121_run24 := by decide +kernel

private def box17503_12_gram1121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1121_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_12_gram1121_run32 : Option (Grid 11) := box17503_12_gram1121_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1121_run32_eq : (box17503_12_gram1121_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_12_gram1121_run32 := by decide +kernel

private theorem box17503_12_gram1121_run : box17503_12_gram1115_right.bind (run row17503Orientation.signs 33 0x312032a921a9a28582404296938192714251a9416480519891a495a354a360528491978193814381a94191a850a886a791a4718387a184a140a1a981a081a371a031) = box17503_12_gram1121_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312032a921a9a28582404296938192714251a9416480519891a495a354a360528491978193814381a94191a850a886a791a4718387a184a140a1a981a081a371a031 box17503_12_gram1121_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a921a9a28582404296938192714251a9416480519891a495a354a360528491978193814381a94191a850a886a791a4 box17503_12_gram1121_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a921a9a28582404296938192714251a9416480519891a495a354a360528491 box17503_12_gram1121_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a921a9a28582404296938192714251 box17503_12_gram1121_run24_eq (box17503_12_gram1121_run32_eq))))

def box17503_12_gram1121 : Tree 11 := .close 33 0x312032a921a9a28582404296938192714251a9416480519891a495a354a360528491978193814381a94191a850a886a791a4718387a184a140a1a981a081a371a031
private theorem box17503_12_gram1121_checked : box17503_12_gram1121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1115_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1121_run (by decide +kernel)

def box17503_12_gram1115 : Tree 11 := .split 6 0x50434381408184a1a0818031 1 10 (162524551325042) box17503_12_gram1116 box17503_12_gram1121
private theorem box17503_12_gram1115_checked : box17503_12_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1114_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1115_run box17503_12_gram1115_left_eq box17503_12_gram1115_right_eq box17503_12_gram1116_checked box17503_12_gram1121_checked

private def box17503_12_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1114_right.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a993a853a8519891a4a1946194508495a354a340a18491a39143919381a94164a975a891a891a4718387a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram1122_run0 : Option (Grid 11) := box17503_12_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1122_run0_eq : (box17503_12_gram1114_right.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a993a853a8519891a4a1946194508495a354a340a18491a39143919381a94164a975a891a891a4718387a1a981a0818031)) = box17503_12_gram1122_run0 := by decide +kernel

private def box17503_12_gram1122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1122_run0.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a993a853a8519891a4a1946194508495a354a340a18491a39143919381a94164a9))).map Grid.toRows)
private def box17503_12_gram1122_run8 : Option (Grid 11) := box17503_12_gram1122_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1122_run8_eq : (box17503_12_gram1122_run0.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a993a853a8519891a4a1946194508495a354a340a18491a39143919381a94164a9)) = box17503_12_gram1122_run8 := by decide +kernel

private def box17503_12_gram1122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1122_run8.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a993a853a8519891a4a1946194508495a3))).map Grid.toRows)
private def box17503_12_gram1122_run16 : Option (Grid 11) := box17503_12_gram1122_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1122_run16_eq : (box17503_12_gram1122_run8.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a993a853a8519891a4a1946194508495a3)) = box17503_12_gram1122_run16 := by decide +kernel

private def box17503_12_gram1122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1122_run16.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a9))).map Grid.toRows)
private def box17503_12_gram1122_run24 : Option (Grid 11) := box17503_12_gram1122_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1122_run24_eq : (box17503_12_gram1122_run16.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a9)) = box17503_12_gram1122_run24 := by decide +kernel

private def box17503_12_gram1122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1122_run24.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084508495a354a3605284a1a39143919381))).map Grid.toRows)
private def box17503_12_gram1122_run32 : Option (Grid 11) := box17503_12_gram1122_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1122_run32_eq : (box17503_12_gram1122_run24.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084508495a354a3605284a1a39143919381)) = box17503_12_gram1122_run32 := by decide +kernel

private def box17503_12_gram1122_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1122_run32.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084))).map Grid.toRows)
private def box17503_12_gram1122_run40 : Option (Grid 11) := box17503_12_gram1122_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1122_run40_eq : (box17503_12_gram1122_run32.bind (run row17503Orientation.signs 8 0x6052608165718690618061306310519861946084)) = box17503_12_gram1122_run40 := by decide +kernel

private def box17503_12_gram1122_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1122_run40.bind (run row17503Orientation.signs 2 0x60526081))).map Grid.toRows)
private def box17503_12_gram1122_run48 : Option (Grid 11) := box17503_12_gram1122_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1122_run48_eq : (box17503_12_gram1122_run40.bind (run row17503Orientation.signs 2 0x60526081)) = box17503_12_gram1122_run48 := by decide +kernel

private theorem box17503_12_gram1122_run : box17503_12_gram1114_right.bind (run row17503Orientation.signs 50 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a993a853a8519891a4a1946194508495a354a340a18491a39143919381a94164a975a891a891a4718387a1a981a0818031) = box17503_12_gram1122_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a993a853a8519891a4a1946194508495a354a340a18491a39143919381a94164a975a891a891a4718387a1a981a0818031 box17503_12_gram1122_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a993a853a8519891a4a1946194508495a354a340a18491a39143919381a94164a9 box17503_12_gram1122_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a993a853a8519891a4a1946194508495a3 box17503_12_gram1122_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a9 box17503_12_gram1122_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x6052608165718690618061306310519861946084508495a354a3605284a1a39143919381 box17503_12_gram1122_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x6052608165718690618061306310519861946084 box17503_12_gram1122_run40_eq (box17503_12_gram1122_run48_eq))))))

def box17503_12_gram1122 : Tree 11 := .close 50 0x6052608165718690618061306310519861946084508495a354a3605284a1a391439193814081867165716371a941903164a961a993a853a8519891a4a1946194508495a354a340a18491a39143919381a94164a975a891a891a4718387a1a981a0818031
private theorem box17503_12_gram1122_checked : box17503_12_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1114_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1122_run (by decide +kernel)

def box17503_12_gram1114 : Tree 11 := .split 15 0x91a454a1a941903153a891a451a49381a371a94191a851a882a5718387a1 1 8 (127412003606019) box17503_12_gram1115 box17503_12_gram1122
theorem box17503_12_gram1114_checked : box17503_12_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1113_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1114_run box17503_12_gram1114_left_eq box17503_12_gram1114_right_eq box17503_12_gram1115_checked box17503_12_gram1122_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
