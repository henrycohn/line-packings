module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.Bounds

/-! # Gram checks for row 27785 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram0_left.bind (run row27785Orientation.signs 4 0x4287b18464814381))).map Grid.toRows)
private def box27785_8_gram1_run0 : Option (Grid 12) := box27785_8_gram1_run0Rows.map Grid.ofRows
private theorem box27785_8_gram1_run0_eq : (box27785_8_gram0_left.bind (run row27785Orientation.signs 4 0x4287b18464814381)) = box27785_8_gram1_run0 := by decide +kernel

private theorem box27785_8_gram1_run : box27785_8_gram0_left.bind (run row27785Orientation.signs 4 0x4287b18464814381) = box27785_8_gram1_run0 :=
  box27785_8_gram1_run0_eq

private def box27785_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram1_run0 0 0 3 4 (93421402401687) false).map Grid.toRows)
private def box27785_8_gram1_left : Option (Grid 12) := box27785_8_gram1_leftRows.map Grid.ofRows
private theorem box27785_8_gram1_left_eq : splitChild? row27785Orientation.signs box27785_8_gram1_run0 0 0 3 4 (93421402401687) false = box27785_8_gram1_left := by decide +kernel

private def box27785_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram1_run0 0 0 3 4 (93421402401687) true).map Grid.toRows)
private def box27785_8_gram1_right : Option (Grid 12) := box27785_8_gram1_rightRows.map Grid.ofRows
private theorem box27785_8_gram1_right_eq : splitChild? row27785Orientation.signs box27785_8_gram1_run0 0 0 3 4 (93421402401687) true = box27785_8_gram1_right := by decide +kernel

private def box27785_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram1_left.bind (run row27785Orientation.signs 8 0xa095b1939541b3849143504354a35431))).map Grid.toRows)
private def box27785_8_gram2_run0 : Option (Grid 12) := box27785_8_gram2_run0Rows.map Grid.ofRows
private theorem box27785_8_gram2_run0_eq : (box27785_8_gram1_left.bind (run row27785Orientation.signs 8 0xa095b1939541b3849143504354a35431)) = box27785_8_gram2_run0 := by decide +kernel

private theorem box27785_8_gram2_run : box27785_8_gram1_left.bind (run row27785Orientation.signs 8 0xa095b1939541b3849143504354a35431) = box27785_8_gram2_run0 :=
  box27785_8_gram2_run0_eq

private def box27785_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram2_run0 0 0 4 8 (-137548431925498) false).map Grid.toRows)
private def box27785_8_gram2_left : Option (Grid 12) := box27785_8_gram2_leftRows.map Grid.ofRows
private theorem box27785_8_gram2_left_eq : splitChild? row27785Orientation.signs box27785_8_gram2_run0 0 0 4 8 (-137548431925498) false = box27785_8_gram2_left := by decide +kernel

private def box27785_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram2_run0 0 0 4 8 (-137548431925498) true).map Grid.toRows)
private def box27785_8_gram2_right : Option (Grid 12) := box27785_8_gram2_rightRows.map Grid.ofRows
private theorem box27785_8_gram2_right_eq : splitChild? row27785Orientation.signs box27785_8_gram2_run0 0 0 4 8 (-137548431925498) true = box27785_8_gram2_right := by decide +kernel

private def box27785_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184))).map Grid.toRows)
private def box27785_8_gram3_run0 : Option (Grid 12) := box27785_8_gram3_run0Rows.map Grid.ofRows
private theorem box27785_8_gram3_run0_eq : (box27785_8_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184)) = box27785_8_gram3_run0 := by decide +kernel

private theorem box27785_8_gram3_run : box27785_8_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184) = box27785_8_gram3_run0 :=
  box27785_8_gram3_run0_eq

def box27785_8_gram3 : Tree 12 := .close 3 0x93b1b384b184
private theorem box27785_8_gram3_checked : box27785_8_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram3_run (by decide +kernel)

private def box27785_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram2_right.bind (run row27785Orientation.signs 3 0xb57175a4a784))).map Grid.toRows)
private def box27785_8_gram4_run0 : Option (Grid 12) := box27785_8_gram4_run0Rows.map Grid.ofRows
private theorem box27785_8_gram4_run0_eq : (box27785_8_gram2_right.bind (run row27785Orientation.signs 3 0xb57175a4a784)) = box27785_8_gram4_run0 := by decide +kernel

private theorem box27785_8_gram4_run : box27785_8_gram2_right.bind (run row27785Orientation.signs 3 0xb57175a4a784) = box27785_8_gram4_run0 :=
  box27785_8_gram4_run0_eq

private def box27785_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram4_run0 0 0 3 4 (71407814106994) false).map Grid.toRows)
private def box27785_8_gram4_left : Option (Grid 12) := box27785_8_gram4_leftRows.map Grid.ofRows
private theorem box27785_8_gram4_left_eq : splitChild? row27785Orientation.signs box27785_8_gram4_run0 0 0 3 4 (71407814106994) false = box27785_8_gram4_left := by decide +kernel

private def box27785_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram4_run0 0 0 3 4 (71407814106994) true).map Grid.toRows)
private def box27785_8_gram4_right : Option (Grid 12) := box27785_8_gram4_rightRows.map Grid.ofRows
private theorem box27785_8_gram4_right_eq : splitChild? row27785Orientation.signs box27785_8_gram4_run0 0 0 3 4 (71407814106994) true = box27785_8_gram4_right := by decide +kernel

private def box27785_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram4_left.bind (run row27785Orientation.signs 28 0x7521215052b6b59352739543b24350434351954153413240b3a8ba85b485738585a475a471a4a354a15454a3b59340939543954153415431))).map Grid.toRows)
private def box27785_8_gram5_run0 : Option (Grid 12) := box27785_8_gram5_run0Rows.map Grid.ofRows
private theorem box27785_8_gram5_run0_eq : (box27785_8_gram4_left.bind (run row27785Orientation.signs 28 0x7521215052b6b59352739543b24350434351954153413240b3a8ba85b485738585a475a471a4a354a15454a3b59340939543954153415431)) = box27785_8_gram5_run0 := by decide +kernel

private theorem box27785_8_gram5_run : box27785_8_gram4_left.bind (run row27785Orientation.signs 28 0x7521215052b6b59352739543b24350434351954153413240b3a8ba85b485738585a475a471a4a354a15454a3b59340939543954153415431) = box27785_8_gram5_run0 :=
  box27785_8_gram5_run0_eq

def box27785_8_gram5 : Tree 12 := .close 28 0x7521215052b6b59352739543b24350434351954153413240b3a8ba85b485738585a475a471a4a354a15454a3b59340939543954153415431
private theorem box27785_8_gram5_checked : box27785_8_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram5_run (by decide +kernel)

private def box27785_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram4_right.bind (run row27785Orientation.signs 24 0xba40b27676b242b0b490b240b276b04342b0b490b193a193b083b043b490b384b084b0839143a0439043804353414031))).map Grid.toRows)
private def box27785_8_gram6_run0 : Option (Grid 12) := box27785_8_gram6_run0Rows.map Grid.ofRows
private theorem box27785_8_gram6_run0_eq : (box27785_8_gram4_right.bind (run row27785Orientation.signs 24 0xba40b27676b242b0b490b240b276b04342b0b490b193a193b083b043b490b384b084b0839143a0439043804353414031)) = box27785_8_gram6_run0 := by decide +kernel

private theorem box27785_8_gram6_run : box27785_8_gram4_right.bind (run row27785Orientation.signs 24 0xba40b27676b242b0b490b240b276b04342b0b490b193a193b083b043b490b384b084b0839143a0439043804353414031) = box27785_8_gram6_run0 :=
  box27785_8_gram6_run0_eq

private def box27785_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram6_run0 0 0 4 8 (-122735526804028) false).map Grid.toRows)
private def box27785_8_gram6_left : Option (Grid 12) := box27785_8_gram6_leftRows.map Grid.ofRows
private theorem box27785_8_gram6_left_eq : splitChild? row27785Orientation.signs box27785_8_gram6_run0 0 0 4 8 (-122735526804028) false = box27785_8_gram6_left := by decide +kernel

private def box27785_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram6_run0 0 0 4 8 (-122735526804028) true).map Grid.toRows)
private def box27785_8_gram6_right : Option (Grid 12) := box27785_8_gram6_rightRows.map Grid.ofRows
private theorem box27785_8_gram6_right_eq : splitChild? row27785Orientation.signs box27785_8_gram6_run0 0 0 4 8 (-122735526804028) true = box27785_8_gram6_right := by decide +kernel

private def box27785_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram6_left.bind (run row27785Orientation.signs 32 0x21b6617571b475a454a3b19376b275325281827121b0b4902180b24032408130a3b8b7a8428752b680b485a473a4ba84a784b384b184b0848274b483b5438043b481))).map Grid.toRows)
private def box27785_8_gram7_run0 : Option (Grid 12) := box27785_8_gram7_run0Rows.map Grid.ofRows
private theorem box27785_8_gram7_run0_eq : (box27785_8_gram6_left.bind (run row27785Orientation.signs 32 0x21b6617571b475a454a3b19376b275325281827121b0b4902180b24032408130a3b8b7a8428752b680b485a473a4ba84a784b384b184b0848274b483b5438043b481)) = box27785_8_gram7_run0 := by decide +kernel

private def box27785_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram7_run0.bind (run row27785Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box27785_8_gram7_run32 : Option (Grid 12) := box27785_8_gram7_run32Rows.map Grid.ofRows
private theorem box27785_8_gram7_run32_eq : (box27785_8_gram7_run0.bind (run row27785Orientation.signs 1 0x21b6)) = box27785_8_gram7_run32 := by decide +kernel

private theorem box27785_8_gram7_run : box27785_8_gram6_left.bind (run row27785Orientation.signs 33 0x21b6617571b475a454a3b19376b275325281827121b0b4902180b24032408130a3b8b7a8428752b680b485a473a4ba84a784b384b184b0848274b483b5438043b481) = box27785_8_gram7_run32 :=
  run_from_eq row27785Orientation.signs 32 1 0x21b6617571b475a454a3b19376b275325281827121b0b4902180b24032408130a3b8b7a8428752b680b485a473a4ba84a784b384b184b0848274b483b5438043b481 box27785_8_gram7_run0_eq (box27785_8_gram7_run32_eq)

def box27785_8_gram7 : Tree 12 := .close 33 0x21b6617571b475a454a3b19376b275325281827121b0b4902180b24032408130a3b8b7a8428752b680b485a473a4ba84a784b384b184b0848274b483b5438043b481
private theorem box27785_8_gram7_checked : box27785_8_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram7_run (by decide +kernel)

private def box27785_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram6_right.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a143a04360727562706276b164b164818671a051b4907620a3b8b7a852b66485617560b485a475a471a470a4ba74b06454a3b5935273a143a0436072753286b176b1867164517351a05195415341ba40b2403240a3b8b7a852b6617575a471a470a4ba7454a35273a143a04376b27532a05142b0ba40b2403240a3b8b7a861b752b6b27673b4ba745273a14376b27351a051b54142b0b4903270ba40b240b7a873a875a473a470a4a784a184b084))).map Grid.toRows)
private def box27785_8_gram8_run0 : Option (Grid 12) := box27785_8_gram8_run0Rows.map Grid.ofRows
private theorem box27785_8_gram8_run0_eq : (box27785_8_gram6_right.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a143a04360727562706276b164b164818671a051b4907620a3b8b7a852b66485617560b485a475a471a470a4ba74b06454a3b5935273a143a0436072753286b176b1867164517351a05195415341ba40b2403240a3b8b7a852b6617575a471a470a4ba7454a35273a143a04376b27532a05142b0ba40b2403240a3b8b7a861b752b6b27673b4ba745273a14376b27351a051b54142b0b4903270ba40b240b7a873a875a473a470a4a784a184b084)) = box27785_8_gram8_run0 := by decide +kernel

private def box27785_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram8_run0.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a143a04360727562706276b164b164818671a051b4907620a3b8b7a852b66485617560b485a475a471a470a4ba74b06454a3b5935273a143a0436072753286b176b1867164517351a05195415341ba40b2403240a3b8b7a852b6617575a471a470a4ba7454a35273a143a04376b2))).map Grid.toRows)
private def box27785_8_gram8_run32 : Option (Grid 12) := box27785_8_gram8_run32Rows.map Grid.ofRows
private theorem box27785_8_gram8_run32_eq : (box27785_8_gram8_run0.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a143a04360727562706276b164b164818671a051b4907620a3b8b7a852b66485617560b485a475a471a470a4ba74b06454a3b5935273a143a0436072753286b176b1867164517351a05195415341ba40b2403240a3b8b7a852b6617575a471a470a4ba7454a35273a143a04376b2)) = box27785_8_gram8_run32 := by decide +kernel

private def box27785_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram8_run32.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a143a04360727562706276b164b164818671a051b4907620a3b8b7a852b66485617560b485a475a471a470a4ba74))).map Grid.toRows)
private def box27785_8_gram8_run64 : Option (Grid 12) := box27785_8_gram8_run64Rows.map Grid.ofRows
private theorem box27785_8_gram8_run64_eq : (box27785_8_gram8_run32.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a143a04360727562706276b164b164818671a051b4907620a3b8b7a852b66485617560b485a475a471a470a4ba74)) = box27785_8_gram8_run64 := by decide +kernel

private def box27785_8_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram8_run64.bind (run row27785Orientation.signs 1 0x10b6))).map Grid.toRows)
private def box27785_8_gram8_run96 : Option (Grid 12) := box27785_8_gram8_run96Rows.map Grid.ofRows
private theorem box27785_8_gram8_run96_eq : (box27785_8_gram8_run64.bind (run row27785Orientation.signs 1 0x10b6)) = box27785_8_gram8_run96 := by decide +kernel

private theorem box27785_8_gram8_run : box27785_8_gram6_right.bind (run row27785Orientation.signs 97 0x10b6b176b076617560b475a471a470a4b06454a3a143a04360727562706276b164b164818671a051b4907620a3b8b7a852b66485617560b485a475a471a470a4ba74b06454a3b5935273a143a0436072753286b176b1867164517351a05195415341ba40b2403240a3b8b7a852b6617575a471a470a4ba7454a35273a143a04376b27532a05142b0ba40b2403240a3b8b7a861b752b6b27673b4ba745273a14376b27351a051b54142b0b4903270ba40b240b7a873a875a473a470a4a784a184b084) = box27785_8_gram8_run96 :=
  run_from_eq row27785Orientation.signs 32 65 0x10b6b176b076617560b475a471a470a4b06454a3a143a04360727562706276b164b164818671a051b4907620a3b8b7a852b66485617560b485a475a471a470a4ba74b06454a3b5935273a143a0436072753286b176b1867164517351a05195415341ba40b2403240a3b8b7a852b6617575a471a470a4ba7454a35273a143a04376b27532a05142b0ba40b2403240a3b8b7a861b752b6b27673b4ba745273a14376b27351a051b54142b0b4903270ba40b240b7a873a875a473a470a4a784a184b084 box27785_8_gram8_run0_eq (run_from_eq row27785Orientation.signs 32 33 0x10b6b176b076617560b475a471a470a4b06454a3a143a04360727562706276b164b164818671a051b4907620a3b8b7a852b66485617560b485a475a471a470a4ba74b06454a3b5935273a143a0436072753286b176b1867164517351a05195415341ba40b2403240a3b8b7a852b6617575a471a470a4ba7454a35273a143a04376b2 box27785_8_gram8_run32_eq (run_from_eq row27785Orientation.signs 32 1 0x10b6b176b076617560b475a471a470a4b06454a3a143a04360727562706276b164b164818671a051b4907620a3b8b7a852b66485617560b485a475a471a470a4ba74 box27785_8_gram8_run64_eq (box27785_8_gram8_run96_eq)))

def box27785_8_gram8 : Tree 12 := .close 97 0x10b6b176b076617560b475a471a470a4b06454a3a143a04360727562706276b164b164818671a051b4907620a3b8b7a852b66485617560b485a475a471a470a4ba74b06454a3b5935273a143a0436072753286b176b1867164517351a05195415341ba40b2403240a3b8b7a852b6617575a471a470a4ba7454a35273a143a04376b27532a05142b0ba40b2403240a3b8b7a861b752b6b27673b4ba745273a14376b27351a051b54142b0b4903270ba40b240b7a873a875a473a470a4a784a184b084
private theorem box27785_8_gram8_checked : box27785_8_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram8_run (by decide +kernel)

def box27785_8_gram6 : Tree 12 := .split 24 0xba40b27676b242b0b490b240b276b04342b0b490b193a193b083b043b490b384b084b0839143a0439043804353414031 4 8 (-122735526804028) box27785_8_gram7 box27785_8_gram8
private theorem box27785_8_gram6_checked : box27785_8_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram6_run box27785_8_gram6_left_eq box27785_8_gram6_right_eq box27785_8_gram7_checked box27785_8_gram8_checked

def box27785_8_gram4 : Tree 12 := .split 3 0xb57175a4a784 3 4 (71407814106994) box27785_8_gram5 box27785_8_gram6
private theorem box27785_8_gram4_checked : box27785_8_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram4_run box27785_8_gram4_left_eq box27785_8_gram4_right_eq box27785_8_gram5_checked box27785_8_gram6_checked

def box27785_8_gram2 : Tree 12 := .split 8 0xa095b1939541b3849143504354a35431 4 8 (-137548431925498) box27785_8_gram3 box27785_8_gram4
private theorem box27785_8_gram2_checked : box27785_8_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram2_run box27785_8_gram2_left_eq box27785_8_gram2_right_eq box27785_8_gram3_checked box27785_8_gram4_checked

private def box27785_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram1_right.bind (run row27785Orientation.signs 32 0x52b652a3a273b5415431b2403240a3b842b7b27673b4a7847384ba7484b3b193b483b08391434031327043b9b7a8ba9880b470b4a7847384a27498b384b3ba93b493b0438043403143b9b384b483))).map Grid.toRows)
private def box27785_8_gram9_run0 : Option (Grid 12) := box27785_8_gram9_run0Rows.map Grid.ofRows
private theorem box27785_8_gram9_run0_eq : (box27785_8_gram1_right.bind (run row27785Orientation.signs 32 0x52b652a3a273b5415431b2403240a3b842b7b27673b4a7847384ba7484b3b193b483b08391434031327043b9b7a8ba9880b470b4a7847384a27498b384b3ba93b493b0438043403143b9b384b483)) = box27785_8_gram9_run0 := by decide +kernel

private def box27785_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram9_run0.bind (run row27785Orientation.signs 7 0x52b652a3a273b5415431b2403240))).map Grid.toRows)
private def box27785_8_gram9_run32 : Option (Grid 12) := box27785_8_gram9_run32Rows.map Grid.ofRows
private theorem box27785_8_gram9_run32_eq : (box27785_8_gram9_run0.bind (run row27785Orientation.signs 7 0x52b652a3a273b5415431b2403240)) = box27785_8_gram9_run32 := by decide +kernel

private theorem box27785_8_gram9_run : box27785_8_gram1_right.bind (run row27785Orientation.signs 39 0x52b652a3a273b5415431b2403240a3b842b7b27673b4a7847384ba7484b3b193b483b08391434031327043b9b7a8ba9880b470b4a7847384a27498b384b3ba93b493b0438043403143b9b384b483) = box27785_8_gram9_run32 :=
  run_from_eq row27785Orientation.signs 32 7 0x52b652a3a273b5415431b2403240a3b842b7b27673b4a7847384ba7484b3b193b483b08391434031327043b9b7a8ba9880b470b4a7847384a27498b384b3ba93b493b0438043403143b9b384b483 box27785_8_gram9_run0_eq (box27785_8_gram9_run32_eq)

def box27785_8_gram9 : Tree 12 := .close 39 0x52b652a3a273b5415431b2403240a3b842b7b27673b4a7847384ba7484b3b193b483b08391434031327043b9b7a8ba9880b470b4a7847384a27498b384b3ba93b493b0438043403143b9b384b483
private theorem box27785_8_gram9_checked : box27785_8_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram9_run (by decide +kernel)

def box27785_8_gram1 : Tree 12 := .split 4 0x4287b18464814381 3 4 (93421402401687) box27785_8_gram2 box27785_8_gram9
theorem box27785_8_gram1_checked : box27785_8_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram1_run box27785_8_gram1_left_eq box27785_8_gram1_right_eq box27785_8_gram2_checked box27785_8_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
