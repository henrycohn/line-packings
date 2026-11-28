module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

/-! # Gram checks for row 27785 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481))).map Grid.toRows)
private def box27785_12_gram1_run0 : Option (Grid 12) := box27785_12_gram1_run0Rows.map Grid.ofRows
private theorem box27785_12_gram1_run0_eq : (box27785_12_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481)) = box27785_12_gram1_run0 := by decide +kernel

private theorem box27785_12_gram1_run : box27785_12_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481) = box27785_12_gram1_run0 :=
  box27785_12_gram1_run0_eq

private def box27785_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram1_run0 0 0 3 4 (93816361213202) false).map Grid.toRows)
private def box27785_12_gram1_left : Option (Grid 12) := box27785_12_gram1_leftRows.map Grid.ofRows
private theorem box27785_12_gram1_left_eq : splitChild? row27785Orientation.signs box27785_12_gram1_run0 0 0 3 4 (93816361213202) false = box27785_12_gram1_left := by decide +kernel

private def box27785_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram1_run0 0 0 3 4 (93816361213202) true).map Grid.toRows)
private def box27785_12_gram1_right : Option (Grid 12) := box27785_12_gram1_rightRows.map Grid.ofRows
private theorem box27785_12_gram1_right_eq : splitChild? row27785Orientation.signs box27785_12_gram1_run0 0 0 3 4 (93816361213202) true = box27785_12_gram1_right := by decide +kernel

private def box27785_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram1_left.bind (run row27785Orientation.signs 9 0xb481a095b19350439541b38454a391435431))).map Grid.toRows)
private def box27785_12_gram2_run0 : Option (Grid 12) := box27785_12_gram2_run0Rows.map Grid.ofRows
private theorem box27785_12_gram2_run0_eq : (box27785_12_gram1_left.bind (run row27785Orientation.signs 9 0xb481a095b19350439541b38454a391435431)) = box27785_12_gram2_run0 := by decide +kernel

private theorem box27785_12_gram2_run : box27785_12_gram1_left.bind (run row27785Orientation.signs 9 0xb481a095b19350439541b38454a391435431) = box27785_12_gram2_run0 :=
  box27785_12_gram2_run0_eq

private def box27785_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram2_run0 0 0 4 8 (-132638750258926) false).map Grid.toRows)
private def box27785_12_gram2_left : Option (Grid 12) := box27785_12_gram2_leftRows.map Grid.ofRows
private theorem box27785_12_gram2_left_eq : splitChild? row27785Orientation.signs box27785_12_gram2_run0 0 0 4 8 (-132638750258926) false = box27785_12_gram2_left := by decide +kernel

private def box27785_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram2_run0 0 0 4 8 (-132638750258926) true).map Grid.toRows)
private def box27785_12_gram2_right : Option (Grid 12) := box27785_12_gram2_rightRows.map Grid.ofRows
private theorem box27785_12_gram2_right_eq : splitChild? row27785Orientation.signs box27785_12_gram2_run0 0 0 4 8 (-132638750258926) true = box27785_12_gram2_right := by decide +kernel

private def box27785_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram2_left.bind (run row27785Orientation.signs 2 0x93b1b184))).map Grid.toRows)
private def box27785_12_gram3_run0 : Option (Grid 12) := box27785_12_gram3_run0Rows.map Grid.ofRows
private theorem box27785_12_gram3_run0_eq : (box27785_12_gram2_left.bind (run row27785Orientation.signs 2 0x93b1b184)) = box27785_12_gram3_run0 := by decide +kernel

private theorem box27785_12_gram3_run : box27785_12_gram2_left.bind (run row27785Orientation.signs 2 0x93b1b184) = box27785_12_gram3_run0 :=
  box27785_12_gram3_run0_eq

def box27785_12_gram3 : Tree 12 := .close 2 0x93b1b184
private theorem box27785_12_gram3_checked : box27785_12_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram3_run (by decide +kernel)

private def box27785_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram2_right.bind (run row27785Orientation.signs 2 0xa784a184))).map Grid.toRows)
private def box27785_12_gram4_run0 : Option (Grid 12) := box27785_12_gram4_run0Rows.map Grid.ofRows
private theorem box27785_12_gram4_run0_eq : (box27785_12_gram2_right.bind (run row27785Orientation.signs 2 0xa784a184)) = box27785_12_gram4_run0 := by decide +kernel

private theorem box27785_12_gram4_run : box27785_12_gram2_right.bind (run row27785Orientation.signs 2 0xa784a184) = box27785_12_gram4_run0 :=
  box27785_12_gram4_run0_eq

private def box27785_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram4_run0 0 0 3 4 (73107848894663) false).map Grid.toRows)
private def box27785_12_gram4_left : Option (Grid 12) := box27785_12_gram4_leftRows.map Grid.ofRows
private theorem box27785_12_gram4_left_eq : splitChild? row27785Orientation.signs box27785_12_gram4_run0 0 0 3 4 (73107848894663) false = box27785_12_gram4_left := by decide +kernel

private def box27785_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram4_run0 0 0 3 4 (73107848894663) true).map Grid.toRows)
private def box27785_12_gram4_right : Option (Grid 12) := box27785_12_gram4_rightRows.map Grid.ofRows
private theorem box27785_12_gram4_right_eq : splitChild? row27785Orientation.signs box27785_12_gram4_run0 0 0 3 4 (73107848894663) true = box27785_12_gram4_right := by decide +kernel

private def box27785_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram4_left.bind (run row27785Orientation.signs 24 0x7521215052b671a4b5935273a14350437351954153414390b240324075a473a4a15454a340939143b043904340515431))).map Grid.toRows)
private def box27785_12_gram5_run0 : Option (Grid 12) := box27785_12_gram5_run0Rows.map Grid.ofRows
private theorem box27785_12_gram5_run0_eq : (box27785_12_gram4_left.bind (run row27785Orientation.signs 24 0x7521215052b671a4b5935273a14350437351954153414390b240324075a473a4a15454a340939143b043904340515431)) = box27785_12_gram5_run0 := by decide +kernel

private theorem box27785_12_gram5_run : box27785_12_gram4_left.bind (run row27785Orientation.signs 24 0x7521215052b671a4b5935273a14350437351954153414390b240324075a473a4a15454a340939143b043904340515431) = box27785_12_gram5_run0 :=
  box27785_12_gram5_run0_eq

def box27785_12_gram5 : Tree 12 := .close 24 0x7521215052b671a4b5935273a14350437351954153414390b240324075a473a4a15454a340939143b043904340515431
private theorem box27785_12_gram5_checked : box27785_12_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram5_run (by decide +kernel)

private def box27785_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram4_right.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b27675a4ba7454a35273a143a04376b27532ba40b2403240a3b87351a0515341ba40b7a842b752b6b27673b454a3a143a043a051ba40b240a3b8b7a842b775a4ba7454a3a143a04376b2ba40b240a3b8b7a8ba74b043a043b490ba40a3b8b7a8b043a043b541b490ba40a3b8a1b842b761b7b043b490ba40b240b193b043b490327073a470a4b384b084b043a043904380434031))).map Grid.toRows)
private def box27785_12_gram6_run0 : Option (Grid 12) := box27785_12_gram6_run0Rows.map Grid.ofRows
private theorem box27785_12_gram6_run0_eq : (box27785_12_gram4_right.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b27675a4ba7454a35273a143a04376b27532ba40b2403240a3b87351a0515341ba40b7a842b752b6b27673b454a3a143a043a051ba40b240a3b8b7a842b775a4ba7454a3a143a04376b2ba40b240a3b8b7a8ba74b043a043b490ba40a3b8b7a8b043a043b541b490ba40a3b8a1b842b761b7b043b490ba40b240b193b043b490327073a470a4b384b084b043a043904380434031)) = box27785_12_gram6_run0 := by decide +kernel

private def box27785_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram6_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b27675a4ba7454a35273a143a04376b27532ba40b2403240a3b87351a0515341ba40b7a842b752b6b27673b454a3a143a043a051ba40b240a3b8b7a842b775a4ba7454a3a143a04376b2ba40b240a3b8b7a8ba74))).map Grid.toRows)
private def box27785_12_gram6_run32 : Option (Grid 12) := box27785_12_gram6_run32Rows.map Grid.ofRows
private theorem box27785_12_gram6_run32_eq : (box27785_12_gram6_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a842b752b6b27675a4ba7454a35273a143a04376b27532ba40b2403240a3b87351a0515341ba40b7a842b752b6b27673b454a3a143a043a051ba40b240a3b8b7a842b775a4ba7454a3a143a04376b2ba40b240a3b8b7a8ba74)) = box27785_12_gram6_run32 := by decide +kernel

private def box27785_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram6_run32.bind (run row27785Orientation.signs 14 0xa3b8b7a842b752b6b27675a4ba7454a35273a143a04376b27532ba40))).map Grid.toRows)
private def box27785_12_gram6_run64 : Option (Grid 12) := box27785_12_gram6_run64Rows.map Grid.ofRows
private theorem box27785_12_gram6_run64_eq : (box27785_12_gram6_run32.bind (run row27785Orientation.signs 14 0xa3b8b7a842b752b6b27675a4ba7454a35273a143a04376b27532ba40)) = box27785_12_gram6_run64 := by decide +kernel

private theorem box27785_12_gram6_run : box27785_12_gram4_right.bind (run row27785Orientation.signs 78 0xa3b8b7a842b752b6b27675a4ba7454a35273a143a04376b27532ba40b2403240a3b87351a0515341ba40b7a842b752b6b27673b454a3a143a043a051ba40b240a3b8b7a842b775a4ba7454a3a143a04376b2ba40b240a3b8b7a8ba74b043a043b490ba40a3b8b7a8b043a043b541b490ba40a3b8a1b842b761b7b043b490ba40b240b193b043b490327073a470a4b384b084b043a043904380434031) = box27785_12_gram6_run64 :=
  run_from_eq row27785Orientation.signs 32 46 0xa3b8b7a842b752b6b27675a4ba7454a35273a143a04376b27532ba40b2403240a3b87351a0515341ba40b7a842b752b6b27673b454a3a143a043a051ba40b240a3b8b7a842b775a4ba7454a3a143a04376b2ba40b240a3b8b7a8ba74b043a043b490ba40a3b8b7a8b043a043b541b490ba40a3b8a1b842b761b7b043b490ba40b240b193b043b490327073a470a4b384b084b043a043904380434031 box27785_12_gram6_run0_eq (run_from_eq row27785Orientation.signs 32 14 0xa3b8b7a842b752b6b27675a4ba7454a35273a143a04376b27532ba40b2403240a3b87351a0515341ba40b7a842b752b6b27673b454a3a143a043a051ba40b240a3b8b7a842b775a4ba7454a3a143a04376b2ba40b240a3b8b7a8ba74 box27785_12_gram6_run32_eq (box27785_12_gram6_run64_eq))

private def box27785_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram6_run64 0 0 4 8 (-120783185236049) false).map Grid.toRows)
private def box27785_12_gram6_left : Option (Grid 12) := box27785_12_gram6_leftRows.map Grid.ofRows
private theorem box27785_12_gram6_left_eq : splitChild? row27785Orientation.signs box27785_12_gram6_run64 0 0 4 8 (-120783185236049) false = box27785_12_gram6_left := by decide +kernel

private def box27785_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram6_run64 0 0 4 8 (-120783185236049) true).map Grid.toRows)
private def box27785_12_gram6_right : Option (Grid 12) := box27785_12_gram6_rightRows.map Grid.ofRows
private theorem box27785_12_gram6_right_eq : splitChild? row27785Orientation.signs box27785_12_gram6_run64 0 0 4 8 (-120783185236049) true = box27785_12_gram6_right := by decide +kernel

private def box27785_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram6_left.bind (run row27785Orientation.signs 13 0x52b65273b5437532b24043b8428773b475a473a4a784b384b483))).map Grid.toRows)
private def box27785_12_gram7_run0 : Option (Grid 12) := box27785_12_gram7_run0Rows.map Grid.ofRows
private theorem box27785_12_gram7_run0_eq : (box27785_12_gram6_left.bind (run row27785Orientation.signs 13 0x52b65273b5437532b24043b8428773b475a473a4a784b384b483)) = box27785_12_gram7_run0 := by decide +kernel

private theorem box27785_12_gram7_run : box27785_12_gram6_left.bind (run row27785Orientation.signs 13 0x52b65273b5437532b24043b8428773b475a473a4a784b384b483) = box27785_12_gram7_run0 :=
  box27785_12_gram7_run0_eq

def box27785_12_gram7 : Tree 12 := .close 13 0x52b65273b5437532b24043b8428773b475a473a4a784b384b483
private theorem box27785_12_gram7_checked : box27785_12_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram7_run (by decide +kernel)

private def box27785_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram6_right.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4ba7454a352a3a273a253a143a0436072753286b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4a084ba7454a3a2735273a14376b26072753286b186717351a051b2403240a3b8b7a873a864b742b752b6617580b475a471a470a4a784a184ba7454a35273a14376b275327351a0515341ba40b2403240))).map Grid.toRows)
private def box27785_12_gram8_run0 : Option (Grid 12) := box27785_12_gram8_run0Rows.map Grid.ofRows
private theorem box27785_12_gram8_run0_eq : (box27785_12_gram6_right.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4ba7454a352a3a273a253a143a0436072753286b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4a084ba7454a3a2735273a14376b26072753286b186717351a051b2403240a3b8b7a873a864b742b752b6617580b475a471a470a4a784a184ba7454a35273a14376b275327351a0515341ba40b2403240)) = box27785_12_gram8_run0 := by decide +kernel

private def box27785_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram8_run0.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4ba7454a352a3a273a253a143a0436072753286b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4a084ba7454a3a2735273a14376b26072))).map Grid.toRows)
private def box27785_12_gram8_run32 : Option (Grid 12) := box27785_12_gram8_run32Rows.map Grid.ofRows
private theorem box27785_12_gram8_run32_eq : (box27785_12_gram8_run0.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4ba7454a352a3a273a253a143a0436072753286b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4a084ba7454a3a2735273a14376b26072)) = box27785_12_gram8_run32 := by decide +kernel

private def box27785_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram8_run32.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4ba7454a352a3a273a253))).map Grid.toRows)
private def box27785_12_gram8_run64 : Option (Grid 12) := box27785_12_gram8_run64Rows.map Grid.ofRows
private theorem box27785_12_gram8_run64_eq : (box27785_12_gram8_run32.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4ba7454a352a3a273a253)) = box27785_12_gram8_run64 := by decide +kernel

private def box27785_12_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram8_run64.bind (run row27785Orientation.signs 29 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4))).map Grid.toRows)
private def box27785_12_gram8_run96 : Option (Grid 12) := box27785_12_gram8_run96Rows.map Grid.ofRows
private theorem box27785_12_gram8_run96_eq : (box27785_12_gram8_run64.bind (run row27785Orientation.signs 29 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4)) = box27785_12_gram8_run96 := by decide +kernel

private theorem box27785_12_gram8_run : box27785_12_gram6_right.bind (run row27785Orientation.signs 125 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4ba7454a352a3a273a253a143a0436072753286b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4a084ba7454a3a2735273a14376b26072753286b186717351a051b2403240a3b8b7a873a864b742b752b6617580b475a471a470a4a784a184ba7454a35273a14376b275327351a0515341ba40b2403240) = box27785_12_gram8_run96 :=
  run_from_eq row27785Orientation.signs 32 93 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4ba7454a352a3a273a253a143a0436072753286b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4a084ba7454a3a2735273a14376b26072753286b186717351a051b2403240a3b8b7a873a864b742b752b6617580b475a471a470a4a784a184ba7454a35273a14376b275327351a0515341ba40b2403240 box27785_12_gram8_run0_eq (run_from_eq row27785Orientation.signs 32 61 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4ba7454a352a3a273a253a143a0436072753286b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4a084ba7454a3a2735273a14376b26072 box27785_12_gram8_run32_eq (run_from_eq row27785Orientation.signs 32 29 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4ba7454a352a3a273a253 box27785_12_gram8_run64_eq (box27785_12_gram8_run96_eq)))

def box27785_12_gram8 : Tree 12 := .close 125 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4ba7454a352a3a273a253a143a0436072753286b17351a0515341ba40b24032407620a3b8b7a842b752b66485617573b460b485a475a471a470a4a084ba7454a3a2735273a14376b26072753286b186717351a051b2403240a3b8b7a873a864b742b752b6617580b475a471a470a4a784a184ba7454a35273a14376b275327351a0515341ba40b2403240
private theorem box27785_12_gram8_checked : box27785_12_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram8_run (by decide +kernel)

def box27785_12_gram6 : Tree 12 := .split 78 0xa3b8b7a842b752b6b27675a4ba7454a35273a143a04376b27532ba40b2403240a3b87351a0515341ba40b7a842b752b6b27673b454a3a143a043a051ba40b240a3b8b7a842b775a4ba7454a3a143a04376b2ba40b240a3b8b7a8ba74b043a043b490ba40a3b8b7a8b043a043b541b490ba40a3b8a1b842b761b7b043b490ba40b240b193b043b490327073a470a4b384b084b043a043904380434031 4 8 (-120783185236049) box27785_12_gram7 box27785_12_gram8
private theorem box27785_12_gram6_checked : box27785_12_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram6_run box27785_12_gram6_left_eq box27785_12_gram6_right_eq box27785_12_gram7_checked box27785_12_gram8_checked

def box27785_12_gram4 : Tree 12 := .split 2 0xa784a184 3 4 (73107848894663) box27785_12_gram5 box27785_12_gram6
private theorem box27785_12_gram4_checked : box27785_12_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram4_run box27785_12_gram4_left_eq box27785_12_gram4_right_eq box27785_12_gram5_checked box27785_12_gram6_checked

def box27785_12_gram2 : Tree 12 := .split 9 0xb481a095b19350439541b38454a391435431 4 8 (-132638750258926) box27785_12_gram3 box27785_12_gram4
private theorem box27785_12_gram2_checked : box27785_12_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram2_run box27785_12_gram2_left_eq box27785_12_gram2_right_eq box27785_12_gram3_checked box27785_12_gram4_checked

private def box27785_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram1_right.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_12_gram9_run0 : Option (Grid 12) := box27785_12_gram9_run0Rows.map Grid.ofRows
private theorem box27785_12_gram9_run0_eq : (box27785_12_gram1_right.bind (run row27785Orientation.signs 1 0xb384)) = box27785_12_gram9_run0 := by decide +kernel

private theorem box27785_12_gram9_run : box27785_12_gram1_right.bind (run row27785Orientation.signs 1 0xb384) = box27785_12_gram9_run0 :=
  box27785_12_gram9_run0_eq

def box27785_12_gram9 : Tree 12 := .close 1 0xb384
private theorem box27785_12_gram9_checked : box27785_12_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram9_run (by decide +kernel)

def box27785_12_gram1 : Tree 12 := .split 3 0x4287b1846481 3 4 (93816361213202) box27785_12_gram2 box27785_12_gram9
theorem box27785_12_gram1_checked : box27785_12_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram1_run box27785_12_gram1_left_eq box27785_12_gram1_right_eq box27785_12_gram2_checked box27785_12_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
