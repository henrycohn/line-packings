module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

/-! # Gram checks for row 27785 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481))).map Grid.toRows)
private def box27785_11_gram1_run0 : Option (Grid 12) := box27785_11_gram1_run0Rows.map Grid.ofRows
private theorem box27785_11_gram1_run0_eq : (box27785_11_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481)) = box27785_11_gram1_run0 := by decide +kernel

private theorem box27785_11_gram1_run : box27785_11_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481) = box27785_11_gram1_run0 :=
  box27785_11_gram1_run0_eq

private def box27785_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram1_run0 0 0 3 4 (93721625326352) false).map Grid.toRows)
private def box27785_11_gram1_left : Option (Grid 12) := box27785_11_gram1_leftRows.map Grid.ofRows
private theorem box27785_11_gram1_left_eq : splitChild? row27785Orientation.signs box27785_11_gram1_run0 0 0 3 4 (93721625326352) false = box27785_11_gram1_left := by decide +kernel

private def box27785_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram1_run0 0 0 3 4 (93721625326352) true).map Grid.toRows)
private def box27785_11_gram1_right : Option (Grid 12) := box27785_11_gram1_rightRows.map Grid.ofRows
private theorem box27785_11_gram1_right_eq : splitChild? row27785Orientation.signs box27785_11_gram1_run0 0 0 3 4 (93721625326352) true = box27785_11_gram1_right := by decide +kernel

private def box27785_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram1_left.bind (run row27785Orientation.signs 9 0xb481a095b19350439541b38454a391435431))).map Grid.toRows)
private def box27785_11_gram2_run0 : Option (Grid 12) := box27785_11_gram2_run0Rows.map Grid.ofRows
private theorem box27785_11_gram2_run0_eq : (box27785_11_gram1_left.bind (run row27785Orientation.signs 9 0xb481a095b19350439541b38454a391435431)) = box27785_11_gram2_run0 := by decide +kernel

private theorem box27785_11_gram2_run : box27785_11_gram1_left.bind (run row27785Orientation.signs 9 0xb481a095b19350439541b38454a391435431) = box27785_11_gram2_run0 :=
  box27785_11_gram2_run0_eq

private def box27785_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram2_run0 0 0 4 8 (-133996003624119) false).map Grid.toRows)
private def box27785_11_gram2_left : Option (Grid 12) := box27785_11_gram2_leftRows.map Grid.ofRows
private theorem box27785_11_gram2_left_eq : splitChild? row27785Orientation.signs box27785_11_gram2_run0 0 0 4 8 (-133996003624119) false = box27785_11_gram2_left := by decide +kernel

private def box27785_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram2_run0 0 0 4 8 (-133996003624119) true).map Grid.toRows)
private def box27785_11_gram2_right : Option (Grid 12) := box27785_11_gram2_rightRows.map Grid.ofRows
private theorem box27785_11_gram2_right_eq : splitChild? row27785Orientation.signs box27785_11_gram2_run0 0 0 4 8 (-133996003624119) true = box27785_11_gram2_right := by decide +kernel

private def box27785_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184))).map Grid.toRows)
private def box27785_11_gram3_run0 : Option (Grid 12) := box27785_11_gram3_run0Rows.map Grid.ofRows
private theorem box27785_11_gram3_run0_eq : (box27785_11_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184)) = box27785_11_gram3_run0 := by decide +kernel

private theorem box27785_11_gram3_run : box27785_11_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184) = box27785_11_gram3_run0 :=
  box27785_11_gram3_run0_eq

def box27785_11_gram3 : Tree 12 := .close 3 0x93b1b384b184
private theorem box27785_11_gram3_checked : box27785_11_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram3_run (by decide +kernel)

private def box27785_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram2_right.bind (run row27785Orientation.signs 2 0xa784a184))).map Grid.toRows)
private def box27785_11_gram4_run0 : Option (Grid 12) := box27785_11_gram4_run0Rows.map Grid.ofRows
private theorem box27785_11_gram4_run0_eq : (box27785_11_gram2_right.bind (run row27785Orientation.signs 2 0xa784a184)) = box27785_11_gram4_run0 := by decide +kernel

private theorem box27785_11_gram4_run : box27785_11_gram2_right.bind (run row27785Orientation.signs 2 0xa784a184) = box27785_11_gram4_run0 :=
  box27785_11_gram4_run0_eq

private def box27785_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram4_run0 0 0 3 4 (72543045786766) false).map Grid.toRows)
private def box27785_11_gram4_left : Option (Grid 12) := box27785_11_gram4_leftRows.map Grid.ofRows
private theorem box27785_11_gram4_left_eq : splitChild? row27785Orientation.signs box27785_11_gram4_run0 0 0 3 4 (72543045786766) false = box27785_11_gram4_left := by decide +kernel

private def box27785_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram4_run0 0 0 3 4 (72543045786766) true).map Grid.toRows)
private def box27785_11_gram4_right : Option (Grid 12) := box27785_11_gram4_rightRows.map Grid.ofRows
private theorem box27785_11_gram4_right_eq : splitChild? row27785Orientation.signs box27785_11_gram4_run0 0 0 3 4 (72543045786766) true = box27785_11_gram4_right := by decide +kernel

private def box27785_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram4_left.bind (run row27785Orientation.signs 24 0x7521215052b675b475a471a4a154b59352435043954153414390b2403240b08454a38093409398439143b04354314031))).map Grid.toRows)
private def box27785_11_gram5_run0 : Option (Grid 12) := box27785_11_gram5_run0Rows.map Grid.ofRows
private theorem box27785_11_gram5_run0_eq : (box27785_11_gram4_left.bind (run row27785Orientation.signs 24 0x7521215052b675b475a471a4a154b59352435043954153414390b2403240b08454a38093409398439143b04354314031)) = box27785_11_gram5_run0 := by decide +kernel

private theorem box27785_11_gram5_run : box27785_11_gram4_left.bind (run row27785Orientation.signs 24 0x7521215052b675b475a471a4a154b59352435043954153414390b2403240b08454a38093409398439143b04354314031) = box27785_11_gram5_run0 :=
  box27785_11_gram5_run0_eq

def box27785_11_gram5 : Tree 12 := .close 24 0x7521215052b675b475a471a4a154b59352435043954153414390b2403240b08454a38093409398439143b04354314031
private theorem box27785_11_gram5_checked : box27785_11_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram5_run (by decide +kernel)

private def box27785_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram4_right.bind (run row27785Orientation.signs 32 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a04376b275327351a0515341ba40b2403240a3b8b7a842b752b6b27673b475a4ba7454a3a143a043a051ba40b240a3b8b7a842b7ba74a143a04376b2a051ba40b240a3b8b7a8ba74a143a043a051ba40a3b8b7a8ba74a143a043a051b541b490ba40a3b8b7a8ba74a143b043a043a051ba40a3b8b7a8ba74a143a043b490ba40a3b8b7a8ba74b043a04342b0b490ba40a3b8a1b8b7a8b043a043b490ba40a3b8ba74b043b490ba40b193b043b490327073a470a4b384b084b043a043904380434031))).map Grid.toRows)
private def box27785_11_gram6_run0 : Option (Grid 12) := box27785_11_gram6_run0Rows.map Grid.ofRows
private theorem box27785_11_gram6_run0_eq : (box27785_11_gram4_right.bind (run row27785Orientation.signs 32 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a04376b275327351a0515341ba40b2403240a3b8b7a842b752b6b27673b475a4ba7454a3a143a043a051ba40b240a3b8b7a842b7ba74a143a04376b2a051ba40b240a3b8b7a8ba74a143a043a051ba40a3b8b7a8ba74a143a043a051b541b490ba40a3b8b7a8ba74a143b043a043a051ba40a3b8b7a8ba74a143a043b490ba40a3b8b7a8ba74b043a04342b0b490ba40a3b8a1b8b7a8b043a043b490ba40a3b8ba74b043b490ba40b193b043b490327073a470a4b384b084b043a043904380434031)) = box27785_11_gram6_run0 := by decide +kernel

private def box27785_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram6_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a04376b275327351a0515341ba40b2403240a3b8b7a842b752b6b27673b475a4ba7454a3a143a043a051ba40b240a3b8b7a842b7ba74a143a04376b2a051ba40b240a3b8b7a8ba74a143a043a051ba40a3b8b7a8ba74a143a043a051b541b490ba40a3b8b7a8ba74a143b043a043a051ba40a3b8b7a8ba74a143a043b490ba40a3b8))).map Grid.toRows)
private def box27785_11_gram6_run32 : Option (Grid 12) := box27785_11_gram6_run32Rows.map Grid.ofRows
private theorem box27785_11_gram6_run32_eq : (box27785_11_gram6_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a04376b275327351a0515341ba40b2403240a3b8b7a842b752b6b27673b475a4ba7454a3a143a043a051ba40b240a3b8b7a842b7ba74a143a04376b2a051ba40b240a3b8b7a8ba74a143a043a051ba40a3b8b7a8ba74a143a043a051b541b490ba40a3b8b7a8ba74a143b043a043a051ba40a3b8b7a8ba74a143a043b490ba40a3b8)) = box27785_11_gram6_run32 := by decide +kernel

private def box27785_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram6_run32.bind (run row27785Orientation.signs 32 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a04376b275327351a0515341ba40b2403240a3b8b7a842b752b6b27673b475a4ba7454a3a143a043a051ba40b240a3b8b7a842b7ba74a143a04376b2a051ba40b240))).map Grid.toRows)
private def box27785_11_gram6_run64 : Option (Grid 12) := box27785_11_gram6_run64Rows.map Grid.ofRows
private theorem box27785_11_gram6_run64_eq : (box27785_11_gram6_run32.bind (run row27785Orientation.signs 32 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a04376b275327351a0515341ba40b2403240a3b8b7a842b752b6b27673b475a4ba7454a3a143a043a051ba40b240a3b8b7a842b7ba74a143a04376b2a051ba40b240)) = box27785_11_gram6_run64 := by decide +kernel

private def box27785_11_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram6_run64.bind (run row27785Orientation.signs 12 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a043))).map Grid.toRows)
private def box27785_11_gram6_run96 : Option (Grid 12) := box27785_11_gram6_run96Rows.map Grid.ofRows
private theorem box27785_11_gram6_run96_eq : (box27785_11_gram6_run64.bind (run row27785Orientation.signs 12 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a043)) = box27785_11_gram6_run96 := by decide +kernel

private theorem box27785_11_gram6_run : box27785_11_gram4_right.bind (run row27785Orientation.signs 108 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a04376b275327351a0515341ba40b2403240a3b8b7a842b752b6b27673b475a4ba7454a3a143a043a051ba40b240a3b8b7a842b7ba74a143a04376b2a051ba40b240a3b8b7a8ba74a143a043a051ba40a3b8b7a8ba74a143a043a051b541b490ba40a3b8b7a8ba74a143b043a043a051ba40a3b8b7a8ba74a143a043b490ba40a3b8b7a8ba74b043a04342b0b490ba40a3b8a1b8b7a8b043a043b490ba40a3b8ba74b043b490ba40b193b043b490327073a470a4b384b084b043a043904380434031) = box27785_11_gram6_run96 :=
  run_from_eq row27785Orientation.signs 32 76 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a04376b275327351a0515341ba40b2403240a3b8b7a842b752b6b27673b475a4ba7454a3a143a043a051ba40b240a3b8b7a842b7ba74a143a04376b2a051ba40b240a3b8b7a8ba74a143a043a051ba40a3b8b7a8ba74a143a043a051b541b490ba40a3b8b7a8ba74a143b043a043a051ba40a3b8b7a8ba74a143a043b490ba40a3b8b7a8ba74b043a04342b0b490ba40a3b8a1b8b7a8b043a043b490ba40a3b8ba74b043b490ba40b193b043b490327073a470a4b384b084b043a043904380434031 box27785_11_gram6_run0_eq (run_from_eq row27785Orientation.signs 32 44 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a04376b275327351a0515341ba40b2403240a3b8b7a842b752b6b27673b475a4ba7454a3a143a043a051ba40b240a3b8b7a842b7ba74a143a04376b2a051ba40b240a3b8b7a8ba74a143a043a051ba40a3b8b7a8ba74a143a043a051b541b490ba40a3b8b7a8ba74a143b043a043a051ba40a3b8b7a8ba74a143a043b490ba40a3b8 box27785_11_gram6_run32_eq (run_from_eq row27785Orientation.signs 32 12 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a04376b275327351a0515341ba40b2403240a3b8b7a842b752b6b27673b475a4ba7454a3a143a043a051ba40b240a3b8b7a842b7ba74a143a04376b2a051ba40b240 box27785_11_gram6_run64_eq (box27785_11_gram6_run96_eq)))

private def box27785_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram6_run96 0 0 4 8 (-121339328908055) false).map Grid.toRows)
private def box27785_11_gram6_left : Option (Grid 12) := box27785_11_gram6_leftRows.map Grid.ofRows
private theorem box27785_11_gram6_left_eq : splitChild? row27785Orientation.signs box27785_11_gram6_run96 0 0 4 8 (-121339328908055) false = box27785_11_gram6_left := by decide +kernel

private def box27785_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram6_run96 0 0 4 8 (-121339328908055) true).map Grid.toRows)
private def box27785_11_gram6_right : Option (Grid 12) := box27785_11_gram6_rightRows.map Grid.ofRows
private theorem box27785_11_gram6_right_eq : splitChild? row27785Orientation.signs box27785_11_gram6_run96 0 0 4 8 (-121339328908055) true = box27785_11_gram6_right := by decide +kernel

private def box27785_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram6_left.bind (run row27785Orientation.signs 12 0x52b65273b543b24043b8428773b475a473a4a784b384b483))).map Grid.toRows)
private def box27785_11_gram7_run0 : Option (Grid 12) := box27785_11_gram7_run0Rows.map Grid.ofRows
private theorem box27785_11_gram7_run0_eq : (box27785_11_gram6_left.bind (run row27785Orientation.signs 12 0x52b65273b543b24043b8428773b475a473a4a784b384b483)) = box27785_11_gram7_run0 := by decide +kernel

private theorem box27785_11_gram7_run : box27785_11_gram6_left.bind (run row27785Orientation.signs 12 0x52b65273b543b24043b8428773b475a473a4a784b384b483) = box27785_11_gram7_run0 :=
  box27785_11_gram7_run0_eq

def box27785_11_gram7 : Tree 12 := .close 12 0x52b65273b543b24043b8428773b475a473a4a784b384b483
private theorem box27785_11_gram7_checked : box27785_11_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram7_run (by decide +kernel)

private def box27785_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram6_right.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617560b485a475a471a470a4ba7454a352a3a273a253a143a04376b26072753286b17351a0515341ba40b2403240a3b8b7a842b752b66485617573b485a475a471a470a4ba74a27454a35273a143a04376b2753286b186717351a0515341ba40b240a3b8b7a873a864b742b752b6b276617575a471a4a784a184ba7454a35273a143a04376b275327351a0515341ba40b2403240))).map Grid.toRows)
private def box27785_11_gram8_run0 : Option (Grid 12) := box27785_11_gram8_run0Rows.map Grid.ofRows
private theorem box27785_11_gram8_run0_eq : (box27785_11_gram6_right.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617560b485a475a471a470a4ba7454a352a3a273a253a143a04376b26072753286b17351a0515341ba40b2403240a3b8b7a842b752b66485617573b485a475a471a470a4ba74a27454a35273a143a04376b2753286b186717351a0515341ba40b240a3b8b7a873a864b742b752b6b276617575a471a4a784a184ba7454a35273a143a04376b275327351a0515341ba40b2403240)) = box27785_11_gram8_run0 := by decide +kernel

private def box27785_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram8_run0.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617560b485a475a471a470a4ba7454a352a3a273a253a143a04376b26072753286b17351a0515341ba40b2403240a3b8b7a842b752b66485617573b485a475a471a470a4ba74a27454a35273a143a04376b27532))).map Grid.toRows)
private def box27785_11_gram8_run32 : Option (Grid 12) := box27785_11_gram8_run32Rows.map Grid.ofRows
private theorem box27785_11_gram8_run32_eq : (box27785_11_gram8_run0.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617560b485a475a471a470a4ba7454a352a3a273a253a143a04376b26072753286b17351a0515341ba40b2403240a3b8b7a842b752b66485617573b485a475a471a470a4ba74a27454a35273a143a04376b27532)) = box27785_11_gram8_run32 := by decide +kernel

private def box27785_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram8_run32.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617560b485a475a471a470a4ba7454a352a3a273))).map Grid.toRows)
private def box27785_11_gram8_run64 : Option (Grid 12) := box27785_11_gram8_run64Rows.map Grid.ofRows
private theorem box27785_11_gram8_run64_eq : (box27785_11_gram8_run32.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617560b485a475a471a470a4ba7454a352a3a273)) = box27785_11_gram8_run64 := by decide +kernel

private def box27785_11_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram8_run64.bind (run row27785Orientation.signs 27 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a4))).map Grid.toRows)
private def box27785_11_gram8_run96 : Option (Grid 12) := box27785_11_gram8_run96Rows.map Grid.ofRows
private theorem box27785_11_gram8_run96_eq : (box27785_11_gram8_run64.bind (run row27785Orientation.signs 27 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a4)) = box27785_11_gram8_run96 := by decide +kernel

private theorem box27785_11_gram8_run : box27785_11_gram6_right.bind (run row27785Orientation.signs 123 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617560b485a475a471a470a4ba7454a352a3a273a253a143a04376b26072753286b17351a0515341ba40b2403240a3b8b7a842b752b66485617573b485a475a471a470a4ba74a27454a35273a143a04376b2753286b186717351a0515341ba40b240a3b8b7a873a864b742b752b6b276617575a471a4a784a184ba7454a35273a143a04376b275327351a0515341ba40b2403240) = box27785_11_gram8_run96 :=
  run_from_eq row27785Orientation.signs 32 91 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617560b485a475a471a470a4ba7454a352a3a273a253a143a04376b26072753286b17351a0515341ba40b2403240a3b8b7a842b752b66485617573b485a475a471a470a4ba74a27454a35273a143a04376b2753286b186717351a0515341ba40b240a3b8b7a873a864b742b752b6b276617575a471a4a784a184ba7454a35273a143a04376b275327351a0515341ba40b2403240 box27785_11_gram8_run0_eq (run_from_eq row27785Orientation.signs 32 59 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617560b485a475a471a470a4ba7454a352a3a273a253a143a04376b26072753286b17351a0515341ba40b2403240a3b8b7a842b752b66485617573b485a475a471a470a4ba74a27454a35273a143a04376b27532 box27785_11_gram8_run32_eq (run_from_eq row27785Orientation.signs 32 27 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617560b485a475a471a470a4ba7454a352a3a273 box27785_11_gram8_run64_eq (box27785_11_gram8_run96_eq)))

def box27785_11_gram8 : Tree 12 := .close 123 0x10b6b176b076617560b475a471a470a4b06454a3a14360727562706276b164b164818671a051b4907620a3b8b7a852b6617560b475a471a470a4ba74b06454a35273a1436072753276b17351a0515341ba40b24032407620a3b8b7a842b752b66485617560b485a475a471a470a4ba7454a352a3a273a253a143a04376b26072753286b17351a0515341ba40b2403240a3b8b7a842b752b66485617573b485a475a471a470a4ba74a27454a35273a143a04376b2753286b186717351a0515341ba40b240a3b8b7a873a864b742b752b6b276617575a471a4a784a184ba7454a35273a143a04376b275327351a0515341ba40b2403240
private theorem box27785_11_gram8_checked : box27785_11_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram8_run (by decide +kernel)

def box27785_11_gram6 : Tree 12 := .split 108 0xa3b8b7a842b761b752b6b27675a4ba7454a35273a143a04376b275327351a0515341ba40b2403240a3b8b7a842b752b6b27673b475a4ba7454a3a143a043a051ba40b240a3b8b7a842b7ba74a143a04376b2a051ba40b240a3b8b7a8ba74a143a043a051ba40a3b8b7a8ba74a143a043a051b541b490ba40a3b8b7a8ba74a143b043a043a051ba40a3b8b7a8ba74a143a043b490ba40a3b8b7a8ba74b043a04342b0b490ba40a3b8a1b8b7a8b043a043b490ba40a3b8ba74b043b490ba40b193b043b490327073a470a4b384b084b043a043904380434031 4 8 (-121339328908055) box27785_11_gram7 box27785_11_gram8
private theorem box27785_11_gram6_checked : box27785_11_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram6_run box27785_11_gram6_left_eq box27785_11_gram6_right_eq box27785_11_gram7_checked box27785_11_gram8_checked

def box27785_11_gram4 : Tree 12 := .split 2 0xa784a184 3 4 (72543045786766) box27785_11_gram5 box27785_11_gram6
private theorem box27785_11_gram4_checked : box27785_11_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram4_run box27785_11_gram4_left_eq box27785_11_gram4_right_eq box27785_11_gram5_checked box27785_11_gram6_checked

def box27785_11_gram2 : Tree 12 := .split 9 0xb481a095b19350439541b38454a391435431 4 8 (-133996003624119) box27785_11_gram3 box27785_11_gram4
private theorem box27785_11_gram2_checked : box27785_11_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram2_run box27785_11_gram2_left_eq box27785_11_gram2_right_eq box27785_11_gram3_checked box27785_11_gram4_checked

private def box27785_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram1_right.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_11_gram9_run0 : Option (Grid 12) := box27785_11_gram9_run0Rows.map Grid.ofRows
private theorem box27785_11_gram9_run0_eq : (box27785_11_gram1_right.bind (run row27785Orientation.signs 1 0xb384)) = box27785_11_gram9_run0 := by decide +kernel

private theorem box27785_11_gram9_run : box27785_11_gram1_right.bind (run row27785Orientation.signs 1 0xb384) = box27785_11_gram9_run0 :=
  box27785_11_gram9_run0_eq

def box27785_11_gram9 : Tree 12 := .close 1 0xb384
private theorem box27785_11_gram9_checked : box27785_11_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram9_run (by decide +kernel)

def box27785_11_gram1 : Tree 12 := .split 3 0x4287b1846481 3 4 (93721625326352) box27785_11_gram2 box27785_11_gram9
theorem box27785_11_gram1_checked : box27785_11_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram1_run box27785_11_gram1_left_eq box27785_11_gram1_right_eq box27785_11_gram2_checked box27785_11_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
