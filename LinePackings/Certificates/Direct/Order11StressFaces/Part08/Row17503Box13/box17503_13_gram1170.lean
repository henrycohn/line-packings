module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1169_left.bind (run row17503Orientation.signs 8 0x91a4a9419031938191a882a5a285718387a1))).map Grid.toRows)
private def box17503_13_gram1170_run0 : Option (Grid 11) := box17503_13_gram1170_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1170_run0_eq : (box17503_13_gram1169_left.bind (run row17503Orientation.signs 8 0x91a4a9419031938191a882a5a285718387a1)) = box17503_13_gram1170_run0 := by decide +kernel

private def box17503_13_gram1170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1170_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_13_gram1170_run8 : Option (Grid 11) := box17503_13_gram1170_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1170_run8_eq : (box17503_13_gram1170_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_13_gram1170_run8 := by decide +kernel

private theorem box17503_13_gram1170_run : box17503_13_gram1169_left.bind (run row17503Orientation.signs 9 0x91a4a9419031938191a882a5a285718387a1) = box17503_13_gram1170_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a4a9419031938191a882a5a285718387a1 box17503_13_gram1170_run0_eq (box17503_13_gram1170_run8_eq)

private def box17503_13_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1170_run8 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1170_left : Option (Grid 11) := box17503_13_gram1170_leftRows.map Grid.ofRows
private theorem box17503_13_gram1170_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1170_run8 0 0 1 8 (128102879811978) false = box17503_13_gram1170_left := by decide +kernel

private def box17503_13_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1170_run8 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1170_right : Option (Grid 11) := box17503_13_gram1170_rightRows.map Grid.ofRows
private theorem box17503_13_gram1170_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1170_run8 0 0 1 8 (128102879811978) true = box17503_13_gram1170_right := by decide +kernel

private def box17503_13_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1170_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram1171_run0 : Option (Grid 11) := box17503_13_gram1171_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1171_run0_eq : (box17503_13_gram1170_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram1171_run0 := by decide +kernel

private theorem box17503_13_gram1171_run : box17503_13_gram1170_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram1171_run0 :=
  box17503_13_gram1171_run0_eq

private def box17503_13_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1171_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram1171_left : Option (Grid 11) := box17503_13_gram1171_leftRows.map Grid.ofRows
private theorem box17503_13_gram1171_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1171_run0 0 0 1 10 (163102426405524) false = box17503_13_gram1171_left := by decide +kernel

private def box17503_13_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1171_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram1171_right : Option (Grid 11) := box17503_13_gram1171_rightRows.map Grid.ofRows
private theorem box17503_13_gram1171_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1171_run0 0 0 1 10 (163102426405524) true = box17503_13_gram1171_right := by decide +kernel

private def box17503_13_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1171_left.bind (run row17503Orientation.signs 8 0x619440818490908191a4a94164a991a484a1a371a941))).map Grid.toRows)
private def box17503_13_gram1172_run0 : Option (Grid 11) := box17503_13_gram1172_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1172_run0_eq : (box17503_13_gram1171_left.bind (run row17503Orientation.signs 8 0x619440818490908191a4a94164a991a484a1a371a941)) = box17503_13_gram1172_run0 := by decide +kernel

private def box17503_13_gram1172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1172_run0.bind (run row17503Orientation.signs 3 0x619440818490))).map Grid.toRows)
private def box17503_13_gram1172_run8 : Option (Grid 11) := box17503_13_gram1172_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1172_run8_eq : (box17503_13_gram1172_run0.bind (run row17503Orientation.signs 3 0x619440818490)) = box17503_13_gram1172_run8 := by decide +kernel

private theorem box17503_13_gram1172_run : box17503_13_gram1171_left.bind (run row17503Orientation.signs 11 0x619440818490908191a4a94164a991a484a1a371a941) = box17503_13_gram1172_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619440818490908191a4a94164a991a484a1a371a941 box17503_13_gram1172_run0_eq (box17503_13_gram1172_run8_eq)

private def box17503_13_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1172_run8 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram1172_left : Option (Grid 11) := box17503_13_gram1172_leftRows.map Grid.ofRows
private theorem box17503_13_gram1172_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1172_run8 0 0 8 10 (-138346814106351) false = box17503_13_gram1172_left := by decide +kernel

private def box17503_13_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1172_run8 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram1172_right : Option (Grid 11) := box17503_13_gram1172_rightRows.map Grid.ofRows
private theorem box17503_13_gram1172_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1172_run8 0 0 8 10 (-138346814106351) true = box17503_13_gram1172_right := by decide +kernel

private def box17503_13_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1172_left.bind (run row17503Orientation.signs 8 0x80a5a085506260818671657161a950a85198a098619495a39081a941648075a853a891a851a886a791a46084718387a184a1a981a0818671))).map Grid.toRows)
private def box17503_13_gram1173_run0 : Option (Grid 11) := box17503_13_gram1173_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1173_run0_eq : (box17503_13_gram1172_left.bind (run row17503Orientation.signs 8 0x80a5a085506260818671657161a950a85198a098619495a39081a941648075a853a891a851a886a791a46084718387a184a1a981a0818671)) = box17503_13_gram1173_run0 := by decide +kernel

private def box17503_13_gram1173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1173_run0.bind (run row17503Orientation.signs 8 0x80a5a085506260818671657161a950a85198a098619495a39081a941648075a853a891a851a886a7))).map Grid.toRows)
private def box17503_13_gram1173_run8 : Option (Grid 11) := box17503_13_gram1173_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1173_run8_eq : (box17503_13_gram1173_run0.bind (run row17503Orientation.signs 8 0x80a5a085506260818671657161a950a85198a098619495a39081a941648075a853a891a851a886a7)) = box17503_13_gram1173_run8 := by decide +kernel

private def box17503_13_gram1173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1173_run8.bind (run row17503Orientation.signs 8 0x80a5a085506260818671657161a950a85198a098619495a3))).map Grid.toRows)
private def box17503_13_gram1173_run16 : Option (Grid 11) := box17503_13_gram1173_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1173_run16_eq : (box17503_13_gram1173_run8.bind (run row17503Orientation.signs 8 0x80a5a085506260818671657161a950a85198a098619495a3)) = box17503_13_gram1173_run16 := by decide +kernel

private def box17503_13_gram1173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1173_run16.bind (run row17503Orientation.signs 4 0x80a5a08550626081))).map Grid.toRows)
private def box17503_13_gram1173_run24 : Option (Grid 11) := box17503_13_gram1173_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1173_run24_eq : (box17503_13_gram1173_run16.bind (run row17503Orientation.signs 4 0x80a5a08550626081)) = box17503_13_gram1173_run24 := by decide +kernel

private theorem box17503_13_gram1173_run : box17503_13_gram1172_left.bind (run row17503Orientation.signs 28 0x80a5a085506260818671657161a950a85198a098619495a39081a941648075a853a891a851a886a791a46084718387a184a1a981a0818671) = box17503_13_gram1173_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x80a5a085506260818671657161a950a85198a098619495a39081a941648075a853a891a851a886a791a46084718387a184a1a981a0818671 box17503_13_gram1173_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x80a5a085506260818671657161a950a85198a098619495a39081a941648075a853a891a851a886a7 box17503_13_gram1173_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x80a5a085506260818671657161a950a85198a098619495a3 box17503_13_gram1173_run16_eq (box17503_13_gram1173_run24_eq)))

def box17503_13_gram1173 : Tree 11 := .close 28 0x80a5a085506260818671657161a950a85198a098619495a39081a941648075a853a891a851a886a791a46084718387a184a1a981a0818671
private theorem box17503_13_gram1173_checked : box17503_13_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1172_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1173_run (by decide +kernel)

private def box17503_13_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1172_right.bind (run row17503Orientation.signs 8 0x86716194648086716194648086716194648086716194648095a88671619495a39381648053a891a88671))).map Grid.toRows)
private def box17503_13_gram1174_run0 : Option (Grid 11) := box17503_13_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1174_run0_eq : (box17503_13_gram1172_right.bind (run row17503Orientation.signs 8 0x86716194648086716194648086716194648086716194648095a88671619495a39381648053a891a88671)) = box17503_13_gram1174_run0 := by decide +kernel

private def box17503_13_gram1174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1174_run0.bind (run row17503Orientation.signs 8 0x86716194648086716194648086716194648086716194648095a8))).map Grid.toRows)
private def box17503_13_gram1174_run8 : Option (Grid 11) := box17503_13_gram1174_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1174_run8_eq : (box17503_13_gram1174_run0.bind (run row17503Orientation.signs 8 0x86716194648086716194648086716194648086716194648095a8)) = box17503_13_gram1174_run8 := by decide +kernel

private def box17503_13_gram1174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1174_run8.bind (run row17503Orientation.signs 5 0x86716194648086716194))).map Grid.toRows)
private def box17503_13_gram1174_run16 : Option (Grid 11) := box17503_13_gram1174_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1174_run16_eq : (box17503_13_gram1174_run8.bind (run row17503Orientation.signs 5 0x86716194648086716194)) = box17503_13_gram1174_run16 := by decide +kernel

private theorem box17503_13_gram1174_run : box17503_13_gram1172_right.bind (run row17503Orientation.signs 21 0x86716194648086716194648086716194648086716194648095a88671619495a39381648053a891a88671) = box17503_13_gram1174_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x86716194648086716194648086716194648086716194648095a88671619495a39381648053a891a88671 box17503_13_gram1174_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x86716194648086716194648086716194648086716194648095a8 box17503_13_gram1174_run8_eq (box17503_13_gram1174_run16_eq))

private def box17503_13_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1174_run16 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram1174_left : Option (Grid 11) := box17503_13_gram1174_leftRows.map Grid.ofRows
private theorem box17503_13_gram1174_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1174_run16 0 0 1 8 (116080718971593) false = box17503_13_gram1174_left := by decide +kernel

private def box17503_13_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1174_run16 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram1174_right : Option (Grid 11) := box17503_13_gram1174_rightRows.map Grid.ofRows
private theorem box17503_13_gram1174_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1174_run16 0 0 1 8 (116080718971593) true = box17503_13_gram1174_right := by decide +kernel

private def box17503_13_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1174_left.bind (run row17503Orientation.signs 8 0x9062605292a16081a2518690218021506520612050a861949062605292a1a0816480215051a850a85198a098608484a1a0819081408186718031))).map Grid.toRows)
private def box17503_13_gram1175_run0 : Option (Grid 11) := box17503_13_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1175_run0_eq : (box17503_13_gram1174_left.bind (run row17503Orientation.signs 8 0x9062605292a16081a2518690218021506520612050a861949062605292a1a0816480215051a850a85198a098608484a1a0819081408186718031)) = box17503_13_gram1175_run0 := by decide +kernel

private def box17503_13_gram1175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1175_run0.bind (run row17503Orientation.signs 8 0x9062605292a16081a2518690218021506520612050a861949062605292a1a0816480215051a850a85198))).map Grid.toRows)
private def box17503_13_gram1175_run8 : Option (Grid 11) := box17503_13_gram1175_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1175_run8_eq : (box17503_13_gram1175_run0.bind (run row17503Orientation.signs 8 0x9062605292a16081a2518690218021506520612050a861949062605292a1a0816480215051a850a85198)) = box17503_13_gram1175_run8 := by decide +kernel

private def box17503_13_gram1175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1175_run8.bind (run row17503Orientation.signs 8 0x9062605292a16081a2518690218021506520612050a861949062))).map Grid.toRows)
private def box17503_13_gram1175_run16 : Option (Grid 11) := box17503_13_gram1175_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1175_run16_eq : (box17503_13_gram1175_run8.bind (run row17503Orientation.signs 8 0x9062605292a16081a2518690218021506520612050a861949062)) = box17503_13_gram1175_run16 := by decide +kernel

private def box17503_13_gram1175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1175_run16.bind (run row17503Orientation.signs 5 0x9062605292a16081a251))).map Grid.toRows)
private def box17503_13_gram1175_run24 : Option (Grid 11) := box17503_13_gram1175_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1175_run24_eq : (box17503_13_gram1175_run16.bind (run row17503Orientation.signs 5 0x9062605292a16081a251)) = box17503_13_gram1175_run24 := by decide +kernel

private theorem box17503_13_gram1175_run : box17503_13_gram1174_left.bind (run row17503Orientation.signs 29 0x9062605292a16081a2518690218021506520612050a861949062605292a1a0816480215051a850a85198a098608484a1a0819081408186718031) = box17503_13_gram1175_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9062605292a16081a2518690218021506520612050a861949062605292a1a0816480215051a850a85198a098608484a1a0819081408186718031 box17503_13_gram1175_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9062605292a16081a2518690218021506520612050a861949062605292a1a0816480215051a850a85198 box17503_13_gram1175_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605292a16081a2518690218021506520612050a861949062 box17503_13_gram1175_run16_eq (box17503_13_gram1175_run24_eq)))

def box17503_13_gram1175 : Tree 11 := .close 29 0x9062605292a16081a2518690218021506520612050a861949062605292a1a0816480215051a850a85198a098608484a1a0819081408186718031
private theorem box17503_13_gram1175_checked : box17503_13_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1174_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1175_run (by decide +kernel)

private def box17503_13_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1174_right.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a941849064802150652075a853a891a861a851a850a85198a09891a46194608454a3718387a184a1a981a3814381a08190814081867180316480))).map Grid.toRows)
private def box17503_13_gram1176_run0 : Option (Grid 11) := box17503_13_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1176_run0_eq : (box17503_13_gram1174_right.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a941849064802150652075a853a891a861a851a850a85198a09891a46194608454a3718387a184a1a981a3814381a08190814081867180316480)) = box17503_13_gram1176_run0 := by decide +kernel

private def box17503_13_gram1176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1176_run0.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a941849064802150652075a853a891a861a851a850a85198a09891a46194608454a3718387a184a1a981))).map Grid.toRows)
private def box17503_13_gram1176_run8 : Option (Grid 11) := box17503_13_gram1176_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1176_run8_eq : (box17503_13_gram1176_run0.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a941849064802150652075a853a891a861a851a850a85198a09891a46194608454a3718387a184a1a981)) = box17503_13_gram1176_run8 := by decide +kernel

private def box17503_13_gram1176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1176_run8.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a941849064802150652075a853a891a861a851a850a85198a098))).map Grid.toRows)
private def box17503_13_gram1176_run16 : Option (Grid 11) := box17503_13_gram1176_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1176_run16_eq : (box17503_13_gram1176_run8.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a941849064802150652075a853a891a861a851a850a85198a098)) = box17503_13_gram1176_run16 := by decide +kernel

private def box17503_13_gram1176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1176_run16.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a9418490648021506520))).map Grid.toRows)
private def box17503_13_gram1176_run24 : Option (Grid 11) := box17503_13_gram1176_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1176_run24_eq : (box17503_13_gram1176_run16.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a9418490648021506520)) = box17503_13_gram1176_run24 := by decide +kernel

private def box17503_13_gram1176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1176_run24.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194609495a39062605292a1938190814081))).map Grid.toRows)
private def box17503_13_gram1176_run32 : Option (Grid 11) := box17503_13_gram1176_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1176_run32_eq : (box17503_13_gram1176_run24.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194609495a39062605292a1938190814081)) = box17503_13_gram1176_run32 := by decide +kernel

private def box17503_13_gram1176_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1176_run32.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194))).map Grid.toRows)
private def box17503_13_gram1176_run40 : Option (Grid 11) := box17503_13_gram1176_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1176_run40_eq : (box17503_13_gram1176_run32.bind (run row17503Orientation.signs 8 0x729197617261725161802180215082406120509842966194)) = box17503_13_gram1176_run40 := by decide +kernel

private def box17503_13_gram1176_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1176_run40.bind (run row17503Orientation.signs 4 0x7291976172617251))).map Grid.toRows)
private def box17503_13_gram1176_run48 : Option (Grid 11) := box17503_13_gram1176_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1176_run48_eq : (box17503_13_gram1176_run40.bind (run row17503Orientation.signs 4 0x7291976172617251)) = box17503_13_gram1176_run48 := by decide +kernel

private theorem box17503_13_gram1176_run : box17503_13_gram1174_right.bind (run row17503Orientation.signs 52 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a941849064802150652075a853a891a861a851a850a85198a09891a46194608454a3718387a184a1a981a3814381a08190814081867180316480) = box17503_13_gram1176_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a941849064802150652075a853a891a861a851a850a85198a09891a46194608454a3718387a184a1a981a3814381a08190814081867180316480 box17503_13_gram1176_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a941849064802150652075a853a891a861a851a850a85198a09891a46194608454a3718387a184a1a981 box17503_13_gram1176_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a941849064802150652075a853a891a861a851a850a85198a098 box17503_13_gram1176_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a9418490648021506520 box17503_13_gram1176_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x729197617261725161802180215082406120509842966194609495a39062605292a1938190814081 box17503_13_gram1176_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x729197617261725161802180215082406120509842966194 box17503_13_gram1176_run40_eq (box17503_13_gram1176_run48_eq))))))

def box17503_13_gram1176 : Tree 11 := .close 52 0x729197617261725161802180215082406120509842966194609495a39062605292a19381908140818671a2514251a941849064802150652075a853a891a861a851a850a85198a09891a46194608454a3718387a184a1a981a3814381a08190814081867180316480
private theorem box17503_13_gram1176_checked : box17503_13_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1174_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1176_run (by decide +kernel)

def box17503_13_gram1174 : Tree 11 := .split 21 0x86716194648086716194648086716194648086716194648095a88671619495a39381648053a891a88671 1 8 (116080718971593) box17503_13_gram1175 box17503_13_gram1176
private theorem box17503_13_gram1174_checked : box17503_13_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1172_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1174_run box17503_13_gram1174_left_eq box17503_13_gram1174_right_eq box17503_13_gram1175_checked box17503_13_gram1176_checked

def box17503_13_gram1172 : Tree 11 := .split 11 0x619440818490908191a4a94164a991a484a1a371a941 8 10 (-138346814106351) box17503_13_gram1173 box17503_13_gram1174
private theorem box17503_13_gram1172_checked : box17503_13_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1171_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1172_run box17503_13_gram1172_left_eq box17503_13_gram1172_right_eq box17503_13_gram1173_checked box17503_13_gram1174_checked

private def box17503_13_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1171_right.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519891a461946084508495a36052849193818671a94191a46194508454a34381a371a941648075a853a891a886a7718387a184a140a1a081a371a031))).map Grid.toRows)
private def box17503_13_gram1177_run0 : Option (Grid 11) := box17503_13_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1177_run0_eq : (box17503_13_gram1171_right.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519891a461946084508495a36052849193818671a94191a46194508454a34381a371a941648075a853a891a886a7718387a184a140a1a081a371a031)) = box17503_13_gram1177_run0 := by decide +kernel

private def box17503_13_gram1177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1177_run0.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519891a461946084508495a36052849193818671a94191a46194508454a34381a371a941648075a853a891a8))).map Grid.toRows)
private def box17503_13_gram1177_run8 : Option (Grid 11) := box17503_13_gram1177_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1177_run8_eq : (box17503_13_gram1177_run0.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519891a461946084508495a36052849193818671a94191a46194508454a34381a371a941648075a853a891a8)) = box17503_13_gram1177_run8 := by decide +kernel

private def box17503_13_gram1177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1177_run8.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519891a461946084508495a36052849193818671a94191a461945084))).map Grid.toRows)
private def box17503_13_gram1177_run16 : Option (Grid 11) := box17503_13_gram1177_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1177_run16_eq : (box17503_13_gram1177_run8.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519891a461946084508495a36052849193818671a94191a461945084)) = box17503_13_gram1177_run16 := by decide +kernel

private def box17503_13_gram1177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1177_run16.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519891a461946084508495a3))).map Grid.toRows)
private def box17503_13_gram1177_run24 : Option (Grid 11) := box17503_13_gram1177_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1177_run24_eq : (box17503_13_gram1177_run16.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519891a461946084508495a3)) = box17503_13_gram1177_run24 := by decide +kernel

private def box17503_13_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1177_run24.bind (run row17503Orientation.signs 4 0x6052608186716571))).map Grid.toRows)
private def box17503_13_gram1177_run32 : Option (Grid 11) := box17503_13_gram1177_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1177_run32_eq : (box17503_13_gram1177_run24.bind (run row17503Orientation.signs 4 0x6052608186716571)) = box17503_13_gram1177_run32 := by decide +kernel

private theorem box17503_13_gram1177_run : box17503_13_gram1171_right.bind (run row17503Orientation.signs 36 0x6052608186716571618061a9519891a461946084508495a36052849193818671a94191a46194508454a34381a371a941648075a853a891a886a7718387a184a140a1a081a371a031) = box17503_13_gram1177_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x6052608186716571618061a9519891a461946084508495a36052849193818671a94191a46194508454a34381a371a941648075a853a891a886a7718387a184a140a1a081a371a031 box17503_13_gram1177_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x6052608186716571618061a9519891a461946084508495a36052849193818671a94191a46194508454a34381a371a941648075a853a891a8 box17503_13_gram1177_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x6052608186716571618061a9519891a461946084508495a36052849193818671a94191a461945084 box17503_13_gram1177_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x6052608186716571618061a9519891a461946084508495a3 box17503_13_gram1177_run24_eq (box17503_13_gram1177_run32_eq))))

def box17503_13_gram1177 : Tree 11 := .close 36 0x6052608186716571618061a9519891a461946084508495a36052849193818671a94191a46194508454a34381a371a941648075a853a891a886a7718387a184a140a1a081a371a031
private theorem box17503_13_gram1177_checked : box17503_13_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1171_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1177_run (by decide +kernel)

def box17503_13_gram1171 : Tree 11 := .split 1 0x8031 1 10 (163102426405524) box17503_13_gram1172 box17503_13_gram1177
private theorem box17503_13_gram1171_checked : box17503_13_gram1171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1170_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1171_run box17503_13_gram1171_left_eq box17503_13_gram1171_right_eq box17503_13_gram1172_checked box17503_13_gram1177_checked

private def box17503_13_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1170_right.bind (run row17503Orientation.signs 8 0x90626052608186716571903181a961a993a8519891a4a19461946084508495a354a392a340a18491a39143919381a94164a975a853a891a891a47183867387a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram1178_run0 : Option (Grid 11) := box17503_13_gram1178_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1178_run0_eq : (box17503_13_gram1170_right.bind (run row17503Orientation.signs 8 0x90626052608186716571903181a961a993a8519891a4a19461946084508495a354a392a340a18491a39143919381a94164a975a853a891a891a47183867387a1a981a381a0818031)) = box17503_13_gram1178_run0 := by decide +kernel

private def box17503_13_gram1178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1178_run0.bind (run row17503Orientation.signs 8 0x90626052608186716571903181a961a993a8519891a4a19461946084508495a354a392a340a18491a39143919381a94164a975a853a891a8))).map Grid.toRows)
private def box17503_13_gram1178_run8 : Option (Grid 11) := box17503_13_gram1178_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1178_run8_eq : (box17503_13_gram1178_run0.bind (run row17503Orientation.signs 8 0x90626052608186716571903181a961a993a8519891a4a19461946084508495a354a392a340a18491a39143919381a94164a975a853a891a8)) = box17503_13_gram1178_run8 := by decide +kernel

private def box17503_13_gram1178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1178_run8.bind (run row17503Orientation.signs 8 0x90626052608186716571903181a961a993a8519891a4a19461946084508495a354a392a340a18491))).map Grid.toRows)
private def box17503_13_gram1178_run16 : Option (Grid 11) := box17503_13_gram1178_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1178_run16_eq : (box17503_13_gram1178_run8.bind (run row17503Orientation.signs 8 0x90626052608186716571903181a961a993a8519891a4a19461946084508495a354a392a340a18491)) = box17503_13_gram1178_run16 := by decide +kernel

private def box17503_13_gram1178_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1178_run16.bind (run row17503Orientation.signs 8 0x90626052608186716571903181a961a993a8519891a4a194))).map Grid.toRows)
private def box17503_13_gram1178_run24 : Option (Grid 11) := box17503_13_gram1178_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1178_run24_eq : (box17503_13_gram1178_run16.bind (run row17503Orientation.signs 8 0x90626052608186716571903181a961a993a8519891a4a194)) = box17503_13_gram1178_run24 := by decide +kernel

private def box17503_13_gram1178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1178_run24.bind (run row17503Orientation.signs 4 0x9062605260818671))).map Grid.toRows)
private def box17503_13_gram1178_run32 : Option (Grid 11) := box17503_13_gram1178_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1178_run32_eq : (box17503_13_gram1178_run24.bind (run row17503Orientation.signs 4 0x9062605260818671)) = box17503_13_gram1178_run32 := by decide +kernel

private theorem box17503_13_gram1178_run : box17503_13_gram1170_right.bind (run row17503Orientation.signs 36 0x90626052608186716571903181a961a993a8519891a4a19461946084508495a354a392a340a18491a39143919381a94164a975a853a891a891a47183867387a1a981a381a0818031) = box17503_13_gram1178_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x90626052608186716571903181a961a993a8519891a4a19461946084508495a354a392a340a18491a39143919381a94164a975a853a891a891a47183867387a1a981a381a0818031 box17503_13_gram1178_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x90626052608186716571903181a961a993a8519891a4a19461946084508495a354a392a340a18491a39143919381a94164a975a853a891a8 box17503_13_gram1178_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x90626052608186716571903181a961a993a8519891a4a19461946084508495a354a392a340a18491 box17503_13_gram1178_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x90626052608186716571903181a961a993a8519891a4a194 box17503_13_gram1178_run24_eq (box17503_13_gram1178_run32_eq))))

def box17503_13_gram1178 : Tree 11 := .close 36 0x90626052608186716571903181a961a993a8519891a4a19461946084508495a354a392a340a18491a39143919381a94164a975a853a891a891a47183867387a1a981a381a0818031
private theorem box17503_13_gram1178_checked : box17503_13_gram1178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1170_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1178_run (by decide +kernel)

def box17503_13_gram1170 : Tree 11 := .split 9 0x91a4a9419031938191a882a5a285718387a1 1 8 (128102879811978) box17503_13_gram1171 box17503_13_gram1178
theorem box17503_13_gram1170_checked : box17503_13_gram1170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1169_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1170_run box17503_13_gram1170_left_eq box17503_13_gram1170_right_eq box17503_13_gram1171_checked box17503_13_gram1178_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
