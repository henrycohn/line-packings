module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram903_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_13_gram909_run0 : Option (Grid 11) := box36647_13_gram909_run0Rows.map Grid.ofRows
private theorem box36647_13_gram909_run0_eq : (box36647_13_gram903_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_13_gram909_run0 := by decide +kernel

private theorem box36647_13_gram909_run : box36647_13_gram903_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_13_gram909_run0 :=
  box36647_13_gram909_run0_eq

private def box36647_13_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram909_run0 0 0 4 5 (175480232555112) false).map Grid.toRows)
private def box36647_13_gram909_left : Option (Grid 11) := box36647_13_gram909_leftRows.map Grid.ofRows
private theorem box36647_13_gram909_left_eq : splitChild? row36647Orientation.signs box36647_13_gram909_run0 0 0 4 5 (175480232555112) false = box36647_13_gram909_left := by decide +kernel

private def box36647_13_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram909_run0 0 0 4 5 (175480232555112) true).map Grid.toRows)
private def box36647_13_gram909_right : Option (Grid 11) := box36647_13_gram909_rightRows.map Grid.ofRows
private theorem box36647_13_gram909_right_eq : splitChild? row36647Orientation.signs box36647_13_gram909_run0 0 0 4 5 (175480232555112) true = box36647_13_gram909_right := by decide +kernel

private def box36647_13_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram909_left.bind (run row36647Orientation.signs 5 0x91547154745140515041))).map Grid.toRows)
private def box36647_13_gram910_run0 : Option (Grid 11) := box36647_13_gram910_run0Rows.map Grid.ofRows
private theorem box36647_13_gram910_run0_eq : (box36647_13_gram909_left.bind (run row36647Orientation.signs 5 0x91547154745140515041)) = box36647_13_gram910_run0 := by decide +kernel

private theorem box36647_13_gram910_run : box36647_13_gram909_left.bind (run row36647Orientation.signs 5 0x91547154745140515041) = box36647_13_gram910_run0 :=
  box36647_13_gram910_run0_eq

private def box36647_13_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram910_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
private def box36647_13_gram910_left : Option (Grid 11) := box36647_13_gram910_leftRows.map Grid.ofRows
private theorem box36647_13_gram910_left_eq : splitChild? row36647Orientation.signs box36647_13_gram910_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram910_left := by decide +kernel

private def box36647_13_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram910_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
private def box36647_13_gram910_right : Option (Grid 11) := box36647_13_gram910_rightRows.map Grid.ofRows
private theorem box36647_13_gram910_right_eq : splitChild? row36647Orientation.signs box36647_13_gram910_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram910_right := by decide +kernel

private def box36647_13_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram910_left.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474967691715474966152769121a66184615281a921a9927691a47694a9647154a496746598648654))).map Grid.toRows)
private def box36647_13_gram911_run0 : Option (Grid 11) := box36647_13_gram911_run0Rows.map Grid.ofRows
private theorem box36647_13_gram911_run0_eq : (box36647_13_gram910_left.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474967691715474966152769121a66184615281a921a9927691a47694a9647154a496746598648654)) = box36647_13_gram911_run0 := by decide +kernel

private def box36647_13_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram911_run0.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474967691715474966152769121a66184615281a921a99276))).map Grid.toRows)
private def box36647_13_gram911_run8 : Option (Grid 11) := box36647_13_gram911_run8Rows.map Grid.ofRows
private theorem box36647_13_gram911_run8_eq : (box36647_13_gram911_run0.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474967691715474966152769121a66184615281a921a99276)) = box36647_13_gram911_run8 := by decide +kernel

private def box36647_13_gram911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram911_run8.bind (run row36647Orientation.signs 8 0x71547496769171547496769171547496769171547496))).map Grid.toRows)
private def box36647_13_gram911_run16 : Option (Grid 11) := box36647_13_gram911_run16Rows.map Grid.ofRows
private theorem box36647_13_gram911_run16_eq : (box36647_13_gram911_run8.bind (run row36647Orientation.signs 8 0x71547496769171547496769171547496769171547496)) = box36647_13_gram911_run16 := by decide +kernel

private def box36647_13_gram911_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram911_run16.bind (run row36647Orientation.signs 3 0x715474967691))).map Grid.toRows)
private def box36647_13_gram911_run24 : Option (Grid 11) := box36647_13_gram911_run24Rows.map Grid.ofRows
private theorem box36647_13_gram911_run24_eq : (box36647_13_gram911_run16.bind (run row36647Orientation.signs 3 0x715474967691)) = box36647_13_gram911_run24 := by decide +kernel

private theorem box36647_13_gram911_run : box36647_13_gram910_left.bind (run row36647Orientation.signs 27 0x715474967691715474967691715474967691715474966152769121a66184615281a921a9927691a47694a9647154a496746598648654) = box36647_13_gram911_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x715474967691715474967691715474967691715474966152769121a66184615281a921a9927691a47694a9647154a496746598648654 box36647_13_gram911_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x715474967691715474967691715474967691715474966152769121a66184615281a921a99276 box36647_13_gram911_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x71547496769171547496769171547496769171547496 box36647_13_gram911_run16_eq (box36647_13_gram911_run24_eq)))

private def box36647_13_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram911_run24 0 0 5 6 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram911_left : Option (Grid 11) := box36647_13_gram911_leftRows.map Grid.ofRows
private theorem box36647_13_gram911_left_eq : splitChild? row36647Orientation.signs box36647_13_gram911_run24 0 0 5 6 (76457783358413) false = box36647_13_gram911_left := by decide +kernel

private def box36647_13_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram911_run24 0 0 5 6 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram911_right : Option (Grid 11) := box36647_13_gram911_rightRows.map Grid.ofRows
private theorem box36647_13_gram911_right_eq : splitChild? row36647Orientation.signs box36647_13_gram911_run24 0 0 5 6 (76457783358413) true = box36647_13_gram911_right := by decide +kernel

private def box36647_13_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram911_left.bind (run row36647Orientation.signs 8 0xa7917154a96174966152769182a67465a26521656152))).map Grid.toRows)
private def box36647_13_gram912_run0 : Option (Grid 11) := box36647_13_gram912_run0Rows.map Grid.ofRows
private theorem box36647_13_gram912_run0_eq : (box36647_13_gram911_left.bind (run row36647Orientation.signs 8 0xa7917154a96174966152769182a67465a26521656152)) = box36647_13_gram912_run0 := by decide +kernel

private def box36647_13_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram912_run0.bind (run row36647Orientation.signs 3 0xa7917154a961))).map Grid.toRows)
private def box36647_13_gram912_run8 : Option (Grid 11) := box36647_13_gram912_run8Rows.map Grid.ofRows
private theorem box36647_13_gram912_run8_eq : (box36647_13_gram912_run0.bind (run row36647Orientation.signs 3 0xa7917154a961)) = box36647_13_gram912_run8 := by decide +kernel

private theorem box36647_13_gram912_run : box36647_13_gram911_left.bind (run row36647Orientation.signs 11 0xa7917154a96174966152769182a67465a26521656152) = box36647_13_gram912_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa7917154a96174966152769182a67465a26521656152 box36647_13_gram912_run0_eq (box36647_13_gram912_run8_eq)

private def box36647_13_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram912_run8 0 0 4 5 (163102426405524) false).map Grid.toRows)
private def box36647_13_gram912_left : Option (Grid 11) := box36647_13_gram912_leftRows.map Grid.ofRows
private theorem box36647_13_gram912_left_eq : splitChild? row36647Orientation.signs box36647_13_gram912_run8 0 0 4 5 (163102426405524) false = box36647_13_gram912_left := by decide +kernel

private def box36647_13_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram912_run8 0 0 4 5 (163102426405524) true).map Grid.toRows)
private def box36647_13_gram912_right : Option (Grid 11) := box36647_13_gram912_rightRows.map Grid.ofRows
private theorem box36647_13_gram912_right_eq : splitChild? row36647Orientation.signs box36647_13_gram912_run8 0 0 4 5 (163102426405524) true = box36647_13_gram912_right := by decide +kernel

private def box36647_13_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram912_left.bind (run row36647Orientation.signs 8 0x7496769171547496769171547496769171547496769150417154749676914051854191a481a47154504242a5a475a7656184815476914251))).map Grid.toRows)
private def box36647_13_gram913_run0 : Option (Grid 11) := box36647_13_gram913_run0Rows.map Grid.ofRows
private theorem box36647_13_gram913_run0_eq : (box36647_13_gram912_left.bind (run row36647Orientation.signs 8 0x7496769171547496769171547496769171547496769150417154749676914051854191a481a47154504242a5a475a7656184815476914251)) = box36647_13_gram913_run0 := by decide +kernel

private def box36647_13_gram913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram913_run0.bind (run row36647Orientation.signs 8 0x7496769171547496769171547496769171547496769150417154749676914051854191a481a47154))).map Grid.toRows)
private def box36647_13_gram913_run8 : Option (Grid 11) := box36647_13_gram913_run8Rows.map Grid.ofRows
private theorem box36647_13_gram913_run8_eq : (box36647_13_gram913_run0.bind (run row36647Orientation.signs 8 0x7496769171547496769171547496769171547496769150417154749676914051854191a481a47154)) = box36647_13_gram913_run8 := by decide +kernel

private def box36647_13_gram913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram913_run8.bind (run row36647Orientation.signs 8 0x749676917154749676917154749676917154749676915041))).map Grid.toRows)
private def box36647_13_gram913_run16 : Option (Grid 11) := box36647_13_gram913_run16Rows.map Grid.ofRows
private theorem box36647_13_gram913_run16_eq : (box36647_13_gram913_run8.bind (run row36647Orientation.signs 8 0x749676917154749676917154749676917154749676915041)) = box36647_13_gram913_run16 := by decide +kernel

private def box36647_13_gram913_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram913_run16.bind (run row36647Orientation.signs 4 0x7496769171547496))).map Grid.toRows)
private def box36647_13_gram913_run24 : Option (Grid 11) := box36647_13_gram913_run24Rows.map Grid.ofRows
private theorem box36647_13_gram913_run24_eq : (box36647_13_gram913_run16.bind (run row36647Orientation.signs 4 0x7496769171547496)) = box36647_13_gram913_run24 := by decide +kernel

private theorem box36647_13_gram913_run : box36647_13_gram912_left.bind (run row36647Orientation.signs 28 0x7496769171547496769171547496769171547496769150417154749676914051854191a481a47154504242a5a475a7656184815476914251) = box36647_13_gram913_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x7496769171547496769171547496769171547496769150417154749676914051854191a481a47154504242a5a475a7656184815476914251 box36647_13_gram913_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x7496769171547496769171547496769171547496769150417154749676914051854191a481a47154 box36647_13_gram913_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x749676917154749676917154749676917154749676915041 box36647_13_gram913_run16_eq (box36647_13_gram913_run24_eq)))

private def box36647_13_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram913_run24 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram913_left : Option (Grid 11) := box36647_13_gram913_leftRows.map Grid.ofRows
private theorem box36647_13_gram913_left_eq : splitChild? row36647Orientation.signs box36647_13_gram913_run24 0 0 4 6 (-187858038704700) false = box36647_13_gram913_left := by decide +kernel

private def box36647_13_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram913_run24 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram913_right : Option (Grid 11) := box36647_13_gram913_rightRows.map Grid.ofRows
private theorem box36647_13_gram913_right_eq : splitChild? row36647Orientation.signs box36647_13_gram913_run24 0 0 4 6 (-187858038704700) true = box36647_13_gram913_right := by decide +kernel

private def box36647_13_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram913_left.bind (run row36647Orientation.signs 2 0xa054a496))).map Grid.toRows)
private def box36647_13_gram914_run0 : Option (Grid 11) := box36647_13_gram914_run0Rows.map Grid.ofRows
private theorem box36647_13_gram914_run0_eq : (box36647_13_gram913_left.bind (run row36647Orientation.signs 2 0xa054a496)) = box36647_13_gram914_run0 := by decide +kernel

private theorem box36647_13_gram914_run : box36647_13_gram913_left.bind (run row36647Orientation.signs 2 0xa054a496) = box36647_13_gram914_run0 :=
  box36647_13_gram914_run0_eq

def box36647_13_gram914 : Tree 11 := .close 2 0xa054a496
private theorem box36647_13_gram914_checked : box36647_13_gram914.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram913_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram914_run (by decide +kernel)

private def box36647_13_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram913_right.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a342873276913240749691547154438276914051321043a874963176a3856385716595a48254534250427691a96142513270312042a621656184956471547042))).map Grid.toRows)
private def box36647_13_gram915_run0 : Option (Grid 11) := box36647_13_gram915_run0Rows.map Grid.ofRows
private theorem box36647_13_gram915_run0_eq : (box36647_13_gram913_right.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a342873276913240749691547154438276914051321043a874963176a3856385716595a48254534250427691a96142513270312042a621656184956471547042)) = box36647_13_gram915_run0 := by decide +kernel

private def box36647_13_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram915_run0.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a342873276913240749691547154438276914051321043a874963176a3856385716595a48254534250427691a9614251))).map Grid.toRows)
private def box36647_13_gram915_run8 : Option (Grid 11) := box36647_13_gram915_run8Rows.map Grid.ofRows
private theorem box36647_13_gram915_run8_eq : (box36647_13_gram915_run0.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a342873276913240749691547154438276914051321043a874963176a3856385716595a48254534250427691a9614251)) = box36647_13_gram915_run8 := by decide +kernel

private def box36647_13_gram915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram915_run8.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a342873276913240749691547154438276914051321043a874963176a3856385))).map Grid.toRows)
private def box36647_13_gram915_run16 : Option (Grid 11) := box36647_13_gram915_run16Rows.map Grid.ofRows
private theorem box36647_13_gram915_run16_eq : (box36647_13_gram915_run8.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a342873276913240749691547154438276914051321043a874963176a3856385)) = box36647_13_gram915_run16 := by decide +kernel

private def box36647_13_gram915_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram915_run16.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a3428732769132407496915471544382))).map Grid.toRows)
private def box36647_13_gram915_run24 : Option (Grid 11) := box36647_13_gram915_run24Rows.map Grid.ofRows
private theorem box36647_13_gram915_run24_eq : (box36647_13_gram915_run16.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a3428732769132407496915471544382)) = box36647_13_gram915_run24 := by decide +kernel

private def box36647_13_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram915_run24.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372))).map Grid.toRows)
private def box36647_13_gram915_run32 : Option (Grid 11) := box36647_13_gram915_run32Rows.map Grid.ofRows
private theorem box36647_13_gram915_run32_eq : (box36647_13_gram915_run24.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372)) = box36647_13_gram915_run32 := by decide +kernel

private def box36647_13_gram915_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram915_run32.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a475))).map Grid.toRows)
private def box36647_13_gram915_run40 : Option (Grid 11) := box36647_13_gram915_run40Rows.map Grid.ofRows
private theorem box36647_13_gram915_run40_eq : (box36647_13_gram915_run32.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a475)) = box36647_13_gram915_run40 := by decide +kernel

private def box36647_13_gram915_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram915_run40.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691))).map Grid.toRows)
private def box36647_13_gram915_run48 : Option (Grid 11) := box36647_13_gram915_run48Rows.map Grid.ofRows
private theorem box36647_13_gram915_run48_eq : (box36647_13_gram915_run40.bind (run row36647Orientation.signs 8 0x76947684648386437482438263724372873276327691)) = box36647_13_gram915_run48 := by decide +kernel

private def box36647_13_gram915_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram915_run48.bind (run row36647Orientation.signs 3 0x769476846483))).map Grid.toRows)
private def box36647_13_gram915_run56 : Option (Grid 11) := box36647_13_gram915_run56Rows.map Grid.ofRows
private theorem box36647_13_gram915_run56_eq : (box36647_13_gram915_run48.bind (run row36647Orientation.signs 3 0x769476846483)) = box36647_13_gram915_run56 := by decide +kernel

private theorem box36647_13_gram915_run : box36647_13_gram913_right.bind (run row36647Orientation.signs 59 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a342873276913240749691547154438276914051321043a874963176a3856385716595a48254534250427691a96142513270312042a621656184956471547042) = box36647_13_gram915_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a342873276913240749691547154438276914051321043a874963176a3856385716595a48254534250427691a96142513270312042a621656184956471547042 box36647_13_gram915_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a342873276913240749691547154438276914051321043a874963176a3856385716595a48254534250427691a9614251 box36647_13_gram915_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a342873276913240749691547154438276914051321043a874963176a3856385 box36647_13_gram915_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a3428732769132407496915471544382 box36647_13_gram915_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372 box36647_13_gram915_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a475 box36647_13_gram915_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x76947684648386437482438263724372873276327691 box36647_13_gram915_run48_eq (box36647_13_gram915_run56_eq)))))))

def box36647_13_gram915 : Tree 11 := .close 59 0x76947684648386437482438263724372873276327691321063a882a642a6749631768675a4758765a384638471547482438263724372a342873276913240749691547154438276914051321043a874963176a3856385716595a48254534250427691a96142513270312042a621656184956471547042
private theorem box36647_13_gram915_checked : box36647_13_gram915.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram913_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram915_run (by decide +kernel)

def box36647_13_gram913 : Tree 11 := .split 28 0x7496769171547496769171547496769171547496769150417154749676914051854191a481a47154504242a5a475a7656184815476914251 4 6 (-187858038704700) box36647_13_gram914 box36647_13_gram915
private theorem box36647_13_gram913_checked : box36647_13_gram913.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram912_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram913_run box36647_13_gram913_left_eq box36647_13_gram913_right_eq box36647_13_gram914_checked box36647_13_gram915_checked

private def box36647_13_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram912_right.bind (run row36647Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36647_13_gram916_run0 : Option (Grid 11) := box36647_13_gram916_run0Rows.map Grid.ofRows
private theorem box36647_13_gram916_run0_eq : (box36647_13_gram912_right.bind (run row36647Orientation.signs 1 0xa054)) = box36647_13_gram916_run0 := by decide +kernel

private theorem box36647_13_gram916_run : box36647_13_gram912_right.bind (run row36647Orientation.signs 1 0xa054) = box36647_13_gram916_run0 :=
  box36647_13_gram916_run0_eq

def box36647_13_gram916 : Tree 11 := .close 1 0xa054
private theorem box36647_13_gram916_checked : box36647_13_gram916.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram912_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram916_run (by decide +kernel)

def box36647_13_gram912 : Tree 11 := .split 11 0xa7917154a96174966152769182a67465a26521656152 4 5 (163102426405524) box36647_13_gram913 box36647_13_gram916
private theorem box36647_13_gram912_checked : box36647_13_gram912.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram911_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram912_run box36647_13_gram912_left_eq box36647_13_gram912_right_eq box36647_13_gram913_checked box36647_13_gram916_checked

private def box36647_13_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram911_right.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a8749672a542a5a385a475a76591a4a794769421844382437261525342425185a682a6749642a5a4657465a265216586547691))).map Grid.toRows)
private def box36647_13_gram917_run0 : Option (Grid 11) := box36647_13_gram917_run0Rows.map Grid.ofRows
private theorem box36647_13_gram917_run0_eq : (box36647_13_gram911_right.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a8749672a542a5a385a475a76591a4a794769421844382437261525342425185a682a6749642a5a4657465a265216586547691)) = box36647_13_gram917_run0 := by decide +kernel

private def box36647_13_gram917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram917_run0.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a8749672a542a5a385a475a76591a4a794769421844382437261525342425185a682a6))).map Grid.toRows)
private def box36647_13_gram917_run8 : Option (Grid 11) := box36647_13_gram917_run8Rows.map Grid.ofRows
private theorem box36647_13_gram917_run8_eq : (box36647_13_gram917_run0.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a8749672a542a5a385a475a76591a4a794769421844382437261525342425185a682a6)) = box36647_13_gram917_run8 := by decide +kernel

private def box36647_13_gram917_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram917_run8.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a8749672a542a5a385a475a76591a4a7947694))).map Grid.toRows)
private def box36647_13_gram917_run16 : Option (Grid 11) := box36647_13_gram917_run16Rows.map Grid.ofRows
private theorem box36647_13_gram917_run16_eq : (box36647_13_gram917_run8.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a8749672a542a5a385a475a76591a4a7947694)) = box36647_13_gram917_run16 := by decide +kernel

private def box36647_13_gram917_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram917_run16.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a87496))).map Grid.toRows)
private def box36647_13_gram917_run24 : Option (Grid 11) := box36647_13_gram917_run24Rows.map Grid.ofRows
private theorem box36647_13_gram917_run24_eq : (box36647_13_gram917_run16.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a87496)) = box36647_13_gram917_run24 := by decide +kernel

private def box36647_13_gram917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram917_run24.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154))).map Grid.toRows)
private def box36647_13_gram917_run32 : Option (Grid 11) := box36647_13_gram917_run32Rows.map Grid.ofRows
private theorem box36647_13_gram917_run32_eq : (box36647_13_gram917_run24.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154)) = box36647_13_gram917_run32 := by decide +kernel

private def box36647_13_gram917_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram917_run32.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a87496))).map Grid.toRows)
private def box36647_13_gram917_run40 : Option (Grid 11) := box36647_13_gram917_run40Rows.map Grid.ofRows
private theorem box36647_13_gram917_run40_eq : (box36647_13_gram917_run32.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a87496)) = box36647_13_gram917_run40 := by decide +kernel

private def box36647_13_gram917_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram917_run40.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a476947154))).map Grid.toRows)
private def box36647_13_gram917_run48 : Option (Grid 11) := box36647_13_gram917_run48Rows.map Grid.ofRows
private theorem box36647_13_gram917_run48_eq : (box36647_13_gram917_run40.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a476947154)) = box36647_13_gram917_run48 := by decide +kernel

private def box36647_13_gram917_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram917_run48.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a5))).map Grid.toRows)
private def box36647_13_gram917_run56 : Option (Grid 11) := box36647_13_gram917_run56Rows.map Grid.ofRows
private theorem box36647_13_gram917_run56_eq : (box36647_13_gram917_run48.bind (run row36647Orientation.signs 8 0x724343824372321021a982a642a674969276317672a5)) = box36647_13_gram917_run56 := by decide +kernel

private def box36647_13_gram917_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram917_run56.bind (run row36647Orientation.signs 3 0x724343824372))).map Grid.toRows)
private def box36647_13_gram917_run64 : Option (Grid 11) := box36647_13_gram917_run64Rows.map Grid.ofRows
private theorem box36647_13_gram917_run64_eq : (box36647_13_gram917_run56.bind (run row36647Orientation.signs 3 0x724343824372)) = box36647_13_gram917_run64 := by decide +kernel

private theorem box36647_13_gram917_run : box36647_13_gram911_right.bind (run row36647Orientation.signs 67 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a8749672a542a5a385a475a76591a4a794769421844382437261525342425185a682a6749642a5a4657465a265216586547691) = box36647_13_gram917_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a8749672a542a5a385a475a76591a4a794769421844382437261525342425185a682a6749642a5a4657465a265216586547691 box36647_13_gram917_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a8749672a542a5a385a475a76591a4a794769421844382437261525342425185a682a6 box36647_13_gram917_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a8749672a542a5a385a475a76591a4a7947694 box36647_13_gram917_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a87496 box36647_13_gram917_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154 box36647_13_gram917_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a87496 box36647_13_gram917_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a476947154 box36647_13_gram917_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x724343824372321021a982a642a674969276317672a5 box36647_13_gram917_run56_eq (box36647_13_gram917_run64_eq))))))))

def box36647_13_gram917 : Tree 11 := .close 67 0x724343824372321021a982a642a674969276317672a542a5a475a26565a491a461a47694715463727691a9613120321064a963a8749631766385a475a76591a4769421847154a3425342a96142513240312063a8749672a542a5a385a475a76591a4a794769421844382437261525342425185a682a6749642a5a4657465a265216586547691
private theorem box36647_13_gram917_checked : box36647_13_gram917.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram911_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram917_run (by decide +kernel)

def box36647_13_gram911 : Tree 11 := .split 27 0x715474967691715474967691715474967691715474966152769121a66184615281a921a9927691a47694a9647154a496746598648654 5 6 (76457783358413) box36647_13_gram912 box36647_13_gram917
private theorem box36647_13_gram911_checked : box36647_13_gram911.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram910_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram911_run box36647_13_gram911_left_eq box36647_13_gram911_right_eq box36647_13_gram912_checked box36647_13_gram917_checked

private def box36647_13_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram910_right.bind (run row36647Orientation.signs 8 0x618481a991a4a96121a66184615281a921a9927691a47694a9649864))).map Grid.toRows)
private def box36647_13_gram918_run0 : Option (Grid 11) := box36647_13_gram918_run0Rows.map Grid.ofRows
private theorem box36647_13_gram918_run0_eq : (box36647_13_gram910_right.bind (run row36647Orientation.signs 8 0x618481a991a4a96121a66184615281a921a9927691a47694a9649864)) = box36647_13_gram918_run0 := by decide +kernel

private def box36647_13_gram918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram918_run0.bind (run row36647Orientation.signs 6 0x618481a991a4a96121a66184))).map Grid.toRows)
private def box36647_13_gram918_run8 : Option (Grid 11) := box36647_13_gram918_run8Rows.map Grid.ofRows
private theorem box36647_13_gram918_run8_eq : (box36647_13_gram918_run0.bind (run row36647Orientation.signs 6 0x618481a991a4a96121a66184)) = box36647_13_gram918_run8 := by decide +kernel

private theorem box36647_13_gram918_run : box36647_13_gram910_right.bind (run row36647Orientation.signs 14 0x618481a991a4a96121a66184615281a921a9927691a47694a9649864) = box36647_13_gram918_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x618481a991a4a96121a66184615281a921a9927691a47694a9649864 box36647_13_gram918_run0_eq (box36647_13_gram918_run8_eq)

private def box36647_13_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram918_run8 0 0 5 6 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram918_left : Option (Grid 11) := box36647_13_gram918_leftRows.map Grid.ofRows
private theorem box36647_13_gram918_left_eq : splitChild? row36647Orientation.signs box36647_13_gram918_run8 0 0 5 6 (76457783358413) false = box36647_13_gram918_left := by decide +kernel

private def box36647_13_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram918_run8 0 0 5 6 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram918_right : Option (Grid 11) := box36647_13_gram918_rightRows.map Grid.ofRows
private theorem box36647_13_gram918_right_eq : splitChild? row36647Orientation.signs box36647_13_gram918_run8 0 0 5 6 (76457783358413) true = box36647_13_gram918_right := by decide +kernel

private def box36647_13_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram918_left.bind (run row36647Orientation.signs 4 0x81a9a961a2656152))).map Grid.toRows)
private def box36647_13_gram919_run0 : Option (Grid 11) := box36647_13_gram919_run0Rows.map Grid.ofRows
private theorem box36647_13_gram919_run0_eq : (box36647_13_gram918_left.bind (run row36647Orientation.signs 4 0x81a9a961a2656152)) = box36647_13_gram919_run0 := by decide +kernel

private theorem box36647_13_gram919_run : box36647_13_gram918_left.bind (run row36647Orientation.signs 4 0x81a9a961a2656152) = box36647_13_gram919_run0 :=
  box36647_13_gram919_run0_eq

private def box36647_13_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram919_run0 0 0 4 5 (163102426405524) false).map Grid.toRows)
private def box36647_13_gram919_left : Option (Grid 11) := box36647_13_gram919_leftRows.map Grid.ofRows
private theorem box36647_13_gram919_left_eq : splitChild? row36647Orientation.signs box36647_13_gram919_run0 0 0 4 5 (163102426405524) false = box36647_13_gram919_left := by decide +kernel

private def box36647_13_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram919_run0 0 0 4 5 (163102426405524) true).map Grid.toRows)
private def box36647_13_gram919_right : Option (Grid 11) := box36647_13_gram919_rightRows.map Grid.ofRows
private theorem box36647_13_gram919_right_eq : splitChild? row36647Orientation.signs box36647_13_gram919_run0 0 0 4 5 (163102426405524) true = box36647_13_gram919_right := by decide +kernel

private def box36647_13_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram919_left.bind (run row36647Orientation.signs 8 0x91a4a475a7657165769174517165a7917691a961425121656184815471547451))).map Grid.toRows)
private def box36647_13_gram920_run0 : Option (Grid 11) := box36647_13_gram920_run0Rows.map Grid.ofRows
private theorem box36647_13_gram920_run0_eq : (box36647_13_gram919_left.bind (run row36647Orientation.signs 8 0x91a4a475a7657165769174517165a7917691a961425121656184815471547451)) = box36647_13_gram920_run0 := by decide +kernel

private def box36647_13_gram920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram920_run0.bind (run row36647Orientation.signs 8 0x91a4a475a7657165769174517165a791))).map Grid.toRows)
private def box36647_13_gram920_run8 : Option (Grid 11) := box36647_13_gram920_run8Rows.map Grid.ofRows
private theorem box36647_13_gram920_run8_eq : (box36647_13_gram920_run0.bind (run row36647Orientation.signs 8 0x91a4a475a7657165769174517165a791)) = box36647_13_gram920_run8 := by decide +kernel

private theorem box36647_13_gram920_run : box36647_13_gram919_left.bind (run row36647Orientation.signs 16 0x91a4a475a7657165769174517165a7917691a961425121656184815471547451) = box36647_13_gram920_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x91a4a475a7657165769174517165a7917691a961425121656184815471547451 box36647_13_gram920_run0_eq (box36647_13_gram920_run8_eq)

private def box36647_13_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram920_run8 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram920_left : Option (Grid 11) := box36647_13_gram920_leftRows.map Grid.ofRows
private theorem box36647_13_gram920_left_eq : splitChild? row36647Orientation.signs box36647_13_gram920_run8 0 0 4 6 (-163102426405526) false = box36647_13_gram920_left := by decide +kernel

private def box36647_13_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram920_run8 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram920_right : Option (Grid 11) := box36647_13_gram920_rightRows.map Grid.ofRows
private theorem box36647_13_gram920_right_eq : splitChild? row36647Orientation.signs box36647_13_gram920_run8 0 0 4 6 (-163102426405526) true = box36647_13_gram920_right := by decide +kernel

private def box36647_13_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram920_left.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270312081a995a6716591648254704250427691a96142514051502182a642a6a49674967165216561849864865450427691))).map Grid.toRows)
private def box36647_13_gram921_run0 : Option (Grid 11) := box36647_13_gram921_run0Rows.map Grid.ofRows
private theorem box36647_13_gram921_run0_eq : (box36647_13_gram920_left.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270312081a995a6716591648254704250427691a96142514051502182a642a6a49674967165216561849864865450427691)) = box36647_13_gram921_run0 := by decide +kernel

private def box36647_13_gram921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run0.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270312081a995a6716591648254704250427691a96142514051502182a642a6a496))).map Grid.toRows)
private def box36647_13_gram921_run8 : Option (Grid 11) := box36647_13_gram921_run8Rows.map Grid.ofRows
private theorem box36647_13_gram921_run8_eq : (box36647_13_gram921_run0.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270312081a995a6716591648254704250427691a96142514051502182a642a6a496)) = box36647_13_gram921_run8 := by decide +kernel

private def box36647_13_gram921_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run8.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270312081a995a671659164825470425042))).map Grid.toRows)
private def box36647_13_gram921_run16 : Option (Grid 11) := box36647_13_gram921_run16Rows.map Grid.ofRows
private theorem box36647_13_gram921_run16_eq : (box36647_13_gram921_run8.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270312081a995a671659164825470425042)) = box36647_13_gram921_run16 := by decide +kernel

private def box36647_13_gram921_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run16.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270))).map Grid.toRows)
private def box36647_13_gram921_run24 : Option (Grid 11) := box36647_13_gram921_run24Rows.map Grid.ofRows
private theorem box36647_13_gram921_run24_eq : (box36647_13_gram921_run16.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270)) = box36647_13_gram921_run24 := by decide +kernel

private def box36647_13_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run24.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154))).map Grid.toRows)
private def box36647_13_gram921_run32 : Option (Grid 11) := box36647_13_gram921_run32Rows.map Grid.ofRows
private theorem box36647_13_gram921_run32_eq : (box36647_13_gram921_run24.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154)) = box36647_13_gram921_run32 := by decide +kernel

private def box36647_13_gram921_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run32.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a961956174514051))).map Grid.toRows)
private def box36647_13_gram921_run40 : Option (Grid 11) := box36647_13_gram921_run40Rows.map Grid.ofRows
private theorem box36647_13_gram921_run40_eq : (box36647_13_gram921_run32.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a961956174514051)) = box36647_13_gram921_run40 := by decide +kernel

private def box36647_13_gram921_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run40.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a63176))).map Grid.toRows)
private def box36647_13_gram921_run48 : Option (Grid 11) := box36647_13_gram921_run48Rows.map Grid.ofRows
private theorem box36647_13_gram921_run48_eq : (box36647_13_gram921_run40.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a63176)) = box36647_13_gram921_run48 := by decide +kernel

private def box36647_13_gram921_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run48.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a47587657165))).map Grid.toRows)
private def box36647_13_gram921_run56 : Option (Grid 11) := box36647_13_gram921_run56Rows.map Grid.ofRows
private theorem box36647_13_gram921_run56_eq : (box36647_13_gram921_run48.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a47587657165)) = box36647_13_gram921_run56 := by decide +kernel

private def box36647_13_gram921_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run56.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a34287327691))).map Grid.toRows)
private def box36647_13_gram921_run64 : Option (Grid 11) := box36647_13_gram921_run64Rows.map Grid.ofRows
private theorem box36647_13_gram921_run64_eq : (box36647_13_gram921_run56.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a34287327691)) = box36647_13_gram921_run64 := by decide +kernel

private def box36647_13_gram921_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run64.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a47571656384))).map Grid.toRows)
private def box36647_13_gram921_run72 : Option (Grid 11) := box36647_13_gram921_run72Rows.map Grid.ofRows
private theorem box36647_13_gram921_run72_eq : (box36647_13_gram921_run64.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a47571656384)) = box36647_13_gram921_run72 := by decide +kernel

private def box36647_13_gram921_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run72.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a89587))).map Grid.toRows)
private def box36647_13_gram921_run80 : Option (Grid 11) := box36647_13_gram921_run80Rows.map Grid.ofRows
private theorem box36647_13_gram921_run80_eq : (box36647_13_gram921_run72.bind (run row36647Orientation.signs 8 0x917676858675716576946184915471638143748243824372873285413120321081a963a89587)) = box36647_13_gram921_run80 := by decide +kernel

private def box36647_13_gram921_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run80.bind (run row36647Orientation.signs 8 0x91767685867571657694618491547163814374824382))).map Grid.toRows)
private def box36647_13_gram921_run88 : Option (Grid 11) := box36647_13_gram921_run88Rows.map Grid.ofRows
private theorem box36647_13_gram921_run88_eq : (box36647_13_gram921_run80.bind (run row36647Orientation.signs 8 0x91767685867571657694618491547163814374824382)) = box36647_13_gram921_run88 := by decide +kernel

private def box36647_13_gram921_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram921_run88.bind (run row36647Orientation.signs 3 0x917676858675))).map Grid.toRows)
private def box36647_13_gram921_run96 : Option (Grid 11) := box36647_13_gram921_run96Rows.map Grid.ofRows
private theorem box36647_13_gram921_run96_eq : (box36647_13_gram921_run88.bind (run row36647Orientation.signs 3 0x917676858675)) = box36647_13_gram921_run96 := by decide +kernel

private theorem box36647_13_gram921_run : box36647_13_gram920_left.bind (run row36647Orientation.signs 99 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270312081a995a6716591648254704250427691a96142514051502182a642a6a49674967165216561849864865450427691) = box36647_13_gram921_run96 :=
  run_from_eq row36647Orientation.signs 8 91 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270312081a995a6716591648254704250427691a96142514051502182a642a6a49674967165216561849864865450427691 box36647_13_gram921_run0_eq (run_from_eq row36647Orientation.signs 8 83 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270312081a995a6716591648254704250427691a96142514051502182a642a6a496 box36647_13_gram921_run8_eq (run_from_eq row36647Orientation.signs 8 75 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270312081a995a671659164825470425042 box36647_13_gram921_run16_eq (run_from_eq row36647Orientation.signs 8 67 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270 box36647_13_gram921_run24_eq (run_from_eq row36647Orientation.signs 8 59 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154 box36647_13_gram921_run32_eq (run_from_eq row36647Orientation.signs 8 51 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a961956174514051 box36647_13_gram921_run40_eq (run_from_eq row36647Orientation.signs 8 43 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a63176 box36647_13_gram921_run48_eq (run_from_eq row36647Orientation.signs 8 35 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a47587657165 box36647_13_gram921_run56_eq (run_from_eq row36647Orientation.signs 8 27 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a34287327691 box36647_13_gram921_run64_eq (run_from_eq row36647Orientation.signs 8 19 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a47571656384 box36647_13_gram921_run72_eq (run_from_eq row36647Orientation.signs 8 11 0x917676858675716576946184915471638143748243824372873285413120321081a963a89587 box36647_13_gram921_run80_eq (run_from_eq row36647Orientation.signs 8 3 0x91767685867571657694618491547163814374824382 box36647_13_gram921_run88_eq (box36647_13_gram921_run96_eq))))))))))))

def box36647_13_gram921 : Tree 11 := .close 99 0x917676858675716576946184915471638143748243824372873285413120321081a963a8958782a642a6749631768675a4757165638482737482438263724372a3428732769132403120321042a67496a4758765716591544382317276919561321095a631767165915463727691a96195617451405132403120431063a895a6a38571659154534250427691a9619561405185413270312081a995a6716591648254704250427691a96142514051502182a642a6a49674967165216561849864865450427691
private theorem box36647_13_gram921_checked : box36647_13_gram921.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram920_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram921_run (by decide +kernel)

private def box36647_13_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram920_right.bind (run row36647Orientation.signs 7 0x516461526542425142a621656154))).map Grid.toRows)
private def box36647_13_gram922_run0 : Option (Grid 11) := box36647_13_gram922_run0Rows.map Grid.ofRows
private theorem box36647_13_gram922_run0_eq : (box36647_13_gram920_right.bind (run row36647Orientation.signs 7 0x516461526542425142a621656154)) = box36647_13_gram922_run0 := by decide +kernel

private theorem box36647_13_gram922_run : box36647_13_gram920_right.bind (run row36647Orientation.signs 7 0x516461526542425142a621656154) = box36647_13_gram922_run0 :=
  box36647_13_gram922_run0_eq

def box36647_13_gram922 : Tree 11 := .close 7 0x516461526542425142a621656154
private theorem box36647_13_gram922_checked : box36647_13_gram922.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram920_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram922_run (by decide +kernel)

def box36647_13_gram920 : Tree 11 := .split 16 0x91a4a475a7657165769174517165a7917691a961425121656184815471547451 4 6 (-163102426405526) box36647_13_gram921 box36647_13_gram922
private theorem box36647_13_gram920_checked : box36647_13_gram920.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram919_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram920_run box36647_13_gram920_left_eq box36647_13_gram920_right_eq box36647_13_gram921_checked box36647_13_gram922_checked

private def box36647_13_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram919_right.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a961745142518541312081a963a8a385a4757165216561845342a7917691a96174514251854181a982a6216591a46184865481547154a4517451))).map Grid.toRows)
private def box36647_13_gram923_run0 : Option (Grid 11) := box36647_13_gram923_run0Rows.map Grid.ofRows
private theorem box36647_13_gram923_run0_eq : (box36647_13_gram919_right.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a961745142518541312081a963a8a385a4757165216561845342a7917691a96174514251854181a982a6216591a46184865481547154a4517451)) = box36647_13_gram923_run0 := by decide +kernel

private def box36647_13_gram923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram923_run0.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a961745142518541312081a963a8a385a4757165216561845342a7917691a96174514251854181a982a6))).map Grid.toRows)
private def box36647_13_gram923_run8 : Option (Grid 11) := box36647_13_gram923_run8Rows.map Grid.ofRows
private theorem box36647_13_gram923_run8_eq : (box36647_13_gram923_run0.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a961745142518541312081a963a8a385a4757165216561845342a7917691a96174514251854181a982a6)) = box36647_13_gram923_run8 := by decide +kernel

private def box36647_13_gram923_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram923_run8.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a961745142518541312081a963a8a385a4757165216561845342))).map Grid.toRows)
private def box36647_13_gram923_run16 : Option (Grid 11) := box36647_13_gram923_run16Rows.map Grid.ofRows
private theorem box36647_13_gram923_run16_eq : (box36647_13_gram923_run8.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a961745142518541312081a963a8a385a4757165216561845342)) = box36647_13_gram923_run16 := by decide +kernel

private def box36647_13_gram923_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram923_run16.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a9617451425185413120))).map Grid.toRows)
private def box36647_13_gram923_run24 : Option (Grid 11) := box36647_13_gram923_run24Rows.map Grid.ofRows
private theorem box36647_13_gram923_run24_eq : (box36647_13_gram923_run16.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a9617451425185413120)) = box36647_13_gram923_run24 := by decide +kernel

private def box36647_13_gram923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram923_run24.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4))).map Grid.toRows)
private def box36647_13_gram923_run32 : Option (Grid 11) := box36647_13_gram923_run32Rows.map Grid.ofRows
private theorem box36647_13_gram923_run32_eq : (box36647_13_gram923_run24.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4)) = box36647_13_gram923_run32 := by decide +kernel

private def box36647_13_gram923_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram923_run32.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a4637253427691854131203210))).map Grid.toRows)
private def box36647_13_gram923_run40 : Option (Grid 11) := box36647_13_gram923_run40Rows.map Grid.ofRows
private theorem box36647_13_gram923_run40_eq : (box36647_13_gram923_run32.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a4637253427691854131203210)) = box36647_13_gram923_run40 := by decide +kernel

private def box36647_13_gram923_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram923_run40.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a76587657165))).map Grid.toRows)
private def box36647_13_gram923_run48 : Option (Grid 11) := box36647_13_gram923_run48Rows.map Grid.ofRows
private theorem box36647_13_gram923_run48_eq : (box36647_13_gram923_run40.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541321081a9317672a56385a76587657165)) = box36647_13_gram923_run48 := by decide +kernel

private def box36647_13_gram923_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram923_run48.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541))).map Grid.toRows)
private def box36647_13_gram923_run56 : Option (Grid 11) := box36647_13_gram923_run56Rows.map Grid.ofRows
private theorem box36647_13_gram923_run56_eq : (box36647_13_gram923_run48.bind (run row36647Orientation.signs 8 0x4287749682767685728586757482873276918541)) = box36647_13_gram923_run56 := by decide +kernel

private def box36647_13_gram923_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram923_run56.bind (run row36647Orientation.signs 2 0x42877496))).map Grid.toRows)
private def box36647_13_gram923_run64 : Option (Grid 11) := box36647_13_gram923_run64Rows.map Grid.ofRows
private theorem box36647_13_gram923_run64_eq : (box36647_13_gram923_run56.bind (run row36647Orientation.signs 2 0x42877496)) = box36647_13_gram923_run64 := by decide +kernel

private theorem box36647_13_gram923_run : box36647_13_gram919_right.bind (run row36647Orientation.signs 66 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a961745142518541312081a963a8a385a4757165216561845342a7917691a96174514251854181a982a6216591a46184865481547154a4517451) = box36647_13_gram923_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a961745142518541312081a963a8a385a4757165216561845342a7917691a96174514251854181a982a6216591a46184865481547154a4517451 box36647_13_gram923_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a961745142518541312081a963a8a385a4757165216561845342a7917691a96174514251854181a982a6 box36647_13_gram923_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a961745142518541312081a963a8a385a4757165216561845342 box36647_13_gram923_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a9617451425185413120 box36647_13_gram923_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4 box36647_13_gram923_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a4637253427691854131203210 box36647_13_gram923_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x4287749682767685728586757482873276918541321081a9317672a56385a76587657165 box36647_13_gram923_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x4287749682767685728586757482873276918541 box36647_13_gram923_run56_eq (box36647_13_gram923_run64_eq))))))))

def box36647_13_gram923 : Tree 11 := .close 66 0x4287749682767685728586757482873276918541321081a9317672a56385a7658765716598a491a463725342769185413120321081a963a83176a3856385a475716591a4825453427691a961745142518541312081a963a8a385a4757165216561845342a7917691a96174514251854181a982a6216591a46184865481547154a4517451
private theorem box36647_13_gram923_checked : box36647_13_gram923.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram919_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram923_run (by decide +kernel)

def box36647_13_gram919 : Tree 11 := .split 4 0x81a9a961a2656152 4 5 (163102426405524) box36647_13_gram920 box36647_13_gram923
private theorem box36647_13_gram919_checked : box36647_13_gram919.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram918_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram919_run box36647_13_gram919_left_eq box36647_13_gram919_right_eq box36647_13_gram920_checked box36647_13_gram923_checked

private def box36647_13_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram918_right.bind (run row36647Orientation.signs 8 0x7496769171547496769174517154749676917451715481a9a9617451425182a642a6a26571652165916486546152))).map Grid.toRows)
private def box36647_13_gram924_run0 : Option (Grid 11) := box36647_13_gram924_run0Rows.map Grid.ofRows
private theorem box36647_13_gram924_run0_eq : (box36647_13_gram918_right.bind (run row36647Orientation.signs 8 0x7496769171547496769174517154749676917451715481a9a9617451425182a642a6a26571652165916486546152)) = box36647_13_gram924_run0 := by decide +kernel

private def box36647_13_gram924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram924_run0.bind (run row36647Orientation.signs 8 0x7496769171547496769174517154749676917451715481a9a96174514251))).map Grid.toRows)
private def box36647_13_gram924_run8 : Option (Grid 11) := box36647_13_gram924_run8Rows.map Grid.ofRows
private theorem box36647_13_gram924_run8_eq : (box36647_13_gram924_run0.bind (run row36647Orientation.signs 8 0x7496769171547496769174517154749676917451715481a9a96174514251)) = box36647_13_gram924_run8 := by decide +kernel

private def box36647_13_gram924_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram924_run8.bind (run row36647Orientation.signs 7 0x7496769171547496769174517154))).map Grid.toRows)
private def box36647_13_gram924_run16 : Option (Grid 11) := box36647_13_gram924_run16Rows.map Grid.ofRows
private theorem box36647_13_gram924_run16_eq : (box36647_13_gram924_run8.bind (run row36647Orientation.signs 7 0x7496769171547496769174517154)) = box36647_13_gram924_run16 := by decide +kernel

private theorem box36647_13_gram924_run : box36647_13_gram918_right.bind (run row36647Orientation.signs 23 0x7496769171547496769174517154749676917451715481a9a9617451425182a642a6a26571652165916486546152) = box36647_13_gram924_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x7496769171547496769174517154749676917451715481a9a9617451425182a642a6a26571652165916486546152 box36647_13_gram924_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x7496769171547496769174517154749676917451715481a9a96174514251 box36647_13_gram924_run8_eq (box36647_13_gram924_run16_eq))

private def box36647_13_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram924_run16 0 0 4 5 (163102426405524) false).map Grid.toRows)
private def box36647_13_gram924_left : Option (Grid 11) := box36647_13_gram924_leftRows.map Grid.ofRows
private theorem box36647_13_gram924_left_eq : splitChild? row36647Orientation.signs box36647_13_gram924_run16 0 0 4 5 (163102426405524) false = box36647_13_gram924_left := by decide +kernel

private def box36647_13_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram924_run16 0 0 4 5 (163102426405524) true).map Grid.toRows)
private def box36647_13_gram924_right : Option (Grid 11) := box36647_13_gram924_rightRows.map Grid.ofRows
private theorem box36647_13_gram924_right_eq : splitChild? row36647Orientation.signs box36647_13_gram924_run16 0 0 4 5 (163102426405524) true = box36647_13_gram924_right := by decide +kernel

private def box36647_13_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram924_left.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a76592a491648254715470425042769174514251405150414296927672a5216592a46184815471545042a791745142514051))).map Grid.toRows)
private def box36647_13_gram925_run0 : Option (Grid 11) := box36647_13_gram925_run0Rows.map Grid.ofRows
private theorem box36647_13_gram925_run0_eq : (box36647_13_gram924_left.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a76592a491648254715470425042769174514251405150414296927672a5216592a46184815471545042a791745142514051)) = box36647_13_gram925_run0 := by decide +kernel

private def box36647_13_gram925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram925_run0.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a76592a491648254715470425042769174514251405150414296927672a5216592a4))).map Grid.toRows)
private def box36647_13_gram925_run8 : Option (Grid 11) := box36647_13_gram925_run8Rows.map Grid.ofRows
private theorem box36647_13_gram925_run8_eq : (box36647_13_gram925_run0.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a76592a491648254715470425042769174514251405150414296927672a5216592a4)) = box36647_13_gram925_run8 := by decide +kernel

private def box36647_13_gram925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram925_run8.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a76592a49164825471547042504276917451))).map Grid.toRows)
private def box36647_13_gram925_run16 : Option (Grid 11) := box36647_13_gram925_run16Rows.map Grid.ofRows
private theorem box36647_13_gram925_run16_eq : (box36647_13_gram925_run8.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a76592a49164825471547042504276917451)) = box36647_13_gram925_run16 := by decide +kernel

private def box36647_13_gram925_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram925_run16.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a765))).map Grid.toRows)
private def box36647_13_gram925_run24 : Option (Grid 11) := box36647_13_gram925_run24Rows.map Grid.ofRows
private theorem box36647_13_gram925_run24_eq : (box36647_13_gram925_run16.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a765)) = box36647_13_gram925_run24 := by decide +kernel

private def box36647_13_gram925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram925_run24.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a471544372504276914051))).map Grid.toRows)
private def box36647_13_gram925_run32 : Option (Grid 11) := box36647_13_gram925_run32Rows.map Grid.ofRows
private theorem box36647_13_gram925_run32_eq : (box36647_13_gram925_run24.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a471544372504276914051)) = box36647_13_gram925_run32 := by decide +kernel

private def box36647_13_gram925_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram925_run32.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475))).map Grid.toRows)
private def box36647_13_gram925_run40 : Option (Grid 11) := box36647_13_gram925_run40Rows.map Grid.ofRows
private theorem box36647_13_gram925_run40_eq : (box36647_13_gram925_run32.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475)) = box36647_13_gram925_run40 := by decide +kernel

private def box36647_13_gram925_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram925_run40.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a44382))).map Grid.toRows)
private def box36647_13_gram925_run48 : Option (Grid 11) := box36647_13_gram925_run48Rows.map Grid.ofRows
private theorem box36647_13_gram925_run48_eq : (box36647_13_gram925_run40.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a44382)) = box36647_13_gram925_run48 := by decide +kernel

private def box36647_13_gram925_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram925_run48.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240))).map Grid.toRows)
private def box36647_13_gram925_run56 : Option (Grid 11) := box36647_13_gram925_run56Rows.map Grid.ofRows
private theorem box36647_13_gram925_run56_eq : (box36647_13_gram925_run48.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240)) = box36647_13_gram925_run56 := by decide +kernel

private def box36647_13_gram925_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram925_run56.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a47694924374927482))).map Grid.toRows)
private def box36647_13_gram925_run64 : Option (Grid 11) := box36647_13_gram925_run64Rows.map Grid.ofRows
private theorem box36647_13_gram925_run64_eq : (box36647_13_gram925_run56.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a572a5a785867593a47694924374927482)) = box36647_13_gram925_run64 := by decide +kernel

private def box36647_13_gram925_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram925_run64.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a5))).map Grid.toRows)
private def box36647_13_gram925_run72 : Option (Grid 11) := box36647_13_gram925_run72Rows.map Grid.ofRows
private theorem box36647_13_gram925_run72_eq : (box36647_13_gram925_run64.bind (run row36647Orientation.signs 8 0x743232404397428782a67496429676a5)) = box36647_13_gram925_run72 := by decide +kernel

private theorem box36647_13_gram925_run : box36647_13_gram924_left.bind (run row36647Orientation.signs 80 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a76592a491648254715470425042769174514251405150414296927672a5216592a46184815471545042a791745142514051) = box36647_13_gram925_run72 :=
  run_from_eq row36647Orientation.signs 8 72 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a76592a491648254715470425042769174514251405150414296927672a5216592a46184815471545042a791745142514051 box36647_13_gram925_run0_eq (run_from_eq row36647Orientation.signs 8 64 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a76592a491648254715470425042769174514251405150414296927672a5216592a4 box36647_13_gram925_run8_eq (run_from_eq row36647Orientation.signs 8 56 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a76592a49164825471547042504276917451 box36647_13_gram925_run16_eq (run_from_eq row36647Orientation.signs 8 48 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a765 box36647_13_gram925_run24_eq (run_from_eq row36647Orientation.signs 8 40 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a471544372504276914051 box36647_13_gram925_run32_eq (run_from_eq row36647Orientation.signs 8 32 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475 box36647_13_gram925_run40_eq (run_from_eq row36647Orientation.signs 8 24 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a44382 box36647_13_gram925_run48_eq (run_from_eq row36647Orientation.signs 8 16 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240 box36647_13_gram925_run56_eq (run_from_eq row36647Orientation.signs 8 8 0x743232404397428782a67496429676a572a5a785867593a47694924374927482 box36647_13_gram925_run64_eq (box36647_13_gram925_run72_eq)))))))))

def box36647_13_gram925 : Tree 11 := .close 80 0x743232404397428782a67496429676a572a5a785867593a4769492437492748243829372874285428732a96140513240749642969276a475a76592a491a443825042769174514051504132404296a475a76592a491a4715443725042769140515041327074964296927672a5a475a76592a491648254715470425042769174514251405150414296927672a5216592a46184815471545042a791745142514051
private theorem box36647_13_gram925_checked : box36647_13_gram925.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram924_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram925_run (by decide +kernel)

private def box36647_13_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram924_right.bind (run row36647Orientation.signs 8 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041324072a54285825471544382437285425042a79142514051502182a64285746521656184865482548154715485425042))).map Grid.toRows)
private def box36647_13_gram926_run0 : Option (Grid 11) := box36647_13_gram926_run0Rows.map Grid.ofRows
private theorem box36647_13_gram926_run0_eq : (box36647_13_gram924_right.bind (run row36647Orientation.signs 8 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041324072a54285825471544382437285425042a79142514051502182a64285746521656184865482548154715485425042)) = box36647_13_gram926_run0 := by decide +kernel

private def box36647_13_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram926_run0.bind (run row36647Orientation.signs 8 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041324072a54285825471544382437285425042a79142514051502182a642857465))).map Grid.toRows)
private def box36647_13_gram926_run8 : Option (Grid 11) := box36647_13_gram926_run8Rows.map Grid.ofRows
private theorem box36647_13_gram926_run8_eq : (box36647_13_gram926_run0.bind (run row36647Orientation.signs 8 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041324072a54285825471544382437285425042a79142514051502182a642857465)) = box36647_13_gram926_run8 := by decide +kernel

private def box36647_13_gram926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram926_run8.bind (run row36647Orientation.signs 8 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041324072a5428582547154438243728542))).map Grid.toRows)
private def box36647_13_gram926_run16 : Option (Grid 11) := box36647_13_gram926_run16Rows.map Grid.ofRows
private theorem box36647_13_gram926_run16_eq : (box36647_13_gram926_run8.bind (run row36647Orientation.signs 8 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041324072a5428582547154438243728542)) = box36647_13_gram926_run16 := by decide +kernel

private def box36647_13_gram926_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram926_run16.bind (run row36647Orientation.signs 8 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041))).map Grid.toRows)
private def box36647_13_gram926_run24 : Option (Grid 11) := box36647_13_gram926_run24Rows.map Grid.ofRows
private theorem box36647_13_gram926_run24_eq : (box36647_13_gram926_run16.bind (run row36647Orientation.signs 8 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041)) = box36647_13_gram926_run24 := by decide +kernel

private def box36647_13_gram926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram926_run24.bind (run row36647Orientation.signs 8 0x9875876576948594958495749864649374824382937263728732324063a87496))).map Grid.toRows)
private def box36647_13_gram926_run32 : Option (Grid 11) := box36647_13_gram926_run32Rows.map Grid.ofRows
private theorem box36647_13_gram926_run32_eq : (box36647_13_gram926_run24.bind (run row36647Orientation.signs 8 0x9875876576948594958495749864649374824382937263728732324063a87496)) = box36647_13_gram926_run32 := by decide +kernel

private def box36647_13_gram926_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram926_run32.bind (run row36647Orientation.signs 8 0x98758765769485949584957498646493))).map Grid.toRows)
private def box36647_13_gram926_run40 : Option (Grid 11) := box36647_13_gram926_run40Rows.map Grid.ofRows
private theorem box36647_13_gram926_run40_eq : (box36647_13_gram926_run32.bind (run row36647Orientation.signs 8 0x98758765769485949584957498646493)) = box36647_13_gram926_run40 := by decide +kernel

private theorem box36647_13_gram926_run : box36647_13_gram924_right.bind (run row36647Orientation.signs 48 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041324072a54285825471544382437285425042a79142514051502182a64285746521656184865482548154715485425042) = box36647_13_gram926_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041324072a54285825471544382437285425042a79142514051502182a64285746521656184865482548154715485425042 box36647_13_gram926_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041324072a54285825471544382437285425042a79142514051502182a642857465 box36647_13_gram926_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041324072a5428582547154438243728542 box36647_13_gram926_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041 box36647_13_gram926_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x9875876576948594958495749864649374824382937263728732324063a87496 box36647_13_gram926_run32_eq (box36647_13_gram926_run40_eq)))))

def box36647_13_gram926 : Tree 11 := .close 48 0x9875876576948594958495749864649374824382937263728732324063a87496927672854382a3428732769140515041324072a54285825471544382437285425042a79142514051502182a64285746521656184865482548154715485425042
private theorem box36647_13_gram926_checked : box36647_13_gram926.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram924_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram926_run (by decide +kernel)

def box36647_13_gram924 : Tree 11 := .split 23 0x7496769171547496769174517154749676917451715481a9a9617451425182a642a6a26571652165916486546152 4 5 (163102426405524) box36647_13_gram925 box36647_13_gram926
private theorem box36647_13_gram924_checked : box36647_13_gram924.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram918_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram924_run box36647_13_gram924_left_eq box36647_13_gram924_right_eq box36647_13_gram925_checked box36647_13_gram926_checked

def box36647_13_gram918 : Tree 11 := .split 14 0x618481a991a4a96121a66184615281a921a9927691a47694a9649864 5 6 (76457783358413) box36647_13_gram919 box36647_13_gram924
private theorem box36647_13_gram918_checked : box36647_13_gram918.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram910_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram918_run box36647_13_gram918_left_eq box36647_13_gram918_right_eq box36647_13_gram919_checked box36647_13_gram924_checked

def box36647_13_gram910 : Tree 11 := .split 5 0x91547154745140515041 4 6 (-175480232555113) box36647_13_gram911 box36647_13_gram918
private theorem box36647_13_gram910_checked : box36647_13_gram910.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram909_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram910_run box36647_13_gram910_left_eq box36647_13_gram910_right_eq box36647_13_gram911_checked box36647_13_gram918_checked

private def box36647_13_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram909_right.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a4618498646152a96164a981a921a991a4a96161849864615264a981a921a982a6a986927698a491a4a964865491548154a4519541))).map Grid.toRows)
private def box36647_13_gram927_run0 : Option (Grid 11) := box36647_13_gram927_run0Rows.map Grid.ofRows
private theorem box36647_13_gram927_run0_eq : (box36647_13_gram909_right.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a4618498646152a96164a981a921a991a4a96161849864615264a981a921a982a6a986927698a491a4a964865491548154a4519541)) = box36647_13_gram927_run0 := by decide +kernel

private def box36647_13_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram927_run0.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a4618498646152a96164a981a921a991a4a96161849864615264a981a921a982a6a9869276))).map Grid.toRows)
private def box36647_13_gram927_run8 : Option (Grid 11) := box36647_13_gram927_run8Rows.map Grid.ofRows
private theorem box36647_13_gram927_run8_eq : (box36647_13_gram927_run0.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a4618498646152a96164a981a921a991a4a96161849864615264a981a921a982a6a9869276)) = box36647_13_gram927_run8 := by decide +kernel

private def box36647_13_gram927_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram927_run8.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a4618498646152a96164a981a921a991a4a9616184))).map Grid.toRows)
private def box36647_13_gram927_run16 : Option (Grid 11) := box36647_13_gram927_run16Rows.map Grid.ofRows
private theorem box36647_13_gram927_run16_eq : (box36647_13_gram927_run8.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a4618498646152a96164a981a921a991a4a9616184)) = box36647_13_gram927_run16 := by decide +kernel

private def box36647_13_gram927_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram927_run16.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a461849864))).map Grid.toRows)
private def box36647_13_gram927_run24 : Option (Grid 11) := box36647_13_gram927_run24Rows.map Grid.ofRows
private theorem box36647_13_gram927_run24_eq : (box36647_13_gram927_run16.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a461849864)) = box36647_13_gram927_run24 := by decide +kernel

private def box36647_13_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram927_run24.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a1))).map Grid.toRows)
private def box36647_13_gram927_run32 : Option (Grid 11) := box36647_13_gram927_run32Rows.map Grid.ofRows
private theorem box36647_13_gram927_run32_eq : (box36647_13_gram927_run24.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a1)) = box36647_13_gram927_run32 := by decide +kernel

private def box36647_13_gram927_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram927_run32.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691))).map Grid.toRows)
private def box36647_13_gram927_run40 : Option (Grid 11) := box36647_13_gram927_run40Rows.map Grid.ofRows
private theorem box36647_13_gram927_run40_eq : (box36647_13_gram927_run32.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691)) = box36647_13_gram927_run40 := by decide +kernel

private def box36647_13_gram927_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram927_run40.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451))).map Grid.toRows)
private def box36647_13_gram927_run48 : Option (Grid 11) := box36647_13_gram927_run48Rows.map Grid.ofRows
private theorem box36647_13_gram927_run48_eq : (box36647_13_gram927_run40.bind (run row36647Orientation.signs 8 0x81a95387618498647154854164a981a9749687427691a9617451)) = box36647_13_gram927_run48 := by decide +kernel

private def box36647_13_gram927_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram927_run48.bind (run row36647Orientation.signs 5 0x81a95387618498647154))).map Grid.toRows)
private def box36647_13_gram927_run56 : Option (Grid 11) := box36647_13_gram927_run56Rows.map Grid.ofRows
private theorem box36647_13_gram927_run56_eq : (box36647_13_gram927_run48.bind (run row36647Orientation.signs 5 0x81a95387618498647154)) = box36647_13_gram927_run56 := by decide +kernel

private theorem box36647_13_gram927_run : box36647_13_gram909_right.bind (run row36647Orientation.signs 61 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a4618498646152a96164a981a921a991a4a96161849864615264a981a921a982a6a986927698a491a4a964865491548154a4519541) = box36647_13_gram927_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a4618498646152a96164a981a921a991a4a96161849864615264a981a921a982a6a986927698a491a4a964865491548154a4519541 box36647_13_gram927_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a4618498646152a96164a981a921a991a4a96161849864615264a981a921a982a6a9869276 box36647_13_gram927_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a4618498646152a96164a981a921a991a4a9616184 box36647_13_gram927_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a461849864 box36647_13_gram927_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a1 box36647_13_gram927_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691 box36647_13_gram927_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x81a95387618498647154854164a981a9749687427691a9617451 box36647_13_gram927_run48_eq (box36647_13_gram927_run56_eq)))))))

private def box36647_13_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram927_run56 0 0 5 6 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram927_left : Option (Grid 11) := box36647_13_gram927_leftRows.map Grid.ofRows
private theorem box36647_13_gram927_left_eq : splitChild? row36647Orientation.signs box36647_13_gram927_run56 0 0 5 6 (76457783358413) false = box36647_13_gram927_left := by decide +kernel

private def box36647_13_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram927_run56 0 0 5 6 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram927_right : Option (Grid 11) := box36647_13_gram927_rightRows.map Grid.ofRows
private theorem box36647_13_gram927_right_eq : splitChild? row36647Orientation.signs box36647_13_gram927_run56 0 0 5 6 (76457783358413) true = box36647_13_gram927_right := by decide +kernel

private def box36647_13_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram927_left.bind (run row36647Orientation.signs 8 0x987676859875867587328532769132105376317663858765716563727691312032105376317663857165216591a4958461847691312064a963a85387a385a4758765746571656152a79176918541))).map Grid.toRows)
private def box36647_13_gram928_run0 : Option (Grid 11) := box36647_13_gram928_run0Rows.map Grid.ofRows
private theorem box36647_13_gram928_run0_eq : (box36647_13_gram927_left.bind (run row36647Orientation.signs 8 0x987676859875867587328532769132105376317663858765716563727691312032105376317663857165216591a4958461847691312064a963a85387a385a4758765746571656152a79176918541)) = box36647_13_gram928_run0 := by decide +kernel

private def box36647_13_gram928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram928_run0.bind (run row36647Orientation.signs 8 0x987676859875867587328532769132105376317663858765716563727691312032105376317663857165216591a4958461847691312064a963a85387a385))).map Grid.toRows)
private def box36647_13_gram928_run8 : Option (Grid 11) := box36647_13_gram928_run8Rows.map Grid.ofRows
private theorem box36647_13_gram928_run8_eq : (box36647_13_gram928_run0.bind (run row36647Orientation.signs 8 0x987676859875867587328532769132105376317663858765716563727691312032105376317663857165216591a4958461847691312064a963a85387a385)) = box36647_13_gram928_run8 := by decide +kernel

private def box36647_13_gram928_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram928_run8.bind (run row36647Orientation.signs 8 0x987676859875867587328532769132105376317663858765716563727691312032105376317663857165216591a4))).map Grid.toRows)
private def box36647_13_gram928_run16 : Option (Grid 11) := box36647_13_gram928_run16Rows.map Grid.ofRows
private theorem box36647_13_gram928_run16_eq : (box36647_13_gram928_run8.bind (run row36647Orientation.signs 8 0x987676859875867587328532769132105376317663858765716563727691312032105376317663857165216591a4)) = box36647_13_gram928_run16 := by decide +kernel

private def box36647_13_gram928_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram928_run16.bind (run row36647Orientation.signs 8 0x987676859875867587328532769132105376317663858765716563727691))).map Grid.toRows)
private def box36647_13_gram928_run24 : Option (Grid 11) := box36647_13_gram928_run24Rows.map Grid.ofRows
private theorem box36647_13_gram928_run24_eq : (box36647_13_gram928_run16.bind (run row36647Orientation.signs 8 0x987676859875867587328532769132105376317663858765716563727691)) = box36647_13_gram928_run24 := by decide +kernel

private def box36647_13_gram928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram928_run24.bind (run row36647Orientation.signs 7 0x9876768598758675873285327691))).map Grid.toRows)
private def box36647_13_gram928_run32 : Option (Grid 11) := box36647_13_gram928_run32Rows.map Grid.ofRows
private theorem box36647_13_gram928_run32_eq : (box36647_13_gram928_run24.bind (run row36647Orientation.signs 7 0x9876768598758675873285327691)) = box36647_13_gram928_run32 := by decide +kernel

private theorem box36647_13_gram928_run : box36647_13_gram927_left.bind (run row36647Orientation.signs 39 0x987676859875867587328532769132105376317663858765716563727691312032105376317663857165216591a4958461847691312064a963a85387a385a4758765746571656152a79176918541) = box36647_13_gram928_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x987676859875867587328532769132105376317663858765716563727691312032105376317663857165216591a4958461847691312064a963a85387a385a4758765746571656152a79176918541 box36647_13_gram928_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x987676859875867587328532769132105376317663858765716563727691312032105376317663857165216591a4958461847691312064a963a85387a385 box36647_13_gram928_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x987676859875867587328532769132105376317663858765716563727691312032105376317663857165216591a4 box36647_13_gram928_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x987676859875867587328532769132105376317663858765716563727691 box36647_13_gram928_run24_eq (box36647_13_gram928_run32_eq))))

def box36647_13_gram928 : Tree 11 := .close 39 0x987676859875867587328532769132105376317663858765716563727691312032105376317663857165216591a4958461847691312064a963a85387a385a4758765746571656152a79176918541
private theorem box36647_13_gram928_checked : box36647_13_gram928.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram927_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram928_run (by decide +kernel)

private def box36647_13_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram927_right.bind (run row36647Orientation.signs 8 0x6532321063a853973176719591a4958498649561a3619361312064a963a8a3856385a4757465216585946184985486546152a7919561))).map Grid.toRows)
private def box36647_13_gram929_run0 : Option (Grid 11) := box36647_13_gram929_run0Rows.map Grid.ofRows
private theorem box36647_13_gram929_run0_eq : (box36647_13_gram927_right.bind (run row36647Orientation.signs 8 0x6532321063a853973176719591a4958498649561a3619361312064a963a8a3856385a4757465216585946184985486546152a7919561)) = box36647_13_gram929_run0 := by decide +kernel

private def box36647_13_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram929_run0.bind (run row36647Orientation.signs 8 0x6532321063a853973176719591a4958498649561a3619361312064a963a8a3856385a4757465))).map Grid.toRows)
private def box36647_13_gram929_run8 : Option (Grid 11) := box36647_13_gram929_run8Rows.map Grid.ofRows
private theorem box36647_13_gram929_run8_eq : (box36647_13_gram929_run0.bind (run row36647Orientation.signs 8 0x6532321063a853973176719591a4958498649561a3619361312064a963a8a3856385a4757465)) = box36647_13_gram929_run8 := by decide +kernel

private def box36647_13_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram929_run8.bind (run row36647Orientation.signs 8 0x6532321063a853973176719591a4958498649561a361))).map Grid.toRows)
private def box36647_13_gram929_run16 : Option (Grid 11) := box36647_13_gram929_run16Rows.map Grid.ofRows
private theorem box36647_13_gram929_run16_eq : (box36647_13_gram929_run8.bind (run row36647Orientation.signs 8 0x6532321063a853973176719591a4958498649561a361)) = box36647_13_gram929_run16 := by decide +kernel

private def box36647_13_gram929_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram929_run16.bind (run row36647Orientation.signs 3 0x6532321063a8))).map Grid.toRows)
private def box36647_13_gram929_run24 : Option (Grid 11) := box36647_13_gram929_run24Rows.map Grid.ofRows
private theorem box36647_13_gram929_run24_eq : (box36647_13_gram929_run16.bind (run row36647Orientation.signs 3 0x6532321063a8)) = box36647_13_gram929_run24 := by decide +kernel

private theorem box36647_13_gram929_run : box36647_13_gram927_right.bind (run row36647Orientation.signs 27 0x6532321063a853973176719591a4958498649561a3619361312064a963a8a3856385a4757465216585946184985486546152a7919561) = box36647_13_gram929_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x6532321063a853973176719591a4958498649561a3619361312064a963a8a3856385a4757465216585946184985486546152a7919561 box36647_13_gram929_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x6532321063a853973176719591a4958498649561a3619361312064a963a8a3856385a4757465 box36647_13_gram929_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x6532321063a853973176719591a4958498649561a361 box36647_13_gram929_run16_eq (box36647_13_gram929_run24_eq)))

def box36647_13_gram929 : Tree 11 := .close 27 0x6532321063a853973176719591a4958498649561a3619361312064a963a8a3856385a4757465216585946184985486546152a7919561
private theorem box36647_13_gram929_checked : box36647_13_gram929.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram927_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram929_run (by decide +kernel)

def box36647_13_gram927 : Tree 11 := .split 61 0x81a95387618498647154854164a981a9749687427691a9617451425161849864715464a981a974967691a96174517195216595846184986495a164a981a921a991a4a96191a4618498646152a96164a981a921a991a4a96161849864615264a981a921a982a6a986927698a491a4a964865491548154a4519541 5 6 (76457783358413) box36647_13_gram928 box36647_13_gram929
private theorem box36647_13_gram927_checked : box36647_13_gram927.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram909_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram927_run box36647_13_gram927_left_eq box36647_13_gram927_right_eq box36647_13_gram928_checked box36647_13_gram929_checked

def box36647_13_gram909 : Tree 11 := .split 1 0xa265 4 5 (175480232555112) box36647_13_gram910 box36647_13_gram927
theorem box36647_13_gram909_checked : box36647_13_gram909.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram903_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram909_run box36647_13_gram909_left_eq box36647_13_gram909_right_eq box36647_13_gram910_checked box36647_13_gram927_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
