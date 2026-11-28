module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

/-! # Gram checks for row 27679 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_3_gram73_run : box27679_3_gram72_left.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram72_left :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram72_left

private def box27679_3_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram72_left 0 0 3 4 (144416057547689) false).map Grid.toRows)
private def box27679_3_gram73_left : Option (Grid 12) := box27679_3_gram73_leftRows.map Grid.ofRows
private theorem box27679_3_gram73_left_eq : splitChild? row27679Orientation.signs box27679_3_gram72_left 0 0 3 4 (144416057547689) false = box27679_3_gram73_left := by decide +kernel

private def box27679_3_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram72_left 0 0 3 4 (144416057547689) true).map Grid.toRows)
private def box27679_3_gram73_right : Option (Grid 12) := box27679_3_gram73_rightRows.map Grid.ofRows
private theorem box27679_3_gram73_right_eq : splitChild? row27679Orientation.signs box27679_3_gram72_left 0 0 3 4 (144416057547689) true = box27679_3_gram73_right := by decide +kernel

private def box27679_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram73_left.bind (run row27679Orientation.signs 4 0x9143904354314031))).map Grid.toRows)
private def box27679_3_gram74_run0 : Option (Grid 12) := box27679_3_gram74_run0Rows.map Grid.ofRows
private theorem box27679_3_gram74_run0_eq : (box27679_3_gram73_left.bind (run row27679Orientation.signs 4 0x9143904354314031)) = box27679_3_gram74_run0 := by decide +kernel

private theorem box27679_3_gram74_run : box27679_3_gram73_left.bind (run row27679Orientation.signs 4 0x9143904354314031) = box27679_3_gram74_run0 :=
  box27679_3_gram74_run0_eq

private def box27679_3_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram74_run0 0 0 1 7 (-90740355872005) false).map Grid.toRows)
private def box27679_3_gram74_left : Option (Grid 12) := box27679_3_gram74_leftRows.map Grid.ofRows
private theorem box27679_3_gram74_left_eq : splitChild? row27679Orientation.signs box27679_3_gram74_run0 0 0 1 7 (-90740355872005) false = box27679_3_gram74_left := by decide +kernel

private def box27679_3_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram74_run0 0 0 1 7 (-90740355872005) true).map Grid.toRows)
private def box27679_3_gram74_right : Option (Grid 12) := box27679_3_gram74_rightRows.map Grid.ofRows
private theorem box27679_3_gram74_right_eq : splitChild? row27679Orientation.signs box27679_3_gram74_run0 0 0 1 7 (-90740355872005) true = box27679_3_gram74_right := by decide +kernel

private def box27679_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram74_left.bind (run row27679Orientation.signs 11 0xa8977031984097408073709182719741754173417041))).map Grid.toRows)
private def box27679_3_gram75_run0 : Option (Grid 12) := box27679_3_gram75_run0Rows.map Grid.ofRows
private theorem box27679_3_gram75_run0_eq : (box27679_3_gram74_left.bind (run row27679Orientation.signs 11 0xa8977031984097408073709182719741754173417041)) = box27679_3_gram75_run0 := by decide +kernel

private theorem box27679_3_gram75_run : box27679_3_gram74_left.bind (run row27679Orientation.signs 11 0xa8977031984097408073709182719741754173417041) = box27679_3_gram75_run0 :=
  box27679_3_gram75_run0_eq

private def box27679_3_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram75_run0 0 0 3 4 (134274462677930) false).map Grid.toRows)
private def box27679_3_gram75_left : Option (Grid 12) := box27679_3_gram75_leftRows.map Grid.ofRows
private theorem box27679_3_gram75_left_eq : splitChild? row27679Orientation.signs box27679_3_gram75_run0 0 0 3 4 (134274462677930) false = box27679_3_gram75_left := by decide +kernel

private def box27679_3_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram75_run0 0 0 3 4 (134274462677930) true).map Grid.toRows)
private def box27679_3_gram75_right : Option (Grid 12) := box27679_3_gram75_rightRows.map Grid.ofRows
private theorem box27679_3_gram75_right_eq : splitChild? row27679Orientation.signs box27679_3_gram75_run0 0 0 3 4 (134274462677930) true = box27679_3_gram75_right := by decide +kernel

private def box27679_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram75_left.bind (run row27679Orientation.signs 32 0x71a5a175a174a45375815481847185415341a49085baa8b7a387a08781939843b5438043b7815481847185a7a897a397a097b384b18481939843847197417031b19381939873756398439143904375417341704154314031))).map Grid.toRows)
private def box27679_3_gram76_run0 : Option (Grid 12) := box27679_3_gram76_run0Rows.map Grid.ofRows
private theorem box27679_3_gram76_run0_eq : (box27679_3_gram75_left.bind (run row27679Orientation.signs 32 0x71a5a175a174a45375815481847185415341a49085baa8b7a387a08781939843b5438043b7815481847185a7a897a397a097b384b18481939843847197417031b19381939873756398439143904375417341704154314031)) = box27679_3_gram76_run0 := by decide +kernel

private def box27679_3_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram76_run0.bind (run row27679Orientation.signs 12 0x71a5a175a174a45375815481847185415341a49085baa8b7))).map Grid.toRows)
private def box27679_3_gram76_run32 : Option (Grid 12) := box27679_3_gram76_run32Rows.map Grid.ofRows
private theorem box27679_3_gram76_run32_eq : (box27679_3_gram76_run0.bind (run row27679Orientation.signs 12 0x71a5a175a174a45375815481847185415341a49085baa8b7)) = box27679_3_gram76_run32 := by decide +kernel

private theorem box27679_3_gram76_run : box27679_3_gram75_left.bind (run row27679Orientation.signs 44 0x71a5a175a174a45375815481847185415341a49085baa8b7a387a08781939843b5438043b7815481847185a7a897a397a097b384b18481939843847197417031b19381939873756398439143904375417341704154314031) = box27679_3_gram76_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x71a5a175a174a45375815481847185415341a49085baa8b7a387a08781939843b5438043b7815481847185a7a897a397a097b384b18481939843847197417031b19381939873756398439143904375417341704154314031 box27679_3_gram76_run0_eq (box27679_3_gram76_run32_eq)

def box27679_3_gram76 : Tree 12 := .close 44 0x71a5a175a174a45375815481847185415341a49085baa8b7a387a08781939843b5438043b7815481847185a7a897a397a097b384b18481939843847197417031b19381939873756398439143904375417341704154314031
private theorem box27679_3_gram76_checked : box27679_3_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram75_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram76_run (by decide +kernel)

private def box27679_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram75_right.bind (run row27679Orientation.signs 32 0x70637653605363a260a2763275a1a351a05170515031327053a7a387a28773a5a1756094a174a35475a3a653a4536453a871a4715471a3415341a387a187a175a85475a38573a453a4715471537185a7a387a17575a3a1328541a821a387a13284715041a821a397a17481939873a473827321739741327098409740a38775637653914390438043734170414031))).map Grid.toRows)
private def box27679_3_gram77_run0 : Option (Grid 12) := box27679_3_gram77_run0Rows.map Grid.ofRows
private theorem box27679_3_gram77_run0_eq : (box27679_3_gram75_right.bind (run row27679Orientation.signs 32 0x70637653605363a260a2763275a1a351a05170515031327053a7a387a28773a5a1756094a174a35475a3a653a4536453a871a4715471a3415341a387a187a175a85475a38573a453a4715471537185a7a387a17575a3a1328541a821a387a13284715041a821a397a17481939873a473827321739741327098409740a38775637653914390438043734170414031)) = box27679_3_gram77_run0 := by decide +kernel

private def box27679_3_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram77_run0.bind (run row27679Orientation.signs 32 0x70637653605363a260a2763275a1a351a05170515031327053a7a387a28773a5a1756094a174a35475a3a653a4536453a871a4715471a3415341a387a187a175a85475a38573a453a47154715371))).map Grid.toRows)
private def box27679_3_gram77_run32 : Option (Grid 12) := box27679_3_gram77_run32Rows.map Grid.ofRows
private theorem box27679_3_gram77_run32_eq : (box27679_3_gram77_run0.bind (run row27679Orientation.signs 32 0x70637653605363a260a2763275a1a351a05170515031327053a7a387a28773a5a1756094a174a35475a3a653a4536453a871a4715471a3415341a387a187a175a85475a38573a453a47154715371)) = box27679_3_gram77_run32 := by decide +kernel

private def box27679_3_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram77_run32.bind (run row27679Orientation.signs 7 0x70637653605363a260a2763275a1))).map Grid.toRows)
private def box27679_3_gram77_run64 : Option (Grid 12) := box27679_3_gram77_run64Rows.map Grid.ofRows
private theorem box27679_3_gram77_run64_eq : (box27679_3_gram77_run32.bind (run row27679Orientation.signs 7 0x70637653605363a260a2763275a1)) = box27679_3_gram77_run64 := by decide +kernel

private theorem box27679_3_gram77_run : box27679_3_gram75_right.bind (run row27679Orientation.signs 71 0x70637653605363a260a2763275a1a351a05170515031327053a7a387a28773a5a1756094a174a35475a3a653a4536453a871a4715471a3415341a387a187a175a85475a38573a453a4715471537185a7a387a17575a3a1328541a821a387a13284715041a821a397a17481939873a473827321739741327098409740a38775637653914390438043734170414031) = box27679_3_gram77_run64 :=
  run_from_eq row27679Orientation.signs 32 39 0x70637653605363a260a2763275a1a351a05170515031327053a7a387a28773a5a1756094a174a35475a3a653a4536453a871a4715471a3415341a387a187a175a85475a38573a453a4715471537185a7a387a17575a3a1328541a821a387a13284715041a821a397a17481939873a473827321739741327098409740a38775637653914390438043734170414031 box27679_3_gram77_run0_eq (run_from_eq row27679Orientation.signs 32 7 0x70637653605363a260a2763275a1a351a05170515031327053a7a387a28773a5a1756094a174a35475a3a653a4536453a871a4715471a3415341a387a187a175a85475a38573a453a47154715371 box27679_3_gram77_run32_eq (box27679_3_gram77_run64_eq))

def box27679_3_gram77 : Tree 12 := .close 71 0x70637653605363a260a2763275a1a351a05170515031327053a7a387a28773a5a1756094a174a35475a3a653a4536453a871a4715471a3415341a387a187a175a85475a38573a453a4715471537185a7a387a17575a3a1328541a821a387a13284715041a821a397a17481939873a473827321739741327098409740a38775637653914390438043734170414031
private theorem box27679_3_gram77_checked : box27679_3_gram77.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram75_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram77_run (by decide +kernel)

def box27679_3_gram75 : Tree 12 := .split 11 0xa8977031984097408073709182719741754173417041 3 4 (134274462677930) box27679_3_gram76 box27679_3_gram77
private theorem box27679_3_gram75_checked : box27679_3_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram74_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram75_run box27679_3_gram75_left_eq box27679_3_gram75_right_eq box27679_3_gram76_checked box27679_3_gram77_checked

private def box27679_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram74_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_3_gram78_run0 : Option (Grid 12) := box27679_3_gram78_run0Rows.map Grid.ofRows
private theorem box27679_3_gram78_run0_eq : (box27679_3_gram74_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_3_gram78_run0 := by decide +kernel

private theorem box27679_3_gram78_run : box27679_3_gram74_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_3_gram78_run0 :=
  box27679_3_gram78_run0_eq

private def box27679_3_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram78_run0 0 0 3 4 (134274462677930) false).map Grid.toRows)
private def box27679_3_gram78_left : Option (Grid 12) := box27679_3_gram78_leftRows.map Grid.ofRows
private theorem box27679_3_gram78_left_eq : splitChild? row27679Orientation.signs box27679_3_gram78_run0 0 0 3 4 (134274462677930) false = box27679_3_gram78_left := by decide +kernel

private def box27679_3_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram78_run0 0 0 3 4 (134274462677930) true).map Grid.toRows)
private def box27679_3_gram78_right : Option (Grid 12) := box27679_3_gram78_rightRows.map Grid.ofRows
private theorem box27679_3_gram78_right_eq : splitChild? row27679Orientation.signs box27679_3_gram78_run0 0 0 3 4 (134274462677930) true = box27679_3_gram78_right := by decide +kernel

private def box27679_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram78_left.bind (run row27679Orientation.signs 32 0x71a5a1757581854185baa18781939843a871b5718471a851854185baa1b8a8b7b18481939843b7818471819398739843b543547197419840b193b78391438043754173415431))).map Grid.toRows)
private def box27679_3_gram79_run0 : Option (Grid 12) := box27679_3_gram79_run0Rows.map Grid.ofRows
private theorem box27679_3_gram79_run0_eq : (box27679_3_gram78_left.bind (run row27679Orientation.signs 32 0x71a5a1757581854185baa18781939843a871b5718471a851854185baa1b8a8b7b18481939843b7818471819398739843b543547197419840b193b78391438043754173415431)) = box27679_3_gram79_run0 := by decide +kernel

private def box27679_3_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram79_run0.bind (run row27679Orientation.signs 3 0x71a5a1757581))).map Grid.toRows)
private def box27679_3_gram79_run32 : Option (Grid 12) := box27679_3_gram79_run32Rows.map Grid.ofRows
private theorem box27679_3_gram79_run32_eq : (box27679_3_gram79_run0.bind (run row27679Orientation.signs 3 0x71a5a1757581)) = box27679_3_gram79_run32 := by decide +kernel

private theorem box27679_3_gram79_run : box27679_3_gram78_left.bind (run row27679Orientation.signs 35 0x71a5a1757581854185baa18781939843a871b5718471a851854185baa1b8a8b7b18481939843b7818471819398739843b543547197419840b193b78391438043754173415431) = box27679_3_gram79_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x71a5a1757581854185baa18781939843a871b5718471a851854185baa1b8a8b7b18481939843b7818471819398739843b543547197419840b193b78391438043754173415431 box27679_3_gram79_run0_eq (box27679_3_gram79_run32_eq)

def box27679_3_gram79 : Tree 12 := .close 35 0x71a5a1757581854185baa18781939843a871b5718471a851854185baa1b8a8b7b18481939843b7818471819398739843b543547197419840b193b78391438043754173415431
private theorem box27679_3_gram79_checked : box27679_3_gram79.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram78_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram79_run (by decide +kernel)

private def box27679_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram78_right.bind (run row27679Orientation.signs 32 0x90729271219092a69265a6735273a940a3547583a653a453a06295715471a49085baa387a08775a3a653a871a851a05185baa387a1878573a863a6535341504186b9a387b584b68386738573a863a65385715471862186b9617575a3b673a673b781a387b184a8978697a3976197b193819398738273217360737563526376328471974132709840b384b7838173807376539843914390438043734170414031))).map Grid.toRows)
private def box27679_3_gram80_run0 : Option (Grid 12) := box27679_3_gram80_run0Rows.map Grid.ofRows
private theorem box27679_3_gram80_run0_eq : (box27679_3_gram78_right.bind (run row27679Orientation.signs 32 0x90729271219092a69265a6735273a940a3547583a653a453a06295715471a49085baa387a08775a3a653a871a851a05185baa387a1878573a863a6535341504186b9a387b584b68386738573a863a65385715471862186b9617575a3b673a673b781a387b184a8978697a3976197b193819398738273217360737563526376328471974132709840b384b7838173807376539843914390438043734170414031)) = box27679_3_gram80_run0 := by decide +kernel

private def box27679_3_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram80_run0.bind (run row27679Orientation.signs 32 0x90729271219092a69265a6735273a940a3547583a653a453a06295715471a49085baa387a08775a3a653a871a851a05185baa387a1878573a863a6535341504186b9a387b584b68386738573a863a65385715471862186b9617575a3b673a673))).map Grid.toRows)
private def box27679_3_gram80_run32 : Option (Grid 12) := box27679_3_gram80_run32Rows.map Grid.ofRows
private theorem box27679_3_gram80_run32_eq : (box27679_3_gram80_run0.bind (run row27679Orientation.signs 32 0x90729271219092a69265a6735273a940a3547583a653a453a06295715471a49085baa387a08775a3a653a871a851a05185baa387a1878573a863a6535341504186b9a387b584b68386738573a863a65385715471862186b9617575a3b673a673)) = box27679_3_gram80_run32 := by decide +kernel

private def box27679_3_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram80_run32.bind (run row27679Orientation.signs 16 0x90729271219092a69265a6735273a940a3547583a653a453a06295715471a490))).map Grid.toRows)
private def box27679_3_gram80_run64 : Option (Grid 12) := box27679_3_gram80_run64Rows.map Grid.ofRows
private theorem box27679_3_gram80_run64_eq : (box27679_3_gram80_run32.bind (run row27679Orientation.signs 16 0x90729271219092a69265a6735273a940a3547583a653a453a06295715471a490)) = box27679_3_gram80_run64 := by decide +kernel

private theorem box27679_3_gram80_run : box27679_3_gram78_right.bind (run row27679Orientation.signs 80 0x90729271219092a69265a6735273a940a3547583a653a453a06295715471a49085baa387a08775a3a653a871a851a05185baa387a1878573a863a6535341504186b9a387b584b68386738573a863a65385715471862186b9617575a3b673a673b781a387b184a8978697a3976197b193819398738273217360737563526376328471974132709840b384b7838173807376539843914390438043734170414031) = box27679_3_gram80_run64 :=
  run_from_eq row27679Orientation.signs 32 48 0x90729271219092a69265a6735273a940a3547583a653a453a06295715471a49085baa387a08775a3a653a871a851a05185baa387a1878573a863a6535341504186b9a387b584b68386738573a863a65385715471862186b9617575a3b673a673b781a387b184a8978697a3976197b193819398738273217360737563526376328471974132709840b384b7838173807376539843914390438043734170414031 box27679_3_gram80_run0_eq (run_from_eq row27679Orientation.signs 32 16 0x90729271219092a69265a6735273a940a3547583a653a453a06295715471a49085baa387a08775a3a653a871a851a05185baa387a1878573a863a6535341504186b9a387b584b68386738573a863a65385715471862186b9617575a3b673a673 box27679_3_gram80_run32_eq (box27679_3_gram80_run64_eq))

def box27679_3_gram80 : Tree 12 := .close 80 0x90729271219092a69265a6735273a940a3547583a653a453a06295715471a49085baa387a08775a3a653a871a851a05185baa387a1878573a863a6535341504186b9a387b584b68386738573a863a65385715471862186b9617575a3b673a673b781a387b184a8978697a3976197b193819398738273217360737563526376328471974132709840b384b7838173807376539843914390438043734170414031
private theorem box27679_3_gram80_checked : box27679_3_gram80.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram78_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram80_run (by decide +kernel)

def box27679_3_gram78 : Tree 12 := .split 2 0x70317341 3 4 (134274462677930) box27679_3_gram79 box27679_3_gram80
private theorem box27679_3_gram78_checked : box27679_3_gram78.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram74_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram78_run box27679_3_gram78_left_eq box27679_3_gram78_right_eq box27679_3_gram79_checked box27679_3_gram80_checked

def box27679_3_gram74 : Tree 12 := .split 4 0x9143904354314031 1 7 (-90740355872005) box27679_3_gram75 box27679_3_gram78
private theorem box27679_3_gram74_checked : box27679_3_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram73_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram74_run box27679_3_gram74_left_eq box27679_3_gram74_right_eq box27679_3_gram75_checked box27679_3_gram78_checked

private def box27679_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram73_right.bind (run row27679Orientation.signs 4 0x7031914073414031))).map Grid.toRows)
private def box27679_3_gram81_run0 : Option (Grid 12) := box27679_3_gram81_run0Rows.map Grid.ofRows
private theorem box27679_3_gram81_run0_eq : (box27679_3_gram73_right.bind (run row27679Orientation.signs 4 0x7031914073414031)) = box27679_3_gram81_run0 := by decide +kernel

private theorem box27679_3_gram81_run : box27679_3_gram73_right.bind (run row27679Orientation.signs 4 0x7031914073414031) = box27679_3_gram81_run0 :=
  box27679_3_gram81_run0_eq

private def box27679_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram81_run0 0 0 1 7 (-90740355872005) false).map Grid.toRows)
private def box27679_3_gram81_left : Option (Grid 12) := box27679_3_gram81_leftRows.map Grid.ofRows
private theorem box27679_3_gram81_left_eq : splitChild? row27679Orientation.signs box27679_3_gram81_run0 0 0 1 7 (-90740355872005) false = box27679_3_gram81_left := by decide +kernel

private def box27679_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram81_run0 0 0 1 7 (-90740355872005) true).map Grid.toRows)
private def box27679_3_gram81_right : Option (Grid 12) := box27679_3_gram81_rightRows.map Grid.ofRows
private theorem box27679_3_gram81_right_eq : splitChild? row27679Orientation.signs box27679_3_gram81_run0 0 0 1 7 (-90740355872005) true = box27679_3_gram81_right := by decide +kernel

private def box27679_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram81_left.bind (run row27679Orientation.signs 6 0x327076538271974173417041))).map Grid.toRows)
private def box27679_3_gram82_run0 : Option (Grid 12) := box27679_3_gram82_run0Rows.map Grid.ofRows
private theorem box27679_3_gram82_run0_eq : (box27679_3_gram81_left.bind (run row27679Orientation.signs 6 0x327076538271974173417041)) = box27679_3_gram82_run0 := by decide +kernel

private theorem box27679_3_gram82_run : box27679_3_gram81_left.bind (run row27679Orientation.signs 6 0x327076538271974173417041) = box27679_3_gram82_run0 :=
  box27679_3_gram82_run0_eq

private def box27679_3_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram82_run0 0 0 3 4 (154557652417448) false).map Grid.toRows)
private def box27679_3_gram82_left : Option (Grid 12) := box27679_3_gram82_leftRows.map Grid.ofRows
private theorem box27679_3_gram82_left_eq : splitChild? row27679Orientation.signs box27679_3_gram82_run0 0 0 3 4 (154557652417448) false = box27679_3_gram82_left := by decide +kernel

private def box27679_3_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram82_run0 0 0 3 4 (154557652417448) true).map Grid.toRows)
private def box27679_3_gram82_right : Option (Grid 12) := box27679_3_gram82_rightRows.map Grid.ofRows
private theorem box27679_3_gram82_right_eq : splitChild? row27679Orientation.signs box27679_3_gram82_run0 0 0 3 4 (154557652417448) true = box27679_3_gram82_right := by decide +kernel

private def box27679_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram82_left.bind (run row27679Orientation.signs 32 0x216552a361a3a673a273a65353a2a372a172a352a251a3417621a387a18721a5a175617575a37532a851534185a7a387a18775965296a8545273a45395718571a471547185a7a17575a3a132a387a8219270a39761978273217375637632a13284719741327097409140a397a38781732173914390437341704154314031))).map Grid.toRows)
private def box27679_3_gram83_run0 : Option (Grid 12) := box27679_3_gram83_run0Rows.map Grid.ofRows
private theorem box27679_3_gram83_run0_eq : (box27679_3_gram82_left.bind (run row27679Orientation.signs 32 0x216552a361a3a673a273a65353a2a372a172a352a251a3417621a387a18721a5a175617575a37532a851534185a7a387a18775965296a8545273a45395718571a471547185a7a17575a3a132a387a8219270a39761978273217375637632a13284719741327097409140a397a38781732173914390437341704154314031)) = box27679_3_gram83_run0 := by decide +kernel

private def box27679_3_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram83_run0.bind (run row27679Orientation.signs 31 0x216552a361a3a673a273a65353a2a372a172a352a251a3417621a387a18721a5a175617575a37532a851534185a7a387a18775965296a8545273a4539571))).map Grid.toRows)
private def box27679_3_gram83_run32 : Option (Grid 12) := box27679_3_gram83_run32Rows.map Grid.ofRows
private theorem box27679_3_gram83_run32_eq : (box27679_3_gram83_run0.bind (run row27679Orientation.signs 31 0x216552a361a3a673a273a65353a2a372a172a352a251a3417621a387a18721a5a175617575a37532a851534185a7a387a18775965296a8545273a4539571)) = box27679_3_gram83_run32 := by decide +kernel

private theorem box27679_3_gram83_run : box27679_3_gram82_left.bind (run row27679Orientation.signs 63 0x216552a361a3a673a273a65353a2a372a172a352a251a3417621a387a18721a5a175617575a37532a851534185a7a387a18775965296a8545273a45395718571a471547185a7a17575a3a132a387a8219270a39761978273217375637632a13284719741327097409140a397a38781732173914390437341704154314031) = box27679_3_gram83_run32 :=
  run_from_eq row27679Orientation.signs 32 31 0x216552a361a3a673a273a65353a2a372a172a352a251a3417621a387a18721a5a175617575a37532a851534185a7a387a18775965296a8545273a45395718571a471547185a7a17575a3a132a387a8219270a39761978273217375637632a13284719741327097409140a397a38781732173914390437341704154314031 box27679_3_gram83_run0_eq (box27679_3_gram83_run32_eq)

def box27679_3_gram83 : Tree 12 := .close 63 0x216552a361a3a673a273a65353a2a372a172a352a251a3417621a387a18721a5a175617575a37532a851534185a7a387a18775965296a8545273a45395718571a471547185a7a17575a3a132a387a8219270a39761978273217375637632a13284719741327097409140a397a38781732173914390437341704154314031
private theorem box27679_3_gram83_checked : box27679_3_gram83.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram82_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram83_run (by decide +kernel)

private def box27679_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram82_right.bind (run row27679Orientation.signs 19 0xa821a3976197a387b1938273217376329741327097409140b384914390438043734170414031))).map Grid.toRows)
private def box27679_3_gram84_run0 : Option (Grid 12) := box27679_3_gram84_run0Rows.map Grid.ofRows
private theorem box27679_3_gram84_run0_eq : (box27679_3_gram82_right.bind (run row27679Orientation.signs 19 0xa821a3976197a387b1938273217376329741327097409140b384914390438043734170414031)) = box27679_3_gram84_run0 := by decide +kernel

private theorem box27679_3_gram84_run : box27679_3_gram82_right.bind (run row27679Orientation.signs 19 0xa821a3976197a387b1938273217376329741327097409140b384914390438043734170414031) = box27679_3_gram84_run0 :=
  box27679_3_gram84_run0_eq

private def box27679_3_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram84_run0 0 0 1 7 (-96019790923102) false).map Grid.toRows)
private def box27679_3_gram84_left : Option (Grid 12) := box27679_3_gram84_leftRows.map Grid.ofRows
private theorem box27679_3_gram84_left_eq : splitChild? row27679Orientation.signs box27679_3_gram84_run0 0 0 1 7 (-96019790923102) false = box27679_3_gram84_left := by decide +kernel

private def box27679_3_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram84_run0 0 0 1 7 (-96019790923102) true).map Grid.toRows)
private def box27679_3_gram84_right : Option (Grid 12) := box27679_3_gram84_rightRows.map Grid.ofRows
private theorem box27679_3_gram84_right_eq : splitChild? row27679Orientation.signs box27679_3_gram84_run0 0 0 1 7 (-96019790923102) true = box27679_3_gram84_right := by decide +kernel

private def box27679_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram84_left.bind (run row27679Orientation.signs 32 0xa0b4b083a073b3a2a471a371b261b621a321b490a1b8b1a781a7a387a087b2969276a1756175b284b184b08475a3b793b6738273217375637632b781b28184714231a821b790b490b290927032709740a3976197a387a165b184b084b083a6738273817321738073763284718271974173417041))).map Grid.toRows)
private def box27679_3_gram85_run0 : Option (Grid 12) := box27679_3_gram85_run0Rows.map Grid.ofRows
private theorem box27679_3_gram85_run0_eq : (box27679_3_gram84_left.bind (run row27679Orientation.signs 32 0xa0b4b083a073b3a2a471a371b261b621a321b490a1b8b1a781a7a387a087b2969276a1756175b284b184b08475a3b793b6738273217375637632b781b28184714231a821b790b490b290927032709740a3976197a387a165b184b084b083a6738273817321738073763284718271974173417041)) = box27679_3_gram85_run0 := by decide +kernel

private def box27679_3_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram85_run0.bind (run row27679Orientation.signs 26 0xa0b4b083a073b3a2a471a371b261b621a321b490a1b8b1a781a7a387a087b2969276a1756175b284b184b08475a3b793b6738273))).map Grid.toRows)
private def box27679_3_gram85_run32 : Option (Grid 12) := box27679_3_gram85_run32Rows.map Grid.ofRows
private theorem box27679_3_gram85_run32_eq : (box27679_3_gram85_run0.bind (run row27679Orientation.signs 26 0xa0b4b083a073b3a2a471a371b261b621a321b490a1b8b1a781a7a387a087b2969276a1756175b284b184b08475a3b793b6738273)) = box27679_3_gram85_run32 := by decide +kernel

private theorem box27679_3_gram85_run : box27679_3_gram84_left.bind (run row27679Orientation.signs 58 0xa0b4b083a073b3a2a471a371b261b621a321b490a1b8b1a781a7a387a087b2969276a1756175b284b184b08475a3b793b6738273217375637632b781b28184714231a821b790b490b290927032709740a3976197a387a165b184b084b083a6738273817321738073763284718271974173417041) = box27679_3_gram85_run32 :=
  run_from_eq row27679Orientation.signs 32 26 0xa0b4b083a073b3a2a471a371b261b621a321b490a1b8b1a781a7a387a087b2969276a1756175b284b184b08475a3b793b6738273217375637632b781b28184714231a821b790b490b290927032709740a3976197a387a165b184b084b083a6738273817321738073763284718271974173417041 box27679_3_gram85_run0_eq (box27679_3_gram85_run32_eq)

def box27679_3_gram85 : Tree 12 := .close 58 0xa0b4b083a073b3a2a471a371b261b621a321b490a1b8b1a781a7a387a087b2969276a1756175b284b184b08475a3b793b6738273217375637632b781b28184714231a821b790b490b290927032709740a3976197a387a165b184b084b083a6738273817321738073763284718271974173417041
private theorem box27679_3_gram85_checked : box27679_3_gram85.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram84_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram85_run (by decide +kernel)

private def box27679_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram84_right.bind (run row27679Orientation.signs 21 0x7651753153a76197a387a3756175a36575a3a67375637632a8213270a397a38782738173974173417041))).map Grid.toRows)
private def box27679_3_gram86_run0 : Option (Grid 12) := box27679_3_gram86_run0Rows.map Grid.ofRows
private theorem box27679_3_gram86_run0_eq : (box27679_3_gram84_right.bind (run row27679Orientation.signs 21 0x7651753153a76197a387a3756175a36575a3a67375637632a8213270a397a38782738173974173417041)) = box27679_3_gram86_run0 := by decide +kernel

private theorem box27679_3_gram86_run : box27679_3_gram84_right.bind (run row27679Orientation.signs 21 0x7651753153a76197a387a3756175a36575a3a67375637632a8213270a397a38782738173974173417041) = box27679_3_gram86_run0 :=
  box27679_3_gram86_run0_eq

def box27679_3_gram86 : Tree 12 := .close 21 0x7651753153a76197a387a3756175a36575a3a67375637632a8213270a397a38782738173974173417041
private theorem box27679_3_gram86_checked : box27679_3_gram86.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram84_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram86_run (by decide +kernel)

def box27679_3_gram84 : Tree 12 := .split 19 0xa821a3976197a387b1938273217376329741327097409140b384914390438043734170414031 1 7 (-96019790923102) box27679_3_gram85 box27679_3_gram86
private theorem box27679_3_gram84_checked : box27679_3_gram84.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram82_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram84_run box27679_3_gram84_left_eq box27679_3_gram84_right_eq box27679_3_gram85_checked box27679_3_gram86_checked

def box27679_3_gram82 : Tree 12 := .split 6 0x327076538271974173417041 3 4 (154557652417448) box27679_3_gram83 box27679_3_gram84
private theorem box27679_3_gram82_checked : box27679_3_gram82.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram81_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram82_run box27679_3_gram82_left_eq box27679_3_gram82_right_eq box27679_3_gram83_checked box27679_3_gram84_checked

private theorem box27679_3_gram87_run : box27679_3_gram81_right.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram81_right :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram81_right

private def box27679_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram81_right 0 0 3 4 (154557652417448) false).map Grid.toRows)
private def box27679_3_gram87_left : Option (Grid 12) := box27679_3_gram87_leftRows.map Grid.ofRows
private theorem box27679_3_gram87_left_eq : splitChild? row27679Orientation.signs box27679_3_gram81_right 0 0 3 4 (154557652417448) false = box27679_3_gram87_left := by decide +kernel

private def box27679_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram81_right 0 0 3 4 (154557652417448) true).map Grid.toRows)
private def box27679_3_gram87_right : Option (Grid 12) := box27679_3_gram87_rightRows.map Grid.ofRows
private theorem box27679_3_gram87_right_eq : splitChild? row27679Orientation.signs box27679_3_gram81_right 0 0 3 4 (154557652417448) true = box27679_3_gram87_right := by decide +kernel

private def box27679_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram87_left.bind (run row27679Orientation.signs 17 0xa13252a3a387a897a397217352639741327098408073914390438043734170414031))).map Grid.toRows)
private def box27679_3_gram88_run0 : Option (Grid 12) := box27679_3_gram88_run0Rows.map Grid.ofRows
private theorem box27679_3_gram88_run0_eq : (box27679_3_gram87_left.bind (run row27679Orientation.signs 17 0xa13252a3a387a897a397217352639741327098408073914390438043734170414031)) = box27679_3_gram88_run0 := by decide +kernel

private theorem box27679_3_gram88_run : box27679_3_gram87_left.bind (run row27679Orientation.signs 17 0xa13252a3a387a897a397217352639741327098408073914390438043734170414031) = box27679_3_gram88_run0 :=
  box27679_3_gram88_run0_eq

private def box27679_3_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram88_run0 0 0 1 7 (-85460920820908) false).map Grid.toRows)
private def box27679_3_gram88_left : Option (Grid 12) := box27679_3_gram88_leftRows.map Grid.ofRows
private theorem box27679_3_gram88_left_eq : splitChild? row27679Orientation.signs box27679_3_gram88_run0 0 0 1 7 (-85460920820908) false = box27679_3_gram88_left := by decide +kernel

private def box27679_3_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram88_run0 0 0 1 7 (-85460920820908) true).map Grid.toRows)
private def box27679_3_gram88_right : Option (Grid 12) := box27679_3_gram88_rightRows.map Grid.ofRows
private theorem box27679_3_gram88_right_eq : splitChild? row27679Orientation.signs box27679_3_gram88_run0 0 0 1 7 (-85460920820908) true = box27679_3_gram88_right := by decide +kernel

private def box27679_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram88_left.bind (run row27679Orientation.signs 15 0x716575a3a371a32132706197a387a17575a3217375637632974173417041))).map Grid.toRows)
private def box27679_3_gram89_run0 : Option (Grid 12) := box27679_3_gram89_run0Rows.map Grid.ofRows
private theorem box27679_3_gram89_run0_eq : (box27679_3_gram88_left.bind (run row27679Orientation.signs 15 0x716575a3a371a32132706197a387a17575a3217375637632974173417041)) = box27679_3_gram89_run0 := by decide +kernel

private theorem box27679_3_gram89_run : box27679_3_gram88_left.bind (run row27679Orientation.signs 15 0x716575a3a371a32132706197a387a17575a3217375637632974173417041) = box27679_3_gram89_run0 :=
  box27679_3_gram89_run0_eq

def box27679_3_gram89 : Tree 12 := .close 15 0x716575a3a371a32132706197a387a17575a3217375637632974173417041
private theorem box27679_3_gram89_checked : box27679_3_gram89.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram88_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram89_run (by decide +kernel)

private def box27679_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram88_right.bind (run row27679Orientation.signs 16 0x716575a3a371a32132706197a387a17575a32173756376327532974173417041))).map Grid.toRows)
private def box27679_3_gram90_run0 : Option (Grid 12) := box27679_3_gram90_run0Rows.map Grid.ofRows
private theorem box27679_3_gram90_run0_eq : (box27679_3_gram88_right.bind (run row27679Orientation.signs 16 0x716575a3a371a32132706197a387a17575a32173756376327532974173417041)) = box27679_3_gram90_run0 := by decide +kernel

private theorem box27679_3_gram90_run : box27679_3_gram88_right.bind (run row27679Orientation.signs 16 0x716575a3a371a32132706197a387a17575a32173756376327532974173417041) = box27679_3_gram90_run0 :=
  box27679_3_gram90_run0_eq

def box27679_3_gram90 : Tree 12 := .close 16 0x716575a3a371a32132706197a387a17575a32173756376327532974173417041
private theorem box27679_3_gram90_checked : box27679_3_gram90.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram88_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram90_run (by decide +kernel)

def box27679_3_gram88 : Tree 12 := .split 17 0xa13252a3a387a897a397217352639741327098408073914390438043734170414031 1 7 (-85460920820908) box27679_3_gram89 box27679_3_gram90
private theorem box27679_3_gram88_checked : box27679_3_gram88.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram87_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram88_run box27679_3_gram88_left_eq box27679_3_gram88_right_eq box27679_3_gram89_checked box27679_3_gram90_checked

private def box27679_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram87_right.bind (run row27679Orientation.signs 24 0xa821a387a132a821a387a165a673a897a397619782732173756376329741327098409140a38791439043734170414031))).map Grid.toRows)
private def box27679_3_gram91_run0 : Option (Grid 12) := box27679_3_gram91_run0Rows.map Grid.ofRows
private theorem box27679_3_gram91_run0_eq : (box27679_3_gram87_right.bind (run row27679Orientation.signs 24 0xa821a387a132a821a387a165a673a897a397619782732173756376329741327098409140a38791439043734170414031)) = box27679_3_gram91_run0 := by decide +kernel

private theorem box27679_3_gram91_run : box27679_3_gram87_right.bind (run row27679Orientation.signs 24 0xa821a387a132a821a387a165a673a897a397619782732173756376329741327098409140a38791439043734170414031) = box27679_3_gram91_run0 :=
  box27679_3_gram91_run0_eq

private def box27679_3_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram91_run0 0 0 1 7 (-85460920820908) false).map Grid.toRows)
private def box27679_3_gram91_left : Option (Grid 12) := box27679_3_gram91_leftRows.map Grid.ofRows
private theorem box27679_3_gram91_left_eq : splitChild? row27679Orientation.signs box27679_3_gram91_run0 0 0 1 7 (-85460920820908) false = box27679_3_gram91_left := by decide +kernel

private def box27679_3_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram91_run0 0 0 1 7 (-85460920820908) true).map Grid.toRows)
private def box27679_3_gram91_right : Option (Grid 12) := box27679_3_gram91_rightRows.map Grid.ofRows
private theorem box27679_3_gram91_right_eq : splitChild? row27679Orientation.signs box27679_3_gram91_run0 0 0 1 7 (-85460920820908) true = box27679_3_gram91_right := by decide +kernel

private def box27679_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram91_left.bind (run row27679Orientation.signs 24 0x317676a573a561a5a675a36575a3a673a1737563a6537632a1325341a3213270a387a165a67321737632547173417041))).map Grid.toRows)
private def box27679_3_gram92_run0 : Option (Grid 12) := box27679_3_gram92_run0Rows.map Grid.ofRows
private theorem box27679_3_gram92_run0_eq : (box27679_3_gram91_left.bind (run row27679Orientation.signs 24 0x317676a573a561a5a675a36575a3a673a1737563a6537632a1325341a3213270a387a165a67321737632547173417041)) = box27679_3_gram92_run0 := by decide +kernel

private theorem box27679_3_gram92_run : box27679_3_gram91_left.bind (run row27679Orientation.signs 24 0x317676a573a561a5a675a36575a3a673a1737563a6537632a1325341a3213270a387a165a67321737632547173417041) = box27679_3_gram92_run0 :=
  box27679_3_gram92_run0_eq

def box27679_3_gram92 : Tree 12 := .close 24 0x317676a573a561a5a675a36575a3a673a1737563a6537632a1325341a3213270a387a165a67321737632547173417041
private theorem box27679_3_gram92_checked : box27679_3_gram92.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram91_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram92_run (by decide +kernel)

private def box27679_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram91_right.bind (run row27679Orientation.signs 11 0x73a5a365a6737563763253413270a387547173417041))).map Grid.toRows)
private def box27679_3_gram93_run0 : Option (Grid 12) := box27679_3_gram93_run0Rows.map Grid.ofRows
private theorem box27679_3_gram93_run0_eq : (box27679_3_gram91_right.bind (run row27679Orientation.signs 11 0x73a5a365a6737563763253413270a387547173417041)) = box27679_3_gram93_run0 := by decide +kernel

private theorem box27679_3_gram93_run : box27679_3_gram91_right.bind (run row27679Orientation.signs 11 0x73a5a365a6737563763253413270a387547173417041) = box27679_3_gram93_run0 :=
  box27679_3_gram93_run0_eq

def box27679_3_gram93 : Tree 12 := .close 11 0x73a5a365a6737563763253413270a387547173417041
private theorem box27679_3_gram93_checked : box27679_3_gram93.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram91_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram93_run (by decide +kernel)

def box27679_3_gram91 : Tree 12 := .split 24 0xa821a387a132a821a387a165a673a897a397619782732173756376329741327098409140a38791439043734170414031 1 7 (-85460920820908) box27679_3_gram92 box27679_3_gram93
private theorem box27679_3_gram91_checked : box27679_3_gram91.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram87_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram91_run box27679_3_gram91_left_eq box27679_3_gram91_right_eq box27679_3_gram92_checked box27679_3_gram93_checked

def box27679_3_gram87 : Tree 12 := .split 0 0x0 3 4 (154557652417448) box27679_3_gram88 box27679_3_gram91
private theorem box27679_3_gram87_checked : box27679_3_gram87.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram81_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram87_run box27679_3_gram87_left_eq box27679_3_gram87_right_eq box27679_3_gram88_checked box27679_3_gram91_checked

def box27679_3_gram81 : Tree 12 := .split 4 0x7031914073414031 1 7 (-90740355872005) box27679_3_gram82 box27679_3_gram87
private theorem box27679_3_gram81_checked : box27679_3_gram81.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram73_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram81_run box27679_3_gram81_left_eq box27679_3_gram81_right_eq box27679_3_gram82_checked box27679_3_gram87_checked

def box27679_3_gram73 : Tree 12 := .split 0 0x0 3 4 (144416057547689) box27679_3_gram74 box27679_3_gram81
theorem box27679_3_gram73_checked : box27679_3_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram72_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram73_run box27679_3_gram73_left_eq box27679_3_gram73_right_eq box27679_3_gram74_checked box27679_3_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
