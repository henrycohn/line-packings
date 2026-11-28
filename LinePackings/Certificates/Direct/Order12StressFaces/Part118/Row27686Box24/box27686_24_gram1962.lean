module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1916_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_24_gram1962_run0 : Option (Grid 12) := box27686_24_gram1962_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1962_run0_eq : (box27686_24_gram1916_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_24_gram1962_run0 := by decide +kernel

private theorem box27686_24_gram1962_run : box27686_24_gram1916_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_24_gram1962_run0 :=
  box27686_24_gram1962_run0_eq

private def box27686_24_gram1962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1962_run0 0 0 3 7 (90191445375991) false).map Grid.toRows)
private def box27686_24_gram1962_left : Option (Grid 12) := box27686_24_gram1962_leftRows.map Grid.ofRows
private theorem box27686_24_gram1962_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1962_run0 0 0 3 7 (90191445375991) false = box27686_24_gram1962_left := by decide +kernel

private def box27686_24_gram1962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1962_run0 0 0 3 7 (90191445375991) true).map Grid.toRows)
private def box27686_24_gram1962_right : Option (Grid 12) := box27686_24_gram1962_rightRows.map Grid.ofRows
private theorem box27686_24_gram1962_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1962_run0 0 0 3 7 (90191445375991) true = box27686_24_gram1962_right := by decide +kernel

private def box27686_24_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1962_left.bind (run row27686Orientation.signs 6 0x75a35341547143a775a39173))).map Grid.toRows)
private def box27686_24_gram1963_run0 : Option (Grid 12) := box27686_24_gram1963_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1963_run0_eq : (box27686_24_gram1962_left.bind (run row27686Orientation.signs 6 0x75a35341547143a775a39173)) = box27686_24_gram1963_run0 := by decide +kernel

private theorem box27686_24_gram1963_run : box27686_24_gram1962_left.bind (run row27686Orientation.signs 6 0x75a35341547143a775a39173) = box27686_24_gram1963_run0 :=
  box27686_24_gram1963_run0_eq

private def box27686_24_gram1963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1963_run0 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram1963_left : Option (Grid 12) := box27686_24_gram1963_leftRows.map Grid.ofRows
private theorem box27686_24_gram1963_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1963_run0 0 0 1 7 (-94769787918477) false = box27686_24_gram1963_left := by decide +kernel

private def box27686_24_gram1963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1963_run0 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram1963_right : Option (Grid 12) := box27686_24_gram1963_rightRows.map Grid.ofRows
private theorem box27686_24_gram1963_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1963_run0 0 0 1 7 (-94769787918477) true = box27686_24_gram1963_right := by decide +kernel

private def box27686_24_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1963_left.bind (run row27686Orientation.signs 5 0xa5735371a35173517531))).map Grid.toRows)
private def box27686_24_gram1964_run0 : Option (Grid 12) := box27686_24_gram1964_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1964_run0_eq : (box27686_24_gram1963_left.bind (run row27686Orientation.signs 5 0xa5735371a35173517531)) = box27686_24_gram1964_run0 := by decide +kernel

private theorem box27686_24_gram1964_run : box27686_24_gram1963_left.bind (run row27686Orientation.signs 5 0xa5735371a35173517531) = box27686_24_gram1964_run0 :=
  box27686_24_gram1964_run0_eq

def box27686_24_gram1964 : Tree 12 := .close 5 0xa5735371a35173517531
private theorem box27686_24_gram1964_checked : box27686_24_gram1964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1963_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1964_run (by decide +kernel)

private def box27686_24_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1963_right.bind (run row27686Orientation.signs 3 0x507370519741))).map Grid.toRows)
private def box27686_24_gram1965_run0 : Option (Grid 12) := box27686_24_gram1965_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1965_run0_eq : (box27686_24_gram1963_right.bind (run row27686Orientation.signs 3 0x507370519741)) = box27686_24_gram1965_run0 := by decide +kernel

private theorem box27686_24_gram1965_run : box27686_24_gram1963_right.bind (run row27686Orientation.signs 3 0x507370519741) = box27686_24_gram1965_run0 :=
  box27686_24_gram1965_run0_eq

private def box27686_24_gram1965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1965_run0 0 0 1 10 (179276215486236) false).map Grid.toRows)
private def box27686_24_gram1965_left : Option (Grid 12) := box27686_24_gram1965_leftRows.map Grid.ofRows
private theorem box27686_24_gram1965_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1965_run0 0 0 1 10 (179276215486236) false = box27686_24_gram1965_left := by decide +kernel

private def box27686_24_gram1965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1965_run0 0 0 1 10 (179276215486236) true).map Grid.toRows)
private def box27686_24_gram1965_right : Option (Grid 12) := box27686_24_gram1965_rightRows.map Grid.ofRows
private theorem box27686_24_gram1965_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1965_run0 0 0 1 10 (179276215486236) true = box27686_24_gram1965_right := by decide +kernel

private def box27686_24_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1965_left.bind (run row27686Orientation.signs 32 0x75a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a3a35180a1a4715371a051))).map Grid.toRows)
private def box27686_24_gram1966_run0 : Option (Grid 12) := box27686_24_gram1966_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1966_run0_eq : (box27686_24_gram1965_left.bind (run row27686Orientation.signs 32 0x75a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a3a35180a1a4715371a051)) = box27686_24_gram1966_run0 := by decide +kernel

private def box27686_24_gram1966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1966_run0.bind (run row27686Orientation.signs 3 0x75a35371a351))).map Grid.toRows)
private def box27686_24_gram1966_run32 : Option (Grid 12) := box27686_24_gram1966_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1966_run32_eq : (box27686_24_gram1966_run0.bind (run row27686Orientation.signs 3 0x75a35371a351)) = box27686_24_gram1966_run32 := by decide +kernel

private theorem box27686_24_gram1966_run : box27686_24_gram1965_left.bind (run row27686Orientation.signs 35 0x75a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a3a35180a1a4715371a051) = box27686_24_gram1966_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x75a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a3a35180a1a4715371a051 box27686_24_gram1966_run0_eq (box27686_24_gram1966_run32_eq)

private def box27686_24_gram1966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1966_run32 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram1966_left : Option (Grid 12) := box27686_24_gram1966_leftRows.map Grid.ofRows
private theorem box27686_24_gram1966_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1966_run32 0 0 3 7 (78370006716073) false = box27686_24_gram1966_left := by decide +kernel

private def box27686_24_gram1966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1966_run32 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram1966_right : Option (Grid 12) := box27686_24_gram1966_rightRows.map Grid.ofRows
private theorem box27686_24_gram1966_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1966_run32 0 0 3 7 (78370006716073) true = box27686_24_gram1966_right := by decide +kernel

private def box27686_24_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1966_left.bind (run row27686Orientation.signs 32 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a098409740213032a761a587a375a381a380a3a273914370a284715371a351a051705150314031a62132a0213084a743a732a761a587a375a381a3a2735371a451a351a05154315031a62132a0213043a732a761a575a3a2735371a351a0515031a62132a0213032a761a575a3a2735371a351a62132a0213061a575a3a2735371a351a62132a0213032a761a575a3a2735371a35132a032a775a3a2735371a35132a075a3a2735371a351a051503132a075a3a2735371a35132a032a775a3a273))).map Grid.toRows)
private def box27686_24_gram1967_run0 : Option (Grid 12) := box27686_24_gram1967_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1967_run0_eq : (box27686_24_gram1966_left.bind (run row27686Orientation.signs 32 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a098409740213032a761a587a375a381a380a3a273914370a284715371a351a051705150314031a62132a0213084a743a732a761a587a375a381a3a2735371a451a351a05154315031a62132a0213043a732a761a575a3a2735371a351a0515031a62132a0213032a761a575a3a2735371a351a62132a0213061a575a3a2735371a351a62132a0213032a761a575a3a2735371a35132a032a775a3a2735371a35132a075a3a2735371a351a051503132a075a3a2735371a35132a032a775a3a273)) = box27686_24_gram1967_run0 := by decide +kernel

private def box27686_24_gram1967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1967_run0.bind (run row27686Orientation.signs 32 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a098409740213032a761a587a375a381a380a3a273914370a284715371a351a051705150314031a62132a0213084a743a732a761a587a375a381a3a2735371a451a351a05154315031a62132a0213043a732a761a575a3a2735371a351a0515031a62132a0213032a761a575a3a2735371a351a62132a0213061a575a3a2735371))).map Grid.toRows)
private def box27686_24_gram1967_run32 : Option (Grid 12) := box27686_24_gram1967_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1967_run32_eq : (box27686_24_gram1967_run0.bind (run row27686Orientation.signs 32 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a098409740213032a761a587a375a381a380a3a273914370a284715371a351a051705150314031a62132a0213084a743a732a761a587a375a381a3a2735371a451a351a05154315031a62132a0213043a732a761a575a3a2735371a351a0515031a62132a0213032a761a575a3a2735371a351a62132a0213061a575a3a2735371)) = box27686_24_gram1967_run32 := by decide +kernel

private def box27686_24_gram1967_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1967_run32.bind (run row27686Orientation.signs 32 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a098409740213032a761a587a375a381a380a3a273914370a284715371a351a051705150314031a62132a0213084a743a732a761a587a375a381a3a2735371a451))).map Grid.toRows)
private def box27686_24_gram1967_run64 : Option (Grid 12) := box27686_24_gram1967_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1967_run64_eq : (box27686_24_gram1967_run32.bind (run row27686Orientation.signs 32 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a098409740213032a761a587a375a381a380a3a273914370a284715371a351a051705150314031a62132a0213084a743a732a761a587a375a381a3a2735371a451)) = box27686_24_gram1967_run64 := by decide +kernel

private def box27686_24_gram1967_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1967_run64.bind (run row27686Orientation.signs 23 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a0))).map Grid.toRows)
private def box27686_24_gram1967_run96 : Option (Grid 12) := box27686_24_gram1967_run96Rows.map Grid.ofRows
private theorem box27686_24_gram1967_run96_eq : (box27686_24_gram1967_run64.bind (run row27686Orientation.signs 23 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a0)) = box27686_24_gram1967_run96 := by decide +kernel

private theorem box27686_24_gram1967_run : box27686_24_gram1966_left.bind (run row27686Orientation.signs 119 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a098409740213032a761a587a375a381a380a3a273914370a284715371a351a051705150314031a62132a0213084a743a732a761a587a375a381a3a2735371a451a351a05154315031a62132a0213043a732a761a575a3a2735371a351a0515031a62132a0213032a761a575a3a2735371a351a62132a0213061a575a3a2735371a351a62132a0213032a761a575a3a2735371a35132a032a775a3a2735371a35132a075a3a2735371a351a051503132a075a3a2735371a35132a032a775a3a273) = box27686_24_gram1967_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a098409740213032a761a587a375a381a380a3a273914370a284715371a351a051705150314031a62132a0213084a743a732a761a587a375a381a3a2735371a451a351a05154315031a62132a0213043a732a761a575a3a2735371a351a0515031a62132a0213032a761a575a3a2735371a351a62132a0213061a575a3a2735371a351a62132a0213032a761a575a3a2735371a35132a032a775a3a2735371a35132a075a3a2735371a351a051503132a075a3a2735371a35132a032a775a3a273 box27686_24_gram1967_run0_eq (run_from_eq row27686Orientation.signs 32 55 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a098409740213032a761a587a375a381a380a3a273914370a284715371a351a051705150314031a62132a0213084a743a732a761a587a375a381a3a2735371a451a351a05154315031a62132a0213043a732a761a575a3a2735371a351a0515031a62132a0213032a761a575a3a2735371a351a62132a0213061a575a3a2735371 box27686_24_gram1967_run32_eq (run_from_eq row27686Orientation.signs 32 23 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a098409740213032a761a587a375a381a380a3a273914370a284715371a351a051705150314031a62132a0213084a743a732a761a587a375a381a3a2735371a451 box27686_24_gram1967_run64_eq (box27686_24_gram1967_run96_eq)))

private def box27686_24_gram1967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1967_run96 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1967_left : Option (Grid 12) := box27686_24_gram1967_leftRows.map Grid.ofRows
private theorem box27686_24_gram1967_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1967_run96 0 0 1 7 (-83406183512807) false = box27686_24_gram1967_left := by decide +kernel

private def box27686_24_gram1967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1967_run96 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1967_right : Option (Grid 12) := box27686_24_gram1967_rightRows.map Grid.ofRows
private theorem box27686_24_gram1967_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1967_run96 0 0 1 7 (-83406183512807) true = box27686_24_gram1967_right := by decide +kernel

private def box27686_24_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1967_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_24_gram1968_run0 : Option (Grid 12) := box27686_24_gram1968_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1968_run0_eq : (box27686_24_gram1967_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_24_gram1968_run0 := by decide +kernel

private theorem box27686_24_gram1968_run : box27686_24_gram1967_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_24_gram1968_run0 :=
  box27686_24_gram1968_run0_eq

def box27686_24_gram1968 : Tree 12 := .close 2 0xa1757531
private theorem box27686_24_gram1968_checked : box27686_24_gram1968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1967_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1968_run (by decide +kernel)

private def box27686_24_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1967_right.bind (run row27686Orientation.signs 32 0x409898b690a380a380a2967184718261a351a0515031403186217621a94098409740213086b996b843a732a798b661a5967587a375a381a390a380a3a273827395439143847154715371a451a351a0517051543150314031a6218621762132a0a94098409740213086b943a732a798b6957661a587a375a381a380a3a273827395439671a47184715371a351a0517051703150314031a6218621762132a0984097402130))).map Grid.toRows)
private def box27686_24_gram1969_run0 : Option (Grid 12) := box27686_24_gram1969_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1969_run0_eq : (box27686_24_gram1967_right.bind (run row27686Orientation.signs 32 0x409898b690a380a380a2967184718261a351a0515031403186217621a94098409740213086b996b843a732a798b661a5967587a375a381a390a380a3a273827395439143847154715371a451a351a0517051543150314031a6218621762132a0a94098409740213086b943a732a798b6957661a587a375a381a380a3a273827395439671a47184715371a351a0517051703150314031a6218621762132a0984097402130)) = box27686_24_gram1969_run0 := by decide +kernel

private def box27686_24_gram1969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1969_run0.bind (run row27686Orientation.signs 32 0x409898b690a380a380a2967184718261a351a0515031403186217621a94098409740213086b996b843a732a798b661a5967587a375a381a390a380a3a273827395439143847154715371a451a351a0517051543150314031a6218621762132a0a9409840))).map Grid.toRows)
private def box27686_24_gram1969_run32 : Option (Grid 12) := box27686_24_gram1969_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1969_run32_eq : (box27686_24_gram1969_run0.bind (run row27686Orientation.signs 32 0x409898b690a380a380a2967184718261a351a0515031403186217621a94098409740213086b996b843a732a798b661a5967587a375a381a390a380a3a273827395439143847154715371a451a351a0517051543150314031a6218621762132a0a9409840)) = box27686_24_gram1969_run32 := by decide +kernel

private def box27686_24_gram1969_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1969_run32.bind (run row27686Orientation.signs 18 0x409898b690a380a380a2967184718261a351a0515031403186217621a940984097402130))).map Grid.toRows)
private def box27686_24_gram1969_run64 : Option (Grid 12) := box27686_24_gram1969_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1969_run64_eq : (box27686_24_gram1969_run32.bind (run row27686Orientation.signs 18 0x409898b690a380a380a2967184718261a351a0515031403186217621a940984097402130)) = box27686_24_gram1969_run64 := by decide +kernel

private theorem box27686_24_gram1969_run : box27686_24_gram1967_right.bind (run row27686Orientation.signs 82 0x409898b690a380a380a2967184718261a351a0515031403186217621a94098409740213086b996b843a732a798b661a5967587a375a381a390a380a3a273827395439143847154715371a451a351a0517051543150314031a6218621762132a0a94098409740213086b943a732a798b6957661a587a375a381a380a3a273827395439671a47184715371a351a0517051703150314031a6218621762132a0984097402130) = box27686_24_gram1969_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x409898b690a380a380a2967184718261a351a0515031403186217621a94098409740213086b996b843a732a798b661a5967587a375a381a390a380a3a273827395439143847154715371a451a351a0517051543150314031a6218621762132a0a94098409740213086b943a732a798b6957661a587a375a381a380a3a273827395439671a47184715371a351a0517051703150314031a6218621762132a0984097402130 box27686_24_gram1969_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x409898b690a380a380a2967184718261a351a0515031403186217621a94098409740213086b996b843a732a798b661a5967587a375a381a390a380a3a273827395439143847154715371a451a351a0517051543150314031a6218621762132a0a9409840 box27686_24_gram1969_run32_eq (box27686_24_gram1969_run64_eq))

def box27686_24_gram1969 : Tree 12 := .close 82 0x409898b690a380a380a2967184718261a351a0515031403186217621a94098409740213086b996b843a732a798b661a5967587a375a381a390a380a3a273827395439143847154715371a451a351a0517051543150314031a6218621762132a0a94098409740213086b943a732a798b6957661a587a375a381a380a3a273827395439671a47184715371a351a0517051703150314031a6218621762132a0984097402130
private theorem box27686_24_gram1969_checked : box27686_24_gram1969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1967_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1969_run (by decide +kernel)

def box27686_24_gram1967 : Tree 12 := .split 119 0x86b943a732a761a587a375a381a380a3a273827370a2967184715371a451a351a051705154315031a621762132a098409740213032a761a587a375a381a380a3a273914370a284715371a351a051705150314031a62132a0213084a743a732a761a587a375a381a3a2735371a451a351a05154315031a62132a0213043a732a761a575a3a2735371a351a0515031a62132a0213032a761a575a3a2735371a351a62132a0213061a575a3a2735371a351a62132a0213032a761a575a3a2735371a35132a032a775a3a2735371a35132a075a3a2735371a351a051503132a075a3a2735371a35132a032a775a3a273 1 7 (-83406183512807) box27686_24_gram1968 box27686_24_gram1969
private theorem box27686_24_gram1967_checked : box27686_24_gram1967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1966_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1967_run box27686_24_gram1967_left_eq box27686_24_gram1967_right_eq box27686_24_gram1968_checked box27686_24_gram1969_checked

private def box27686_24_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1966_right.bind (run row27686Orientation.signs 4 0x73a55371a3517531))).map Grid.toRows)
private def box27686_24_gram1970_run0 : Option (Grid 12) := box27686_24_gram1970_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1970_run0_eq : (box27686_24_gram1966_right.bind (run row27686Orientation.signs 4 0x73a55371a3517531)) = box27686_24_gram1970_run0 := by decide +kernel

private theorem box27686_24_gram1970_run : box27686_24_gram1966_right.bind (run row27686Orientation.signs 4 0x73a55371a3517531) = box27686_24_gram1970_run0 :=
  box27686_24_gram1970_run0_eq

def box27686_24_gram1970 : Tree 12 := .close 4 0x73a55371a3517531
private theorem box27686_24_gram1970_checked : box27686_24_gram1970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1966_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1970_run (by decide +kernel)

def box27686_24_gram1966 : Tree 12 := .split 35 0x75a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a3a35180a1a4715371a051 3 7 (78370006716073) box27686_24_gram1967 box27686_24_gram1970
private theorem box27686_24_gram1966_checked : box27686_24_gram1966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1965_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1966_run box27686_24_gram1966_left_eq box27686_24_gram1966_right_eq box27686_24_gram1967_checked box27686_24_gram1970_checked

private def box27686_24_gram1971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1965_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram1971_run0 : Option (Grid 12) := box27686_24_gram1971_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1971_run0_eq : (box27686_24_gram1965_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram1971_run0 := by decide +kernel

private theorem box27686_24_gram1971_run : box27686_24_gram1965_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram1971_run0 :=
  box27686_24_gram1971_run0_eq

def box27686_24_gram1971 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram1971_checked : box27686_24_gram1971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1965_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1971_run (by decide +kernel)

def box27686_24_gram1965 : Tree 12 := .split 3 0x507370519741 1 10 (179276215486236) box27686_24_gram1966 box27686_24_gram1971
private theorem box27686_24_gram1965_checked : box27686_24_gram1965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1963_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1965_run box27686_24_gram1965_left_eq box27686_24_gram1965_right_eq box27686_24_gram1966_checked box27686_24_gram1971_checked

def box27686_24_gram1963 : Tree 12 := .split 6 0x75a35341547143a775a39173 1 7 (-94769787918477) box27686_24_gram1964 box27686_24_gram1965
private theorem box27686_24_gram1963_checked : box27686_24_gram1963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1962_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1963_run box27686_24_gram1963_left_eq box27686_24_gram1963_right_eq box27686_24_gram1964_checked box27686_24_gram1965_checked

private def box27686_24_gram1972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1962_right.bind (run row27686Orientation.signs 3 0xa17575a37531))).map Grid.toRows)
private def box27686_24_gram1972_run0 : Option (Grid 12) := box27686_24_gram1972_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1972_run0_eq : (box27686_24_gram1962_right.bind (run row27686Orientation.signs 3 0xa17575a37531)) = box27686_24_gram1972_run0 := by decide +kernel

private theorem box27686_24_gram1972_run : box27686_24_gram1962_right.bind (run row27686Orientation.signs 3 0xa17575a37531) = box27686_24_gram1972_run0 :=
  box27686_24_gram1972_run0_eq

def box27686_24_gram1972 : Tree 12 := .close 3 0xa17575a37531
private theorem box27686_24_gram1972_checked : box27686_24_gram1972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1962_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1972_run (by decide +kernel)

def box27686_24_gram1962 : Tree 12 := .split 2 0x75a1a351 3 7 (90191445375991) box27686_24_gram1963 box27686_24_gram1972
theorem box27686_24_gram1962_checked : box27686_24_gram1962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1916_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1962_run box27686_24_gram1962_left_eq box27686_24_gram1962_right_eq box27686_24_gram1963_checked box27686_24_gram1972_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
