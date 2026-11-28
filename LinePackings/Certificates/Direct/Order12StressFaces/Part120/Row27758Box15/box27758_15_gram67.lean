module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

/-! # Gram checks for row 27758 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_15_gram67_run : box27758_15_gram43_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram43_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram43_right

private def box27758_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram43_right 0 0 1 9 (95917200064975) false).map Grid.toRows)
private def box27758_15_gram67_left : Option (Grid 12) := box27758_15_gram67_leftRows.map Grid.ofRows
private theorem box27758_15_gram67_left_eq : splitChild? row27758Orientation.signs box27758_15_gram43_right 0 0 1 9 (95917200064975) false = box27758_15_gram67_left := by decide +kernel

private def box27758_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram43_right 0 0 1 9 (95917200064975) true).map Grid.toRows)
private def box27758_15_gram67_right : Option (Grid 12) := box27758_15_gram67_rightRows.map Grid.ofRows
private theorem box27758_15_gram67_right_eq : splitChild? row27758Orientation.signs box27758_15_gram43_right 0 0 1 9 (95917200064975) true = box27758_15_gram67_right := by decide +kernel

private def box27758_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram67_left.bind (run row27758Orientation.signs 13 0xa154a49595406093905353419540439150919153534140314391))).map Grid.toRows)
private def box27758_15_gram68_run0 : Option (Grid 12) := box27758_15_gram68_run0Rows.map Grid.ofRows
private theorem box27758_15_gram68_run0_eq : (box27758_15_gram67_left.bind (run row27758Orientation.signs 13 0xa154a49595406093905353419540439150919153534140314391)) = box27758_15_gram68_run0 := by decide +kernel

private theorem box27758_15_gram68_run : box27758_15_gram67_left.bind (run row27758Orientation.signs 13 0xa154a49595406093905353419540439150919153534140314391) = box27758_15_gram68_run0 :=
  box27758_15_gram68_run0_eq

private def box27758_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram68_run0 0 0 4 6 (-55747005335961) false).map Grid.toRows)
private def box27758_15_gram68_left : Option (Grid 12) := box27758_15_gram68_leftRows.map Grid.ofRows
private theorem box27758_15_gram68_left_eq : splitChild? row27758Orientation.signs box27758_15_gram68_run0 0 0 4 6 (-55747005335961) false = box27758_15_gram68_left := by decide +kernel

private def box27758_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram68_run0 0 0 4 6 (-55747005335961) true).map Grid.toRows)
private def box27758_15_gram68_right : Option (Grid 12) := box27758_15_gram68_rightRows.map Grid.ofRows
private theorem box27758_15_gram68_right_eq : splitChild? row27758Orientation.signs box27758_15_gram68_run0 0 0 4 6 (-55747005335961) true = box27758_15_gram68_right := by decide +kernel

private def box27758_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram68_left.bind (run row27758Orientation.signs 12 0xa051a154a450a051a154a450a051a154a450a0646094a051))).map Grid.toRows)
private def box27758_15_gram69_run0 : Option (Grid 12) := box27758_15_gram69_run0Rows.map Grid.ofRows
private theorem box27758_15_gram69_run0_eq : (box27758_15_gram68_left.bind (run row27758Orientation.signs 12 0xa051a154a450a051a154a450a051a154a450a0646094a051)) = box27758_15_gram69_run0 := by decide +kernel

private theorem box27758_15_gram69_run : box27758_15_gram68_left.bind (run row27758Orientation.signs 12 0xa051a154a450a051a154a450a051a154a450a0646094a051) = box27758_15_gram69_run0 :=
  box27758_15_gram69_run0_eq

private def box27758_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram69_run0 0 0 1 9 (79148198379504) false).map Grid.toRows)
private def box27758_15_gram69_left : Option (Grid 12) := box27758_15_gram69_leftRows.map Grid.ofRows
private theorem box27758_15_gram69_left_eq : splitChild? row27758Orientation.signs box27758_15_gram69_run0 0 0 1 9 (79148198379504) false = box27758_15_gram69_left := by decide +kernel

private def box27758_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram69_run0 0 0 1 9 (79148198379504) true).map Grid.toRows)
private def box27758_15_gram69_right : Option (Grid 12) := box27758_15_gram69_rightRows.map Grid.ofRows
private theorem box27758_15_gram69_right_eq : splitChild? row27758Orientation.signs box27758_15_gram69_run0 0 0 1 9 (79148198379504) true = box27758_15_gram69_right := by decide +kernel

private def box27758_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram69_left.bind (run row27758Orientation.signs 21 0x40a5a085a084a06485938093905353414031a450a89686946094a064849343918091509140919531a950))).map Grid.toRows)
private def box27758_15_gram70_run0 : Option (Grid 12) := box27758_15_gram70_run0Rows.map Grid.ofRows
private theorem box27758_15_gram70_run0_eq : (box27758_15_gram69_left.bind (run row27758Orientation.signs 21 0x40a5a085a084a06485938093905353414031a450a89686946094a064849343918091509140919531a950)) = box27758_15_gram70_run0 := by decide +kernel

private theorem box27758_15_gram70_run : box27758_15_gram69_left.bind (run row27758Orientation.signs 21 0x40a5a085a084a06485938093905353414031a450a89686946094a064849343918091509140919531a950) = box27758_15_gram70_run0 :=
  box27758_15_gram70_run0_eq

def box27758_15_gram70 : Tree 12 := .close 21 0x40a5a085a084a06485938093905353414031a450a89686946094a064849343918091509140919531a950
private theorem box27758_15_gram70_checked : box27758_15_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram70_run (by decide +kernel)

private def box27758_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram69_right.bind (run row27758Orientation.signs 22 0xa051a154a450a06480916094b58490538491a0518541534140319540a154705481937591439150919741a450))).map Grid.toRows)
private def box27758_15_gram71_run0 : Option (Grid 12) := box27758_15_gram71_run0Rows.map Grid.ofRows
private theorem box27758_15_gram71_run0_eq : (box27758_15_gram69_right.bind (run row27758Orientation.signs 22 0xa051a154a450a06480916094b58490538491a0518541534140319540a154705481937591439150919741a450)) = box27758_15_gram71_run0 := by decide +kernel

private theorem box27758_15_gram71_run : box27758_15_gram69_right.bind (run row27758Orientation.signs 22 0xa051a154a450a06480916094b58490538491a0518541534140319540a154705481937591439150919741a450) = box27758_15_gram71_run0 :=
  box27758_15_gram71_run0_eq

private def box27758_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram71_run0 0 0 4 6 (-66743566215495) false).map Grid.toRows)
private def box27758_15_gram71_left : Option (Grid 12) := box27758_15_gram71_leftRows.map Grid.ofRows
private theorem box27758_15_gram71_left_eq : splitChild? row27758Orientation.signs box27758_15_gram71_run0 0 0 4 6 (-66743566215495) false = box27758_15_gram71_left := by decide +kernel

private def box27758_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram71_run0 0 0 4 6 (-66743566215495) true).map Grid.toRows)
private def box27758_15_gram71_right : Option (Grid 12) := box27758_15_gram71_rightRows.map Grid.ofRows
private theorem box27758_15_gram71_right_eq : splitChild? row27758Orientation.signs box27758_15_gram71_run0 0 0 4 6 (-66743566215495) true = box27758_15_gram71_right := by decide +kernel

private def box27758_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram71_left.bind (run row27758Orientation.signs 23 0x85bab593b981b971a841a450b398b1a57194a1849764b164a164a064a154b971a4507620b1a561946094a064b183))).map Grid.toRows)
private def box27758_15_gram72_run0 : Option (Grid 12) := box27758_15_gram72_run0Rows.map Grid.ofRows
private theorem box27758_15_gram72_run0_eq : (box27758_15_gram71_left.bind (run row27758Orientation.signs 23 0x85bab593b981b971a841a450b398b1a57194a1849764b164a164a064a154b971a4507620b1a561946094a064b183)) = box27758_15_gram72_run0 := by decide +kernel

private theorem box27758_15_gram72_run : box27758_15_gram71_left.bind (run row27758Orientation.signs 23 0x85bab593b981b971a841a450b398b1a57194a1849764b164a164a064a154b971a4507620b1a561946094a064b183) = box27758_15_gram72_run0 :=
  box27758_15_gram72_run0_eq

def box27758_15_gram72 : Tree 12 := .close 23 0x85bab593b981b971a841a450b398b1a57194a1849764b164a164a064a154b971a4507620b1a561946094a064b183
private theorem box27758_15_gram72_checked : box27758_15_gram72.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram72_run (by decide +kernel)

private def box27758_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram71_right.bind (run row27758Orientation.signs 21 0x41a5a185a184a841a45085baa896a184a084a064a154a950a450a098a89686946094a964a064a950a450))).map Grid.toRows)
private def box27758_15_gram73_run0 : Option (Grid 12) := box27758_15_gram73_run0Rows.map Grid.ofRows
private theorem box27758_15_gram73_run0_eq : (box27758_15_gram71_right.bind (run row27758Orientation.signs 21 0x41a5a185a184a841a45085baa896a184a084a064a154a950a450a098a89686946094a964a064a950a450)) = box27758_15_gram73_run0 := by decide +kernel

private theorem box27758_15_gram73_run : box27758_15_gram71_right.bind (run row27758Orientation.signs 21 0x41a5a185a184a841a45085baa896a184a084a064a154a950a450a098a89686946094a964a064a950a450) = box27758_15_gram73_run0 :=
  box27758_15_gram73_run0_eq

def box27758_15_gram73 : Tree 12 := .close 21 0x41a5a185a184a841a45085baa896a184a084a064a154a950a450a098a89686946094a964a064a950a450
private theorem box27758_15_gram73_checked : box27758_15_gram73.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram73_run (by decide +kernel)

def box27758_15_gram71 : Tree 12 := .split 22 0xa051a154a450a06480916094b58490538491a0518541534140319540a154705481937591439150919741a450 4 6 (-66743566215495) box27758_15_gram72 box27758_15_gram73
private theorem box27758_15_gram71_checked : box27758_15_gram71.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram71_run box27758_15_gram71_left_eq box27758_15_gram71_right_eq box27758_15_gram72_checked box27758_15_gram73_checked

def box27758_15_gram69 : Tree 12 := .split 12 0xa051a154a450a051a154a450a051a154a450a0646094a051 1 9 (79148198379504) box27758_15_gram70 box27758_15_gram71
private theorem box27758_15_gram69_checked : box27758_15_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram69_run box27758_15_gram69_left_eq box27758_15_gram69_right_eq box27758_15_gram70_checked box27758_15_gram71_checked

private def box27758_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram68_right.bind (run row27758Orientation.signs 16 0x9253521021303250521021303250521021303250521052a66540213060943264))).map Grid.toRows)
private def box27758_15_gram74_run0 : Option (Grid 12) := box27758_15_gram74_run0Rows.map Grid.ofRows
private theorem box27758_15_gram74_run0_eq : (box27758_15_gram68_right.bind (run row27758Orientation.signs 16 0x9253521021303250521021303250521021303250521052a66540213060943264)) = box27758_15_gram74_run0 := by decide +kernel

private theorem box27758_15_gram74_run : box27758_15_gram68_right.bind (run row27758Orientation.signs 16 0x9253521021303250521021303250521021303250521052a66540213060943264) = box27758_15_gram74_run0 :=
  box27758_15_gram74_run0_eq

private def box27758_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram74_run0 0 0 1 9 (79148198379504) false).map Grid.toRows)
private def box27758_15_gram74_left : Option (Grid 12) := box27758_15_gram74_leftRows.map Grid.ofRows
private theorem box27758_15_gram74_left_eq : splitChild? row27758Orientation.signs box27758_15_gram74_run0 0 0 1 9 (79148198379504) false = box27758_15_gram74_left := by decide +kernel

private def box27758_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram74_run0 0 0 1 9 (79148198379504) true).map Grid.toRows)
private def box27758_15_gram74_right : Option (Grid 12) := box27758_15_gram74_rightRows.map Grid.ofRows
private theorem box27758_15_gram74_right_eq : splitChild? row27758Orientation.signs box27758_15_gram74_run0 0 0 1 9 (79148198379504) true = box27758_15_gram74_right := by decide +kernel

private def box27758_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram74_left.bind (run row27758Orientation.signs 32 0x80548593958380535091845153414031954085baa896869484939153439153414031b580a9509540b584859384938093b07391539053a0524391529180915091a05153414031213052a66594739481947094925391535391439152915091974195313250))).map Grid.toRows)
private def box27758_15_gram75_run0 : Option (Grid 12) := box27758_15_gram75_run0Rows.map Grid.ofRows
private theorem box27758_15_gram75_run0_eq : (box27758_15_gram74_left.bind (run row27758Orientation.signs 32 0x80548593958380535091845153414031954085baa896869484939153439153414031b580a9509540b584859384938093b07391539053a0524391529180915091a05153414031213052a66594739481947094925391535391439152915091974195313250)) = box27758_15_gram75_run0 := by decide +kernel

private def box27758_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram75_run0.bind (run row27758Orientation.signs 18 0x80548593958380535091845153414031954085baa896869484939153439153414031b580))).map Grid.toRows)
private def box27758_15_gram75_run32 : Option (Grid 12) := box27758_15_gram75_run32Rows.map Grid.ofRows
private theorem box27758_15_gram75_run32_eq : (box27758_15_gram75_run0.bind (run row27758Orientation.signs 18 0x80548593958380535091845153414031954085baa896869484939153439153414031b580)) = box27758_15_gram75_run32 := by decide +kernel

private theorem box27758_15_gram75_run : box27758_15_gram74_left.bind (run row27758Orientation.signs 50 0x80548593958380535091845153414031954085baa896869484939153439153414031b580a9509540b584859384938093b07391539053a0524391529180915091a05153414031213052a66594739481947094925391535391439152915091974195313250) = box27758_15_gram75_run32 :=
  run_from_eq row27758Orientation.signs 32 18 0x80548593958380535091845153414031954085baa896869484939153439153414031b580a9509540b584859384938093b07391539053a0524391529180915091a05153414031213052a66594739481947094925391535391439152915091974195313250 box27758_15_gram75_run0_eq (box27758_15_gram75_run32_eq)

def box27758_15_gram75 : Tree 12 := .close 50 0x80548593958380535091845153414031954085baa896869484939153439153414031b580a9509540b584859384938093b07391539053a0524391529180915091a05153414031213052a66594739481947094925391535391439152915091974195313250
private theorem box27758_15_gram75_checked : box27758_15_gram75.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram75_run (by decide +kernel)

private def box27758_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram74_right.bind (run row27758Orientation.signs 12 0x954065938491534140313250823052108193439180915091))).map Grid.toRows)
private def box27758_15_gram76_run0 : Option (Grid 12) := box27758_15_gram76_run0Rows.map Grid.ofRows
private theorem box27758_15_gram76_run0_eq : (box27758_15_gram74_right.bind (run row27758Orientation.signs 12 0x954065938491534140313250823052108193439180915091)) = box27758_15_gram76_run0 := by decide +kernel

private theorem box27758_15_gram76_run : box27758_15_gram74_right.bind (run row27758Orientation.signs 12 0x954065938491534140313250823052108193439180915091) = box27758_15_gram76_run0 :=
  box27758_15_gram76_run0_eq

private def box27758_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram76_run0 0 0 4 6 (-44750444456427) false).map Grid.toRows)
private def box27758_15_gram76_left : Option (Grid 12) := box27758_15_gram76_leftRows.map Grid.ofRows
private theorem box27758_15_gram76_left_eq : splitChild? row27758Orientation.signs box27758_15_gram76_run0 0 0 4 6 (-44750444456427) false = box27758_15_gram76_left := by decide +kernel

private def box27758_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram76_run0 0 0 4 6 (-44750444456427) true).map Grid.toRows)
private def box27758_15_gram76_right : Option (Grid 12) := box27758_15_gram76_rightRows.map Grid.ofRows
private theorem box27758_15_gram76_right_eq : splitChild? row27758Orientation.signs box27758_15_gram76_run0 0 0 4 6 (-44750444456427) true = box27758_15_gram76_right := by decide +kernel

private def box27758_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram76_left.bind (run row27758Orientation.signs 9 0xa051a154a450a051a154a450a051a0646094))).map Grid.toRows)
private def box27758_15_gram77_run0 : Option (Grid 12) := box27758_15_gram77_run0Rows.map Grid.ofRows
private theorem box27758_15_gram77_run0_eq : (box27758_15_gram76_left.bind (run row27758Orientation.signs 9 0xa051a154a450a051a154a450a051a0646094)) = box27758_15_gram77_run0 := by decide +kernel

private theorem box27758_15_gram77_run : box27758_15_gram76_left.bind (run row27758Orientation.signs 9 0xa051a154a450a051a154a450a051a0646094) = box27758_15_gram77_run0 :=
  box27758_15_gram77_run0_eq

private def box27758_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram77_run0 0 0 1 9 (87532699222239) false).map Grid.toRows)
private def box27758_15_gram77_left : Option (Grid 12) := box27758_15_gram77_leftRows.map Grid.ofRows
private theorem box27758_15_gram77_left_eq : splitChild? row27758Orientation.signs box27758_15_gram77_run0 0 0 1 9 (87532699222239) false = box27758_15_gram77_left := by decide +kernel

private def box27758_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram77_run0 0 0 1 9 (87532699222239) true).map Grid.toRows)
private def box27758_15_gram77_right : Option (Grid 12) := box27758_15_gram77_rightRows.map Grid.ofRows
private theorem box27758_15_gram77_right_eq : splitChild? row27758Orientation.signs box27758_15_gram77_run0 0 0 1 9 (87532699222239) true = box27758_15_gram77_right := by decide +kernel

private def box27758_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram77_left.bind (run row27758Orientation.signs 23 0x40a5a08585baa098a896a9868694b584a064849180918541a950a89686946094a06481939053509140919541a950))).map Grid.toRows)
private def box27758_15_gram78_run0 : Option (Grid 12) := box27758_15_gram78_run0Rows.map Grid.ofRows
private theorem box27758_15_gram78_run0_eq : (box27758_15_gram77_left.bind (run row27758Orientation.signs 23 0x40a5a08585baa098a896a9868694b584a064849180918541a950a89686946094a06481939053509140919541a950)) = box27758_15_gram78_run0 := by decide +kernel

private theorem box27758_15_gram78_run : box27758_15_gram77_left.bind (run row27758Orientation.signs 23 0x40a5a08585baa098a896a9868694b584a064849180918541a950a89686946094a06481939053509140919541a950) = box27758_15_gram78_run0 :=
  box27758_15_gram78_run0_eq

def box27758_15_gram78 : Tree 12 := .close 23 0x40a5a08585baa098a896a9868694b584a064849180918541a950a89686946094a06481939053509140919541a950
private theorem box27758_15_gram78_checked : box27758_15_gram78.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram78_run (by decide +kernel)

private def box27758_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram77_right.bind (run row27758Orientation.signs 32 0xa084a0648451a45085baa098a89686a5b584a864a06480918541a950a4509540654085baa89686946094b584a064905385918491a06153414031a95061946094a154819343915091409195419031a450))).map Grid.toRows)
private def box27758_15_gram79_run0 : Option (Grid 12) := box27758_15_gram79_run0Rows.map Grid.ofRows
private theorem box27758_15_gram79_run0_eq : (box27758_15_gram77_right.bind (run row27758Orientation.signs 32 0xa084a0648451a45085baa098a89686a5b584a864a06480918541a950a4509540654085baa89686946094b584a064905385918491a06153414031a95061946094a154819343915091409195419031a450)) = box27758_15_gram79_run0 := by decide +kernel

private def box27758_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram79_run0.bind (run row27758Orientation.signs 8 0xa084a0648451a45085baa098a89686a5))).map Grid.toRows)
private def box27758_15_gram79_run32 : Option (Grid 12) := box27758_15_gram79_run32Rows.map Grid.ofRows
private theorem box27758_15_gram79_run32_eq : (box27758_15_gram79_run0.bind (run row27758Orientation.signs 8 0xa084a0648451a45085baa098a89686a5)) = box27758_15_gram79_run32 := by decide +kernel

private theorem box27758_15_gram79_run : box27758_15_gram77_right.bind (run row27758Orientation.signs 40 0xa084a0648451a45085baa098a89686a5b584a864a06480918541a950a4509540654085baa89686946094b584a064905385918491a06153414031a95061946094a154819343915091409195419031a450) = box27758_15_gram79_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0xa084a0648451a45085baa098a89686a5b584a864a06480918541a950a4509540654085baa89686946094b584a064905385918491a06153414031a95061946094a154819343915091409195419031a450 box27758_15_gram79_run0_eq (box27758_15_gram79_run32_eq)

def box27758_15_gram79 : Tree 12 := .close 40 0xa084a0648451a45085baa098a89686a5b584a864a06480918541a950a4509540654085baa89686946094b584a064905385918491a06153414031a95061946094a154819343915091409195419031a450
private theorem box27758_15_gram79_checked : box27758_15_gram79.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram79_run (by decide +kernel)

def box27758_15_gram77 : Tree 12 := .split 9 0xa051a154a450a051a154a450a051a0646094 1 9 (87532699222239) box27758_15_gram78 box27758_15_gram79
private theorem box27758_15_gram77_checked : box27758_15_gram77.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram77_run box27758_15_gram77_left_eq box27758_15_gram77_right_eq box27758_15_gram78_checked box27758_15_gram79_checked

private def box27758_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram76_right.bind (run row27758Orientation.signs 32 0x41a5a1822130a2968296a486218492644281a821a9503250a29682964296218492649253a0524281a0615231a950213052a68296a1656593a052a261a061925032502150654052106398619852a64296a16586946594619460942130))).map Grid.toRows)
private def box27758_15_gram80_run0 : Option (Grid 12) := box27758_15_gram80_run0Rows.map Grid.ofRows
private theorem box27758_15_gram80_run0_eq : (box27758_15_gram76_right.bind (run row27758Orientation.signs 32 0x41a5a1822130a2968296a486218492644281a821a9503250a29682964296218492649253a0524281a0615231a950213052a68296a1656593a052a261a061925032502150654052106398619852a64296a16586946594619460942130)) = box27758_15_gram80_run0 := by decide +kernel

private def box27758_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram80_run0.bind (run row27758Orientation.signs 14 0x41a5a1822130a2968296a486218492644281a821a9503250a2968296))).map Grid.toRows)
private def box27758_15_gram80_run32 : Option (Grid 12) := box27758_15_gram80_run32Rows.map Grid.ofRows
private theorem box27758_15_gram80_run32_eq : (box27758_15_gram80_run0.bind (run row27758Orientation.signs 14 0x41a5a1822130a2968296a486218492644281a821a9503250a2968296)) = box27758_15_gram80_run32 := by decide +kernel

private theorem box27758_15_gram80_run : box27758_15_gram76_right.bind (run row27758Orientation.signs 46 0x41a5a1822130a2968296a486218492644281a821a9503250a29682964296218492649253a0524281a0615231a950213052a68296a1656593a052a261a061925032502150654052106398619852a64296a16586946594619460942130) = box27758_15_gram80_run32 :=
  run_from_eq row27758Orientation.signs 32 14 0x41a5a1822130a2968296a486218492644281a821a9503250a29682964296218492649253a0524281a0615231a950213052a68296a1656593a052a261a061925032502150654052106398619852a64296a16586946594619460942130 box27758_15_gram80_run0_eq (box27758_15_gram80_run32_eq)

def box27758_15_gram80 : Tree 12 := .close 46 0x41a5a1822130a2968296a486218492644281a821a9503250a29682964296218492649253a0524281a0615231a950213052a68296a1656593a052a261a061925032502150654052106398619852a64296a16586946594619460942130
private theorem box27758_15_gram80_checked : box27758_15_gram80.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram80_run (by decide +kernel)

def box27758_15_gram76 : Tree 12 := .split 12 0x954065938491534140313250823052108193439180915091 4 6 (-44750444456427) box27758_15_gram77 box27758_15_gram80
private theorem box27758_15_gram76_checked : box27758_15_gram76.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram76_run box27758_15_gram76_left_eq box27758_15_gram76_right_eq box27758_15_gram77_checked box27758_15_gram80_checked

def box27758_15_gram74 : Tree 12 := .split 16 0x9253521021303250521021303250521021303250521052a66540213060943264 1 9 (79148198379504) box27758_15_gram75 box27758_15_gram76
private theorem box27758_15_gram74_checked : box27758_15_gram74.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram74_run box27758_15_gram74_left_eq box27758_15_gram74_right_eq box27758_15_gram75_checked box27758_15_gram76_checked

def box27758_15_gram68 : Tree 12 := .split 13 0xa154a49595406093905353419540439150919153534140314391 4 6 (-55747005335961) box27758_15_gram69 box27758_15_gram74
private theorem box27758_15_gram68_checked : box27758_15_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram68_run box27758_15_gram68_left_eq box27758_15_gram68_right_eq box27758_15_gram69_checked box27758_15_gram74_checked

private def box27758_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram67_right.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_15_gram81_run0 : Option (Grid 12) := box27758_15_gram81_run0Rows.map Grid.ofRows
private theorem box27758_15_gram81_run0_eq : (box27758_15_gram67_right.bind (run row27758Orientation.signs 1 0x6194)) = box27758_15_gram81_run0 := by decide +kernel

private theorem box27758_15_gram81_run : box27758_15_gram67_right.bind (run row27758Orientation.signs 1 0x6194) = box27758_15_gram81_run0 :=
  box27758_15_gram81_run0_eq

private def box27758_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram81_run0 0 0 4 6 (-55747005335961) false).map Grid.toRows)
private def box27758_15_gram81_left : Option (Grid 12) := box27758_15_gram81_leftRows.map Grid.ofRows
private theorem box27758_15_gram81_left_eq : splitChild? row27758Orientation.signs box27758_15_gram81_run0 0 0 4 6 (-55747005335961) false = box27758_15_gram81_left := by decide +kernel

private def box27758_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram81_run0 0 0 4 6 (-55747005335961) true).map Grid.toRows)
private def box27758_15_gram81_right : Option (Grid 12) := box27758_15_gram81_rightRows.map Grid.ofRows
private theorem box27758_15_gram81_right_eq : splitChild? row27758Orientation.signs box27758_15_gram81_run0 0 0 4 6 (-55747005335961) true = box27758_15_gram81_right := by decide +kernel

private theorem box27758_15_gram82_run : box27758_15_gram81_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram81_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram81_left

private def box27758_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram81_left 0 0 1 9 (114880809662385) false).map Grid.toRows)
private def box27758_15_gram82_left : Option (Grid 12) := box27758_15_gram82_leftRows.map Grid.ofRows
private theorem box27758_15_gram82_left_eq : splitChild? row27758Orientation.signs box27758_15_gram81_left 0 0 1 9 (114880809662385) false = box27758_15_gram82_left := by decide +kernel

private def box27758_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram81_left 0 0 1 9 (114880809662385) true).map Grid.toRows)
private def box27758_15_gram82_right : Option (Grid 12) := box27758_15_gram82_rightRows.map Grid.ofRows
private theorem box27758_15_gram82_right_eq : splitChild? row27758Orientation.signs box27758_15_gram81_left 0 0 1 9 (114880809662385) true = box27758_15_gram82_right := by decide +kernel

private theorem box27758_15_gram83_run : box27758_15_gram82_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram82_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram82_left

private def box27758_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram82_left 0 0 4 6 (-66743566215495) false).map Grid.toRows)
private def box27758_15_gram83_left : Option (Grid 12) := box27758_15_gram83_leftRows.map Grid.ofRows
private theorem box27758_15_gram83_left_eq : splitChild? row27758Orientation.signs box27758_15_gram82_left 0 0 4 6 (-66743566215495) false = box27758_15_gram83_left := by decide +kernel

private def box27758_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram82_left 0 0 4 6 (-66743566215495) true).map Grid.toRows)
private def box27758_15_gram83_right : Option (Grid 12) := box27758_15_gram83_rightRows.map Grid.ofRows
private theorem box27758_15_gram83_right_eq : splitChild? row27758Orientation.signs box27758_15_gram82_left 0 0 4 6 (-66743566215495) true = box27758_15_gram83_right := by decide +kernel

private theorem box27758_15_gram84_run : box27758_15_gram83_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram83_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram83_left

private def box27758_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram83_left 0 0 1 9 (105399004863680) false).map Grid.toRows)
private def box27758_15_gram84_left : Option (Grid 12) := box27758_15_gram84_leftRows.map Grid.ofRows
private theorem box27758_15_gram84_left_eq : splitChild? row27758Orientation.signs box27758_15_gram83_left 0 0 1 9 (105399004863680) false = box27758_15_gram84_left := by decide +kernel

private def box27758_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram83_left 0 0 1 9 (105399004863680) true).map Grid.toRows)
private def box27758_15_gram84_right : Option (Grid 12) := box27758_15_gram84_rightRows.map Grid.ofRows
private theorem box27758_15_gram84_right_eq : splitChild? row27758Orientation.signs box27758_15_gram83_left 0 0 1 9 (105399004863680) true = box27758_15_gram84_right := by decide +kernel

private def box27758_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram84_left.bind (run row27758Orientation.signs 32 0x40a5a085a084a45085ba80915091a061a841a450a165b5846574a0518541954065407620709460949764a164a064a154705490538491534140317620a49561946094705481937591439150914091974195419031))).map Grid.toRows)
private def box27758_15_gram85_run0 : Option (Grid 12) := box27758_15_gram85_run0Rows.map Grid.ofRows
private theorem box27758_15_gram85_run0_eq : (box27758_15_gram84_left.bind (run row27758Orientation.signs 32 0x40a5a085a084a45085ba80915091a061a841a450a165b5846574a0518541954065407620709460949764a164a064a154705490538491534140317620a49561946094705481937591439150914091974195419031)) = box27758_15_gram85_run0 := by decide +kernel

private def box27758_15_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram85_run0.bind (run row27758Orientation.signs 10 0x40a5a085a084a45085ba80915091a061a841a450))).map Grid.toRows)
private def box27758_15_gram85_run32 : Option (Grid 12) := box27758_15_gram85_run32Rows.map Grid.ofRows
private theorem box27758_15_gram85_run32_eq : (box27758_15_gram85_run0.bind (run row27758Orientation.signs 10 0x40a5a085a084a45085ba80915091a061a841a450)) = box27758_15_gram85_run32 := by decide +kernel

private theorem box27758_15_gram85_run : box27758_15_gram84_left.bind (run row27758Orientation.signs 42 0x40a5a085a084a45085ba80915091a061a841a450a165b5846574a0518541954065407620709460949764a164a064a154705490538491534140317620a49561946094705481937591439150914091974195419031) = box27758_15_gram85_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0x40a5a085a084a45085ba80915091a061a841a450a165b5846574a0518541954065407620709460949764a164a064a154705490538491534140317620a49561946094705481937591439150914091974195419031 box27758_15_gram85_run0_eq (box27758_15_gram85_run32_eq)

def box27758_15_gram85 : Tree 12 := .close 42 0x40a5a085a084a45085ba80915091a061a841a450a165b5846574a0518541954065407620709460949764a164a064a154705490538491534140317620a49561946094705481937591439150914091974195419031
private theorem box27758_15_gram85_checked : box27758_15_gram85.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram85_run (by decide +kernel)

private def box27758_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram84_right.bind (run row27758Orientation.signs 32 0xa154a460a160a45040a5a085a0848593a0628091a061a841a450a165a06165406094a164a064a154905353414031a49561946094849381934391509195419031))).map Grid.toRows)
private def box27758_15_gram86_run0 : Option (Grid 12) := box27758_15_gram86_run0Rows.map Grid.ofRows
private theorem box27758_15_gram86_run0_eq : (box27758_15_gram84_right.bind (run row27758Orientation.signs 32 0xa154a460a160a45040a5a085a0848593a0628091a061a841a450a165a06165406094a164a064a154905353414031a49561946094849381934391509195419031)) = box27758_15_gram86_run0 := by decide +kernel

private theorem box27758_15_gram86_run : box27758_15_gram84_right.bind (run row27758Orientation.signs 32 0xa154a460a160a45040a5a085a0848593a0628091a061a841a450a165a06165406094a164a064a154905353414031a49561946094849381934391509195419031) = box27758_15_gram86_run0 :=
  box27758_15_gram86_run0_eq

def box27758_15_gram86 : Tree 12 := .close 32 0xa154a460a160a45040a5a085a0848593a0628091a061a841a450a165a06165406094a164a064a154905353414031a49561946094849381934391509195419031
private theorem box27758_15_gram86_checked : box27758_15_gram86.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram86_run (by decide +kernel)

def box27758_15_gram84 : Tree 12 := .split 0 0x0 1 9 (105399004863680) box27758_15_gram85 box27758_15_gram86
private theorem box27758_15_gram84_checked : box27758_15_gram84.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram84_run box27758_15_gram84_left_eq box27758_15_gram84_right_eq box27758_15_gram85_checked box27758_15_gram86_checked

private theorem box27758_15_gram87_run : box27758_15_gram83_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram83_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram83_right

private def box27758_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram83_right 0 0 1 9 (105399004863680) false).map Grid.toRows)
private def box27758_15_gram87_left : Option (Grid 12) := box27758_15_gram87_leftRows.map Grid.ofRows
private theorem box27758_15_gram87_left_eq : splitChild? row27758Orientation.signs box27758_15_gram83_right 0 0 1 9 (105399004863680) false = box27758_15_gram87_left := by decide +kernel

private def box27758_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram83_right 0 0 1 9 (105399004863680) true).map Grid.toRows)
private def box27758_15_gram87_right : Option (Grid 12) := box27758_15_gram87_rightRows.map Grid.ofRows
private theorem box27758_15_gram87_right_eq : splitChild? row27758Orientation.signs box27758_15_gram83_right 0 0 1 9 (105399004863680) true = box27758_15_gram87_right := by decide +kernel

private def box27758_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram87_left.bind (run row27758Orientation.signs 32 0x86a48694a8648451a45085baa098a896b584a064859380915091a061a950a4509540a1659053a0625091a061654086946094a15490538491509153414031a4956194819343919541))).map Grid.toRows)
private def box27758_15_gram88_run0 : Option (Grid 12) := box27758_15_gram88_run0Rows.map Grid.ofRows
private theorem box27758_15_gram88_run0_eq : (box27758_15_gram87_left.bind (run row27758Orientation.signs 32 0x86a48694a8648451a45085baa098a896b584a064859380915091a061a950a4509540a1659053a0625091a061654086946094a15490538491509153414031a4956194819343919541)) = box27758_15_gram88_run0 := by decide +kernel

private def box27758_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram88_run0.bind (run row27758Orientation.signs 4 0x86a48694a8648451))).map Grid.toRows)
private def box27758_15_gram88_run32 : Option (Grid 12) := box27758_15_gram88_run32Rows.map Grid.ofRows
private theorem box27758_15_gram88_run32_eq : (box27758_15_gram88_run0.bind (run row27758Orientation.signs 4 0x86a48694a8648451)) = box27758_15_gram88_run32 := by decide +kernel

private theorem box27758_15_gram88_run : box27758_15_gram87_left.bind (run row27758Orientation.signs 36 0x86a48694a8648451a45085baa098a896b584a064859380915091a061a950a4509540a1659053a0625091a061654086946094a15490538491509153414031a4956194819343919541) = box27758_15_gram88_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x86a48694a8648451a45085baa098a896b584a064859380915091a061a950a4509540a1659053a0625091a061654086946094a15490538491509153414031a4956194819343919541 box27758_15_gram88_run0_eq (box27758_15_gram88_run32_eq)

def box27758_15_gram88 : Tree 12 := .close 36 0x86a48694a8648451a45085baa098a896b584a064859380915091a061a950a4509540a1659053a0625091a061654086946094a15490538491509153414031a4956194819343919541
private theorem box27758_15_gram88_checked : box27758_15_gram88.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram88_run (by decide +kernel)

private def box27758_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram87_right.bind (run row27758Orientation.signs 27 0x60a5a085a084a064a061a841a450a165609485939053a0628091a06165406094a15453414031a4956194849381934391509195419031))).map Grid.toRows)
private def box27758_15_gram89_run0 : Option (Grid 12) := box27758_15_gram89_run0Rows.map Grid.ofRows
private theorem box27758_15_gram89_run0_eq : (box27758_15_gram87_right.bind (run row27758Orientation.signs 27 0x60a5a085a084a064a061a841a450a165609485939053a0628091a06165406094a15453414031a4956194849381934391509195419031)) = box27758_15_gram89_run0 := by decide +kernel

private theorem box27758_15_gram89_run : box27758_15_gram87_right.bind (run row27758Orientation.signs 27 0x60a5a085a084a064a061a841a450a165609485939053a0628091a06165406094a15453414031a4956194849381934391509195419031) = box27758_15_gram89_run0 :=
  box27758_15_gram89_run0_eq

def box27758_15_gram89 : Tree 12 := .close 27 0x60a5a085a084a064a061a841a450a165609485939053a0628091a06165406094a15453414031a4956194849381934391509195419031
private theorem box27758_15_gram89_checked : box27758_15_gram89.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram89_run (by decide +kernel)

def box27758_15_gram87 : Tree 12 := .split 0 0x0 1 9 (105399004863680) box27758_15_gram88 box27758_15_gram89
private theorem box27758_15_gram87_checked : box27758_15_gram87.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram83_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram87_run box27758_15_gram87_left_eq box27758_15_gram87_right_eq box27758_15_gram88_checked box27758_15_gram89_checked

def box27758_15_gram83 : Tree 12 := .split 0 0x0 4 6 (-66743566215495) box27758_15_gram84 box27758_15_gram87
private theorem box27758_15_gram83_checked : box27758_15_gram83.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram83_run box27758_15_gram83_left_eq box27758_15_gram83_right_eq box27758_15_gram84_checked box27758_15_gram87_checked

private def box27758_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram82_right.bind (run row27758Orientation.signs 2 0x43915091))).map Grid.toRows)
private def box27758_15_gram90_run0 : Option (Grid 12) := box27758_15_gram90_run0Rows.map Grid.ofRows
private theorem box27758_15_gram90_run0_eq : (box27758_15_gram82_right.bind (run row27758Orientation.signs 2 0x43915091)) = box27758_15_gram90_run0 := by decide +kernel

private theorem box27758_15_gram90_run : box27758_15_gram82_right.bind (run row27758Orientation.signs 2 0x43915091) = box27758_15_gram90_run0 :=
  box27758_15_gram90_run0_eq

private def box27758_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram90_run0 0 0 4 6 (-66743566215495) false).map Grid.toRows)
private def box27758_15_gram90_left : Option (Grid 12) := box27758_15_gram90_leftRows.map Grid.ofRows
private theorem box27758_15_gram90_left_eq : splitChild? row27758Orientation.signs box27758_15_gram90_run0 0 0 4 6 (-66743566215495) false = box27758_15_gram90_left := by decide +kernel

private def box27758_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram90_run0 0 0 4 6 (-66743566215495) true).map Grid.toRows)
private def box27758_15_gram90_right : Option (Grid 12) := box27758_15_gram90_rightRows.map Grid.ofRows
private theorem box27758_15_gram90_right_eq : splitChild? row27758Orientation.signs box27758_15_gram90_run0 0 0 4 6 (-66743566215495) true = box27758_15_gram90_right := by decide +kernel

private theorem box27758_15_gram91_run : box27758_15_gram90_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram90_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram90_left

private def box27758_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram90_left 0 0 1 9 (124362614461090) false).map Grid.toRows)
private def box27758_15_gram91_left : Option (Grid 12) := box27758_15_gram91_leftRows.map Grid.ofRows
private theorem box27758_15_gram91_left_eq : splitChild? row27758Orientation.signs box27758_15_gram90_left 0 0 1 9 (124362614461090) false = box27758_15_gram91_left := by decide +kernel

private def box27758_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram90_left 0 0 1 9 (124362614461090) true).map Grid.toRows)
private def box27758_15_gram91_right : Option (Grid 12) := box27758_15_gram91_rightRows.map Grid.ofRows
private theorem box27758_15_gram91_right_eq : splitChild? row27758Orientation.signs box27758_15_gram90_left 0 0 1 9 (124362614461090) true = box27758_15_gram91_right := by decide +kernel

private def box27758_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram91_left.bind (run row27758Orientation.signs 27 0x50a660a5a085a084a061a841a4506540a165a06280915091a06165406094a1548593905353414031a495619484938193439150919541))).map Grid.toRows)
private def box27758_15_gram92_run0 : Option (Grid 12) := box27758_15_gram92_run0Rows.map Grid.ofRows
private theorem box27758_15_gram92_run0_eq : (box27758_15_gram91_left.bind (run row27758Orientation.signs 27 0x50a660a5a085a084a061a841a4506540a165a06280915091a06165406094a1548593905353414031a495619484938193439150919541)) = box27758_15_gram92_run0 := by decide +kernel

private theorem box27758_15_gram92_run : box27758_15_gram91_left.bind (run row27758Orientation.signs 27 0x50a660a5a085a084a061a841a4506540a165a06280915091a06165406094a1548593905353414031a495619484938193439150919541) = box27758_15_gram92_run0 :=
  box27758_15_gram92_run0_eq

def box27758_15_gram92 : Tree 12 := .close 27 0x50a660a5a085a084a061a841a4506540a165a06280915091a06165406094a1548593905353414031a495619484938193439150919541
private theorem box27758_15_gram92_checked : box27758_15_gram92.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram92_run (by decide +kernel)

private def box27758_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram91_right.bind (run row27758Orientation.signs 25 0x50a660a5a085a084a061a841a450a165a062a0616540a16560948091854165414031a4956194849381934391509195419031))).map Grid.toRows)
private def box27758_15_gram93_run0 : Option (Grid 12) := box27758_15_gram93_run0Rows.map Grid.ofRows
private theorem box27758_15_gram93_run0_eq : (box27758_15_gram91_right.bind (run row27758Orientation.signs 25 0x50a660a5a085a084a061a841a450a165a062a0616540a16560948091854165414031a4956194849381934391509195419031)) = box27758_15_gram93_run0 := by decide +kernel

private theorem box27758_15_gram93_run : box27758_15_gram91_right.bind (run row27758Orientation.signs 25 0x50a660a5a085a084a061a841a450a165a062a0616540a16560948091854165414031a4956194849381934391509195419031) = box27758_15_gram93_run0 :=
  box27758_15_gram93_run0_eq

def box27758_15_gram93 : Tree 12 := .close 25 0x50a660a5a085a084a061a841a450a165a062a0616540a16560948091854165414031a4956194849381934391509195419031
private theorem box27758_15_gram93_checked : box27758_15_gram93.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram91_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram93_run (by decide +kernel)

def box27758_15_gram91 : Tree 12 := .split 0 0x0 1 9 (124362614461090) box27758_15_gram92 box27758_15_gram93
private theorem box27758_15_gram91_checked : box27758_15_gram91.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram90_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram91_run box27758_15_gram91_left_eq box27758_15_gram91_right_eq box27758_15_gram92_checked box27758_15_gram93_checked

private def box27758_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram90_right.bind (run row27758Orientation.signs 12 0xa0616540a165605365406094659353414031439663946194))).map Grid.toRows)
private def box27758_15_gram94_run0 : Option (Grid 12) := box27758_15_gram94_run0Rows.map Grid.ofRows
private theorem box27758_15_gram94_run0_eq : (box27758_15_gram90_right.bind (run row27758Orientation.signs 12 0xa0616540a165605365406094659353414031439663946194)) = box27758_15_gram94_run0 := by decide +kernel

private theorem box27758_15_gram94_run : box27758_15_gram90_right.bind (run row27758Orientation.signs 12 0xa0616540a165605365406094659353414031439663946194) = box27758_15_gram94_run0 :=
  box27758_15_gram94_run0_eq

private def box27758_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram94_run0 0 0 1 9 (124362614461090) false).map Grid.toRows)
private def box27758_15_gram94_left : Option (Grid 12) := box27758_15_gram94_leftRows.map Grid.ofRows
private theorem box27758_15_gram94_left_eq : splitChild? row27758Orientation.signs box27758_15_gram94_run0 0 0 1 9 (124362614461090) false = box27758_15_gram94_left := by decide +kernel

private def box27758_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram94_run0 0 0 1 9 (124362614461090) true).map Grid.toRows)
private def box27758_15_gram94_right : Option (Grid 12) := box27758_15_gram94_rightRows.map Grid.ofRows
private theorem box27758_15_gram94_right_eq : splitChild? row27758Orientation.signs box27758_15_gram94_run0 0 0 1 9 (124362614461090) true = box27758_15_gram94_right := by decide +kernel

private def box27758_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram94_left.bind (run row27758Orientation.signs 29 0x60a5a085a084a062a861a841a450a1656094a06485936593905360538091a061534140316540a495a16586946194849381934391509195419031))).map Grid.toRows)
private def box27758_15_gram95_run0 : Option (Grid 12) := box27758_15_gram95_run0Rows.map Grid.ofRows
private theorem box27758_15_gram95_run0_eq : (box27758_15_gram94_left.bind (run row27758Orientation.signs 29 0x60a5a085a084a062a861a841a450a1656094a06485936593905360538091a061534140316540a495a16586946194849381934391509195419031)) = box27758_15_gram95_run0 := by decide +kernel

private theorem box27758_15_gram95_run : box27758_15_gram94_left.bind (run row27758Orientation.signs 29 0x60a5a085a084a062a861a841a450a1656094a06485936593905360538091a061534140316540a495a16586946194849381934391509195419031) = box27758_15_gram95_run0 :=
  box27758_15_gram95_run0_eq

def box27758_15_gram95 : Tree 12 := .close 29 0x60a5a085a084a062a861a841a450a1656094a06485936593905360538091a061534140316540a495a16586946194849381934391509195419031
private theorem box27758_15_gram95_checked : box27758_15_gram95.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram94_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram95_run (by decide +kernel)

private def box27758_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram94_right.bind (run row27758Orientation.signs 20 0x85a6a89686938593659365415341a9508694639461946184a0648493819360434391509195419031))).map Grid.toRows)
private def box27758_15_gram96_run0 : Option (Grid 12) := box27758_15_gram96_run0Rows.map Grid.ofRows
private theorem box27758_15_gram96_run0_eq : (box27758_15_gram94_right.bind (run row27758Orientation.signs 20 0x85a6a89686938593659365415341a9508694639461946184a0648493819360434391509195419031)) = box27758_15_gram96_run0 := by decide +kernel

private theorem box27758_15_gram96_run : box27758_15_gram94_right.bind (run row27758Orientation.signs 20 0x85a6a89686938593659365415341a9508694639461946184a0648493819360434391509195419031) = box27758_15_gram96_run0 :=
  box27758_15_gram96_run0_eq

def box27758_15_gram96 : Tree 12 := .close 20 0x85a6a89686938593659365415341a9508694639461946184a0648493819360434391509195419031
private theorem box27758_15_gram96_checked : box27758_15_gram96.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram96_run (by decide +kernel)

def box27758_15_gram94 : Tree 12 := .split 12 0xa0616540a165605365406094659353414031439663946194 1 9 (124362614461090) box27758_15_gram95 box27758_15_gram96
private theorem box27758_15_gram94_checked : box27758_15_gram94.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram90_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram94_run box27758_15_gram94_left_eq box27758_15_gram94_right_eq box27758_15_gram95_checked box27758_15_gram96_checked

def box27758_15_gram90 : Tree 12 := .split 2 0x43915091 4 6 (-66743566215495) box27758_15_gram91 box27758_15_gram94
private theorem box27758_15_gram90_checked : box27758_15_gram90.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram82_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram90_run box27758_15_gram90_left_eq box27758_15_gram90_right_eq box27758_15_gram91_checked box27758_15_gram94_checked

def box27758_15_gram82 : Tree 12 := .split 0 0x0 1 9 (114880809662385) box27758_15_gram83 box27758_15_gram90
private theorem box27758_15_gram82_checked : box27758_15_gram82.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram82_run box27758_15_gram82_left_eq box27758_15_gram82_right_eq box27758_15_gram83_checked box27758_15_gram90_checked

private def box27758_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram81_right.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_15_gram97_run0 : Option (Grid 12) := box27758_15_gram97_run0Rows.map Grid.ofRows
private theorem box27758_15_gram97_run0_eq : (box27758_15_gram81_right.bind (run row27758Orientation.signs 1 0x9764)) = box27758_15_gram97_run0 := by decide +kernel

private theorem box27758_15_gram97_run : box27758_15_gram81_right.bind (run row27758Orientation.signs 1 0x9764) = box27758_15_gram97_run0 :=
  box27758_15_gram97_run0_eq

private def box27758_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram97_run0 0 0 1 9 (114880809662385) false).map Grid.toRows)
private def box27758_15_gram97_left : Option (Grid 12) := box27758_15_gram97_leftRows.map Grid.ofRows
private theorem box27758_15_gram97_left_eq : splitChild? row27758Orientation.signs box27758_15_gram97_run0 0 0 1 9 (114880809662385) false = box27758_15_gram97_left := by decide +kernel

private def box27758_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram97_run0 0 0 1 9 (114880809662385) true).map Grid.toRows)
private def box27758_15_gram97_right : Option (Grid 12) := box27758_15_gram97_rightRows.map Grid.ofRows
private theorem box27758_15_gram97_right_eq : splitChild? row27758Orientation.signs box27758_15_gram97_run0 0 0 1 9 (114880809662385) true = box27758_15_gram97_right := by decide +kernel

private def box27758_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram97_left.bind (run row27758Orientation.signs 16 0x954021303250521052a660536540213060946593879153414031819343915091))).map Grid.toRows)
private def box27758_15_gram98_run0 : Option (Grid 12) := box27758_15_gram98_run0Rows.map Grid.ofRows
private theorem box27758_15_gram98_run0_eq : (box27758_15_gram97_left.bind (run row27758Orientation.signs 16 0x954021303250521052a660536540213060946593879153414031819343915091)) = box27758_15_gram98_run0 := by decide +kernel

private theorem box27758_15_gram98_run : box27758_15_gram97_left.bind (run row27758Orientation.signs 16 0x954021303250521052a660536540213060946593879153414031819343915091) = box27758_15_gram98_run0 :=
  box27758_15_gram98_run0_eq

private def box27758_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram98_run0 0 0 4 6 (-44750444456427) false).map Grid.toRows)
private def box27758_15_gram98_left : Option (Grid 12) := box27758_15_gram98_leftRows.map Grid.ofRows
private theorem box27758_15_gram98_left_eq : splitChild? row27758Orientation.signs box27758_15_gram98_run0 0 0 4 6 (-44750444456427) false = box27758_15_gram98_left := by decide +kernel

private def box27758_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram98_run0 0 0 4 6 (-44750444456427) true).map Grid.toRows)
private def box27758_15_gram98_right : Option (Grid 12) := box27758_15_gram98_rightRows.map Grid.ofRows
private theorem box27758_15_gram98_right_eq : splitChild? row27758Orientation.signs box27758_15_gram98_run0 0 0 4 6 (-44750444456427) true = box27758_15_gram98_right := by decide +kernel

private def box27758_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram98_left.bind (run row27758Orientation.signs 5 0xa0616540a16561946094))).map Grid.toRows)
private def box27758_15_gram99_run0 : Option (Grid 12) := box27758_15_gram99_run0Rows.map Grid.ofRows
private theorem box27758_15_gram99_run0_eq : (box27758_15_gram98_left.bind (run row27758Orientation.signs 5 0xa0616540a16561946094)) = box27758_15_gram99_run0 := by decide +kernel

private theorem box27758_15_gram99_run : box27758_15_gram98_left.bind (run row27758Orientation.signs 5 0xa0616540a16561946094) = box27758_15_gram99_run0 :=
  box27758_15_gram99_run0_eq

private def box27758_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram99_run0 0 0 1 9 (105399004863680) false).map Grid.toRows)
private def box27758_15_gram99_left : Option (Grid 12) := box27758_15_gram99_leftRows.map Grid.ofRows
private theorem box27758_15_gram99_left_eq : splitChild? row27758Orientation.signs box27758_15_gram99_run0 0 0 1 9 (105399004863680) false = box27758_15_gram99_left := by decide +kernel

private def box27758_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram99_run0 0 0 1 9 (105399004863680) true).map Grid.toRows)
private def box27758_15_gram99_right : Option (Grid 12) := box27758_15_gram99_rightRows.map Grid.ofRows
private theorem box27758_15_gram99_right_eq : splitChild? row27758Orientation.signs box27758_15_gram99_run0 0 0 1 9 (105399004863680) true = box27758_15_gram99_right := by decide +kernel

private def box27758_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram99_left.bind (run row27758Orientation.signs 32 0x85a0a890a950a098a896a986a065a06480915091a0618541a95095406540a896a16586946094a0646593905384915091a06153414031a9506540a165639461946094a064659381939053539143915091409195419031))).map Grid.toRows)
private def box27758_15_gram100_run0 : Option (Grid 12) := box27758_15_gram100_run0Rows.map Grid.ofRows
private theorem box27758_15_gram100_run0_eq : (box27758_15_gram99_left.bind (run row27758Orientation.signs 32 0x85a0a890a950a098a896a986a065a06480915091a0618541a95095406540a896a16586946094a0646593905384915091a06153414031a9506540a165639461946094a064659381939053539143915091409195419031)) = box27758_15_gram100_run0 := by decide +kernel

private def box27758_15_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram100_run0.bind (run row27758Orientation.signs 11 0x85a0a890a950a098a896a986a065a06480915091a061))).map Grid.toRows)
private def box27758_15_gram100_run32 : Option (Grid 12) := box27758_15_gram100_run32Rows.map Grid.ofRows
private theorem box27758_15_gram100_run32_eq : (box27758_15_gram100_run0.bind (run row27758Orientation.signs 11 0x85a0a890a950a098a896a986a065a06480915091a061)) = box27758_15_gram100_run32 := by decide +kernel

private theorem box27758_15_gram100_run : box27758_15_gram99_left.bind (run row27758Orientation.signs 43 0x85a0a890a950a098a896a986a065a06480915091a0618541a95095406540a896a16586946094a0646593905384915091a06153414031a9506540a165639461946094a064659381939053539143915091409195419031) = box27758_15_gram100_run32 :=
  run_from_eq row27758Orientation.signs 32 11 0x85a0a890a950a098a896a986a065a06480915091a0618541a95095406540a896a16586946094a0646593905384915091a06153414031a9506540a165639461946094a064659381939053539143915091409195419031 box27758_15_gram100_run0_eq (box27758_15_gram100_run32_eq)

def box27758_15_gram100 : Tree 12 := .close 43 0x85a0a890a950a098a896a986a065a06480915091a0618541a95095406540a896a16586946094a0646593905384915091a06153414031a9506540a165639461946094a064659381939053539143915091409195419031
private theorem box27758_15_gram100_checked : box27758_15_gram100.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram100_run (by decide +kernel)

private def box27758_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram99_right.bind (run row27758Orientation.signs 20 0x539885a6a89686948593659384915341a950654063946094a0648193604343915091409195419031))).map Grid.toRows)
private def box27758_15_gram101_run0 : Option (Grid 12) := box27758_15_gram101_run0Rows.map Grid.ofRows
private theorem box27758_15_gram101_run0_eq : (box27758_15_gram99_right.bind (run row27758Orientation.signs 20 0x539885a6a89686948593659384915341a950654063946094a0648193604343915091409195419031)) = box27758_15_gram101_run0 := by decide +kernel

private theorem box27758_15_gram101_run : box27758_15_gram99_right.bind (run row27758Orientation.signs 20 0x539885a6a89686948593659384915341a950654063946094a0648193604343915091409195419031) = box27758_15_gram101_run0 :=
  box27758_15_gram101_run0_eq

def box27758_15_gram101 : Tree 12 := .close 20 0x539885a6a89686948593659384915341a950654063946094a0648193604343915091409195419031
private theorem box27758_15_gram101_checked : box27758_15_gram101.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram101_run (by decide +kernel)

def box27758_15_gram99 : Tree 12 := .split 5 0xa0616540a16561946094 1 9 (105399004863680) box27758_15_gram100 box27758_15_gram101
private theorem box27758_15_gram99_checked : box27758_15_gram99.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram99_run box27758_15_gram99_left_eq box27758_15_gram99_right_eq box27758_15_gram100_checked box27758_15_gram101_checked

private def box27758_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram98_right.bind (run row27758Orientation.signs 32 0x80a5a085a865a064859360538091a481a861a82195406540213085a68296a165a065869460946184218492646593849390534281a871a261a061534150414031216032506540213052a6439682964296a1658694639461946094618492649253325065405210))).map Grid.toRows)
private def box27758_15_gram102_run0 : Option (Grid 12) := box27758_15_gram102_run0Rows.map Grid.ofRows
private theorem box27758_15_gram102_run0_eq : (box27758_15_gram98_right.bind (run row27758Orientation.signs 32 0x80a5a085a865a064859360538091a481a861a82195406540213085a68296a165a065869460946184218492646593849390534281a871a261a061534150414031216032506540213052a6439682964296a1658694639461946094618492649253325065405210)) = box27758_15_gram102_run0 := by decide +kernel

private def box27758_15_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram102_run0.bind (run row27758Orientation.signs 19 0x80a5a085a865a064859360538091a481a861a82195406540213085a68296a165a06586946094))).map Grid.toRows)
private def box27758_15_gram102_run32 : Option (Grid 12) := box27758_15_gram102_run32Rows.map Grid.ofRows
private theorem box27758_15_gram102_run32_eq : (box27758_15_gram102_run0.bind (run row27758Orientation.signs 19 0x80a5a085a865a064859360538091a481a861a82195406540213085a68296a165a06586946094)) = box27758_15_gram102_run32 := by decide +kernel

private theorem box27758_15_gram102_run : box27758_15_gram98_right.bind (run row27758Orientation.signs 51 0x80a5a085a865a064859360538091a481a861a82195406540213085a68296a165a065869460946184218492646593849390534281a871a261a061534150414031216032506540213052a6439682964296a1658694639461946094618492649253325065405210) = box27758_15_gram102_run32 :=
  run_from_eq row27758Orientation.signs 32 19 0x80a5a085a865a064859360538091a481a861a82195406540213085a68296a165a065869460946184218492646593849390534281a871a261a061534150414031216032506540213052a6439682964296a1658694639461946094618492649253325065405210 box27758_15_gram102_run0_eq (box27758_15_gram102_run32_eq)

def box27758_15_gram102 : Tree 12 := .close 51 0x80a5a085a865a064859360538091a481a861a82195406540213085a68296a165a065869460946184218492646593849390534281a871a261a061534150414031216032506540213052a6439682964296a1658694639461946094618492649253325065405210
private theorem box27758_15_gram102_checked : box27758_15_gram102.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram102_run (by decide +kernel)

def box27758_15_gram98 : Tree 12 := .split 16 0x954021303250521052a660536540213060946593879153414031819343915091 4 6 (-44750444456427) box27758_15_gram99 box27758_15_gram102
private theorem box27758_15_gram98_checked : box27758_15_gram98.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram98_run box27758_15_gram98_left_eq box27758_15_gram98_right_eq box27758_15_gram99_checked box27758_15_gram102_checked

private def box27758_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram97_right.bind (run row27758Orientation.signs 32 0x80a5a085a865a064a05485938091a481a861a841a4509540654085a6a096a986a895a495a165a065869485936593849390536053a0615341504140319540654061984396a165869463946094618465938493905365436043534150414031439663946194819343915091))).map Grid.toRows)
private def box27758_15_gram103_run0 : Option (Grid 12) := box27758_15_gram103_run0Rows.map Grid.ofRows
private theorem box27758_15_gram103_run0_eq : (box27758_15_gram97_right.bind (run row27758Orientation.signs 32 0x80a5a085a865a064a05485938091a481a861a841a4509540654085a6a096a986a895a495a165a065869485936593849390536053a0615341504140319540654061984396a165869463946094618465938493905365436043534150414031439663946194819343915091)) = box27758_15_gram103_run0 := by decide +kernel

private def box27758_15_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram103_run0.bind (run row27758Orientation.signs 21 0x80a5a085a865a064a05485938091a481a861a841a4509540654085a6a096a986a895a495a165a0658694))).map Grid.toRows)
private def box27758_15_gram103_run32 : Option (Grid 12) := box27758_15_gram103_run32Rows.map Grid.ofRows
private theorem box27758_15_gram103_run32_eq : (box27758_15_gram103_run0.bind (run row27758Orientation.signs 21 0x80a5a085a865a064a05485938091a481a861a841a4509540654085a6a096a986a895a495a165a0658694)) = box27758_15_gram103_run32 := by decide +kernel

private theorem box27758_15_gram103_run : box27758_15_gram97_right.bind (run row27758Orientation.signs 53 0x80a5a085a865a064a05485938091a481a861a841a4509540654085a6a096a986a895a495a165a065869485936593849390536053a0615341504140319540654061984396a165869463946094618465938493905365436043534150414031439663946194819343915091) = box27758_15_gram103_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0x80a5a085a865a064a05485938091a481a861a841a4509540654085a6a096a986a895a495a165a065869485936593849390536053a0615341504140319540654061984396a165869463946094618465938493905365436043534150414031439663946194819343915091 box27758_15_gram103_run0_eq (box27758_15_gram103_run32_eq)

def box27758_15_gram103 : Tree 12 := .close 53 0x80a5a085a865a064a05485938091a481a861a841a4509540654085a6a096a986a895a495a165a065869485936593849390536053a0615341504140319540654061984396a165869463946094618465938493905365436043534150414031439663946194819343915091
private theorem box27758_15_gram103_checked : box27758_15_gram103.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram103_run (by decide +kernel)

def box27758_15_gram97 : Tree 12 := .split 1 0x9764 1 9 (114880809662385) box27758_15_gram98 box27758_15_gram103
private theorem box27758_15_gram97_checked : box27758_15_gram97.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram97_run box27758_15_gram97_left_eq box27758_15_gram97_right_eq box27758_15_gram98_checked box27758_15_gram103_checked

def box27758_15_gram81 : Tree 12 := .split 1 0x6194 4 6 (-55747005335961) box27758_15_gram82 box27758_15_gram97
private theorem box27758_15_gram81_checked : box27758_15_gram81.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram81_run box27758_15_gram81_left_eq box27758_15_gram81_right_eq box27758_15_gram82_checked box27758_15_gram97_checked

def box27758_15_gram67 : Tree 12 := .split 0 0x0 1 9 (95917200064975) box27758_15_gram68 box27758_15_gram81
theorem box27758_15_gram67_checked : box27758_15_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram67_run box27758_15_gram67_left_eq box27758_15_gram67_right_eq box27758_15_gram68_checked box27758_15_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
