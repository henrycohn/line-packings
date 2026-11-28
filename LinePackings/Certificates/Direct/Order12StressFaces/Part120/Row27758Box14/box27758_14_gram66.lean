module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

/-! # Gram checks for row 27758 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram65_left.bind (run row27758Orientation.signs 10 0xa154a49595409153905353414031954043915091))).map Grid.toRows)
private def box27758_14_gram66_run0 : Option (Grid 12) := box27758_14_gram66_run0Rows.map Grid.ofRows
private theorem box27758_14_gram66_run0_eq : (box27758_14_gram65_left.bind (run row27758Orientation.signs 10 0xa154a49595409153905353414031954043915091)) = box27758_14_gram66_run0 := by decide +kernel

private theorem box27758_14_gram66_run : box27758_14_gram65_left.bind (run row27758Orientation.signs 10 0xa154a49595409153905353414031954043915091) = box27758_14_gram66_run0 :=
  box27758_14_gram66_run0_eq

private def box27758_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram66_run0 0 0 4 6 (-54794006694653) false).map Grid.toRows)
private def box27758_14_gram66_left : Option (Grid 12) := box27758_14_gram66_leftRows.map Grid.ofRows
private theorem box27758_14_gram66_left_eq : splitChild? row27758Orientation.signs box27758_14_gram66_run0 0 0 4 6 (-54794006694653) false = box27758_14_gram66_left := by decide +kernel

private def box27758_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram66_run0 0 0 4 6 (-54794006694653) true).map Grid.toRows)
private def box27758_14_gram66_right : Option (Grid 12) := box27758_14_gram66_rightRows.map Grid.ofRows
private theorem box27758_14_gram66_right_eq : splitChild? row27758Orientation.signs box27758_14_gram66_run0 0 0 4 6 (-54794006694653) true = box27758_14_gram66_right := by decide +kernel

private def box27758_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram66_left.bind (run row27758Orientation.signs 16 0xa154a950a450a051a154a450a051a154a450a051a154a495a950a0646094a051))).map Grid.toRows)
private def box27758_14_gram67_run0 : Option (Grid 12) := box27758_14_gram67_run0Rows.map Grid.ofRows
private theorem box27758_14_gram67_run0_eq : (box27758_14_gram66_left.bind (run row27758Orientation.signs 16 0xa154a950a450a051a154a450a051a154a450a051a154a495a950a0646094a051)) = box27758_14_gram67_run0 := by decide +kernel

private theorem box27758_14_gram67_run : box27758_14_gram66_left.bind (run row27758Orientation.signs 16 0xa154a950a450a051a154a450a051a154a450a051a154a495a950a0646094a051) = box27758_14_gram67_run0 :=
  box27758_14_gram67_run0_eq

private def box27758_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram67_run0 0 0 1 9 (78264244637447) false).map Grid.toRows)
private def box27758_14_gram67_left : Option (Grid 12) := box27758_14_gram67_leftRows.map Grid.ofRows
private theorem box27758_14_gram67_left_eq : splitChild? row27758Orientation.signs box27758_14_gram67_run0 0 0 1 9 (78264244637447) false = box27758_14_gram67_left := by decide +kernel

private def box27758_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram67_run0 0 0 1 9 (78264244637447) true).map Grid.toRows)
private def box27758_14_gram67_right : Option (Grid 12) := box27758_14_gram67_rightRows.map Grid.ofRows
private theorem box27758_14_gram67_right_eq : splitChild? row27758Orientation.signs box27758_14_gram67_run0 0 0 1 9 (78264244637447) true = box27758_14_gram67_right := by decide +kernel

private def box27758_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram67_left.bind (run row27758Orientation.signs 28 0x40a5a085a084a06485938093905353414031a850a450954085baa89686946094b584a06485938493809353914391809150914091a0519531))).map Grid.toRows)
private def box27758_14_gram68_run0 : Option (Grid 12) := box27758_14_gram68_run0Rows.map Grid.ofRows
private theorem box27758_14_gram68_run0_eq : (box27758_14_gram67_left.bind (run row27758Orientation.signs 28 0x40a5a085a084a06485938093905353414031a850a450954085baa89686946094b584a06485938493809353914391809150914091a0519531)) = box27758_14_gram68_run0 := by decide +kernel

private theorem box27758_14_gram68_run : box27758_14_gram67_left.bind (run row27758Orientation.signs 28 0x40a5a085a084a06485938093905353414031a850a450954085baa89686946094b584a06485938493809353914391809150914091a0519531) = box27758_14_gram68_run0 :=
  box27758_14_gram68_run0_eq

def box27758_14_gram68 : Tree 12 := .close 28 0x40a5a085a084a06485938093905353414031a850a450954085baa89686946094b584a06485938493809353914391809150914091a0519531
private theorem box27758_14_gram68_checked : box27758_14_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram68_run (by decide +kernel)

private def box27758_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram67_right.bind (run row27758Orientation.signs 19 0xa0648091a05195406094b584a1547054905375918491854153414031a4508193439150919741))).map Grid.toRows)
private def box27758_14_gram69_run0 : Option (Grid 12) := box27758_14_gram69_run0Rows.map Grid.ofRows
private theorem box27758_14_gram69_run0_eq : (box27758_14_gram67_right.bind (run row27758Orientation.signs 19 0xa0648091a05195406094b584a1547054905375918491854153414031a4508193439150919741)) = box27758_14_gram69_run0 := by decide +kernel

private theorem box27758_14_gram69_run : box27758_14_gram67_right.bind (run row27758Orientation.signs 19 0xa0648091a05195406094b584a1547054905375918491854153414031a4508193439150919741) = box27758_14_gram69_run0 :=
  box27758_14_gram69_run0_eq

private def box27758_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram69_run0 0 0 4 6 (-65832250626643) false).map Grid.toRows)
private def box27758_14_gram69_left : Option (Grid 12) := box27758_14_gram69_leftRows.map Grid.ofRows
private theorem box27758_14_gram69_left_eq : splitChild? row27758Orientation.signs box27758_14_gram69_run0 0 0 4 6 (-65832250626643) false = box27758_14_gram69_left := by decide +kernel

private def box27758_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram69_run0 0 0 4 6 (-65832250626643) true).map Grid.toRows)
private def box27758_14_gram69_right : Option (Grid 12) := box27758_14_gram69_rightRows.map Grid.ofRows
private theorem box27758_14_gram69_right_eq : splitChild? row27758Orientation.signs box27758_14_gram69_run0 0 0 4 6 (-65832250626643) true = box27758_14_gram69_right := by decide +kernel

private def box27758_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram69_left.bind (run row27758Orientation.signs 21 0x85bab593b981b971a8419741b398b1a57194a1849764b164a164a154b971a450762061946094a064b183))).map Grid.toRows)
private def box27758_14_gram70_run0 : Option (Grid 12) := box27758_14_gram70_run0Rows.map Grid.ofRows
private theorem box27758_14_gram70_run0_eq : (box27758_14_gram69_left.bind (run row27758Orientation.signs 21 0x85bab593b981b971a8419741b398b1a57194a1849764b164a164a154b971a450762061946094a064b183)) = box27758_14_gram70_run0 := by decide +kernel

private theorem box27758_14_gram70_run : box27758_14_gram69_left.bind (run row27758Orientation.signs 21 0x85bab593b981b971a8419741b398b1a57194a1849764b164a164a154b971a450762061946094a064b183) = box27758_14_gram70_run0 :=
  box27758_14_gram70_run0_eq

def box27758_14_gram70 : Tree 12 := .close 21 0x85bab593b981b971a8419741b398b1a57194a1849764b164a164a154b971a450762061946094a064b183
private theorem box27758_14_gram70_checked : box27758_14_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram70_run (by decide +kernel)

private def box27758_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram69_right.bind (run row27758Orientation.signs 18 0x41a5a185a184a45085baa896a085a084a064a950a45085baa098a89686946094a064a950))).map Grid.toRows)
private def box27758_14_gram71_run0 : Option (Grid 12) := box27758_14_gram71_run0Rows.map Grid.ofRows
private theorem box27758_14_gram71_run0_eq : (box27758_14_gram69_right.bind (run row27758Orientation.signs 18 0x41a5a185a184a45085baa896a085a084a064a950a45085baa098a89686946094a064a950)) = box27758_14_gram71_run0 := by decide +kernel

private theorem box27758_14_gram71_run : box27758_14_gram69_right.bind (run row27758Orientation.signs 18 0x41a5a185a184a45085baa896a085a084a064a950a45085baa098a89686946094a064a950) = box27758_14_gram71_run0 :=
  box27758_14_gram71_run0_eq

def box27758_14_gram71 : Tree 12 := .close 18 0x41a5a185a184a45085baa896a085a084a064a950a45085baa098a89686946094a064a950
private theorem box27758_14_gram71_checked : box27758_14_gram71.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram71_run (by decide +kernel)

def box27758_14_gram69 : Tree 12 := .split 19 0xa0648091a05195406094b584a1547054905375918491854153414031a4508193439150919741 4 6 (-65832250626643) box27758_14_gram70 box27758_14_gram71
private theorem box27758_14_gram69_checked : box27758_14_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram69_run box27758_14_gram69_left_eq box27758_14_gram69_right_eq box27758_14_gram70_checked box27758_14_gram71_checked

def box27758_14_gram67 : Tree 12 := .split 16 0xa154a950a450a051a154a450a051a154a450a051a154a495a950a0646094a051 1 9 (78264244637447) box27758_14_gram68 box27758_14_gram69
private theorem box27758_14_gram67_checked : box27758_14_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram67_run box27758_14_gram67_left_eq box27758_14_gram67_right_eq box27758_14_gram68_checked box27758_14_gram69_checked

private def box27758_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram66_right.bind (run row27758Orientation.signs 14 0x9253521021303250521021303250521052a665402130609497643264))).map Grid.toRows)
private def box27758_14_gram72_run0 : Option (Grid 12) := box27758_14_gram72_run0Rows.map Grid.ofRows
private theorem box27758_14_gram72_run0_eq : (box27758_14_gram66_right.bind (run row27758Orientation.signs 14 0x9253521021303250521021303250521052a665402130609497643264)) = box27758_14_gram72_run0 := by decide +kernel

private theorem box27758_14_gram72_run : box27758_14_gram66_right.bind (run row27758Orientation.signs 14 0x9253521021303250521021303250521052a665402130609497643264) = box27758_14_gram72_run0 :=
  box27758_14_gram72_run0_eq

private def box27758_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram72_run0 0 0 1 9 (78264244637447) false).map Grid.toRows)
private def box27758_14_gram72_left : Option (Grid 12) := box27758_14_gram72_leftRows.map Grid.ofRows
private theorem box27758_14_gram72_left_eq : splitChild? row27758Orientation.signs box27758_14_gram72_run0 0 0 1 9 (78264244637447) false = box27758_14_gram72_left := by decide +kernel

private def box27758_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram72_run0 0 0 1 9 (78264244637447) true).map Grid.toRows)
private def box27758_14_gram72_right : Option (Grid 12) := box27758_14_gram72_rightRows.map Grid.ofRows
private theorem box27758_14_gram72_right_eq : splitChild? row27758Orientation.signs box27758_14_gram72_run0 0 0 1 9 (78264244637447) true = box27758_14_gram72_right := by decide +kernel

private def box27758_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram72_left.bind (run row27758Orientation.signs 32 0x85baa896869485935341b580a9509540b584859384938093b0739053a0524391529180915091a05153414031213052a6659473947094925391535391439152915091974195313250))).map Grid.toRows)
private def box27758_14_gram73_run0 : Option (Grid 12) := box27758_14_gram73_run0Rows.map Grid.ofRows
private theorem box27758_14_gram73_run0_eq : (box27758_14_gram72_left.bind (run row27758Orientation.signs 32 0x85baa896869485935341b580a9509540b584859384938093b0739053a0524391529180915091a05153414031213052a6659473947094925391535391439152915091974195313250)) = box27758_14_gram73_run0 := by decide +kernel

private def box27758_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram73_run0.bind (run row27758Orientation.signs 4 0x85baa89686948593))).map Grid.toRows)
private def box27758_14_gram73_run32 : Option (Grid 12) := box27758_14_gram73_run32Rows.map Grid.ofRows
private theorem box27758_14_gram73_run32_eq : (box27758_14_gram73_run0.bind (run row27758Orientation.signs 4 0x85baa89686948593)) = box27758_14_gram73_run32 := by decide +kernel

private theorem box27758_14_gram73_run : box27758_14_gram72_left.bind (run row27758Orientation.signs 36 0x85baa896869485935341b580a9509540b584859384938093b0739053a0524391529180915091a05153414031213052a6659473947094925391535391439152915091974195313250) = box27758_14_gram73_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x85baa896869485935341b580a9509540b584859384938093b0739053a0524391529180915091a05153414031213052a6659473947094925391535391439152915091974195313250 box27758_14_gram73_run0_eq (box27758_14_gram73_run32_eq)

def box27758_14_gram73 : Tree 12 := .close 36 0x85baa896869485935341b580a9509540b584859384938093b0739053a0524391529180915091a05153414031213052a6659473947094925391535391439152915091974195313250
private theorem box27758_14_gram73_checked : box27758_14_gram73.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram72_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram73_run (by decide +kernel)

private def box27758_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram72_right.bind (run row27758Orientation.signs 32 0xb398b9713250521042968264b1839253b18242812130b398429682644281b9713250521052a66594826495402130b58465936093b1839053849185415341403132508230869461948193439180915091))).map Grid.toRows)
private def box27758_14_gram74_run0 : Option (Grid 12) := box27758_14_gram74_run0Rows.map Grid.ofRows
private theorem box27758_14_gram74_run0_eq : (box27758_14_gram72_right.bind (run row27758Orientation.signs 32 0xb398b9713250521042968264b1839253b18242812130b398429682644281b9713250521052a66594826495402130b58465936093b1839053849185415341403132508230869461948193439180915091)) = box27758_14_gram74_run0 := by decide +kernel

private def box27758_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram74_run0.bind (run row27758Orientation.signs 8 0xb398b9713250521042968264b1839253))).map Grid.toRows)
private def box27758_14_gram74_run32 : Option (Grid 12) := box27758_14_gram74_run32Rows.map Grid.ofRows
private theorem box27758_14_gram74_run32_eq : (box27758_14_gram74_run0.bind (run row27758Orientation.signs 8 0xb398b9713250521042968264b1839253)) = box27758_14_gram74_run32 := by decide +kernel

private theorem box27758_14_gram74_run : box27758_14_gram72_right.bind (run row27758Orientation.signs 40 0xb398b9713250521042968264b1839253b18242812130b398429682644281b9713250521052a66594826495402130b58465936093b1839053849185415341403132508230869461948193439180915091) = box27758_14_gram74_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0xb398b9713250521042968264b1839253b18242812130b398429682644281b9713250521052a66594826495402130b58465936093b1839053849185415341403132508230869461948193439180915091 box27758_14_gram74_run0_eq (box27758_14_gram74_run32_eq)

private def box27758_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram74_run32 0 0 4 6 (-43755762762664) false).map Grid.toRows)
private def box27758_14_gram74_left : Option (Grid 12) := box27758_14_gram74_leftRows.map Grid.ofRows
private theorem box27758_14_gram74_left_eq : splitChild? row27758Orientation.signs box27758_14_gram74_run32 0 0 4 6 (-43755762762664) false = box27758_14_gram74_left := by decide +kernel

private def box27758_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram74_run32 0 0 4 6 (-43755762762664) true).map Grid.toRows)
private def box27758_14_gram74_right : Option (Grid 12) := box27758_14_gram74_rightRows.map Grid.ofRows
private theorem box27758_14_gram74_right_eq : splitChild? row27758Orientation.signs box27758_14_gram74_run32 0 0 4 6 (-43755762762664) true = box27758_14_gram74_right := by decide +kernel

private def box27758_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram74_left.bind (run row27758Orientation.signs 9 0xa051a154a450a051a154a450a051a0646094))).map Grid.toRows)
private def box27758_14_gram75_run0 : Option (Grid 12) := box27758_14_gram75_run0Rows.map Grid.ofRows
private theorem box27758_14_gram75_run0_eq : (box27758_14_gram74_left.bind (run row27758Orientation.signs 9 0xa051a154a450a051a154a450a051a0646094)) = box27758_14_gram75_run0 := by decide +kernel

private theorem box27758_14_gram75_run : box27758_14_gram74_left.bind (run row27758Orientation.signs 9 0xa051a154a450a051a154a450a051a0646094) = box27758_14_gram75_run0 :=
  box27758_14_gram75_run0_eq

private def box27758_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram75_run0 0 0 1 9 (86701299932039) false).map Grid.toRows)
private def box27758_14_gram75_left : Option (Grid 12) := box27758_14_gram75_leftRows.map Grid.ofRows
private theorem box27758_14_gram75_left_eq : splitChild? row27758Orientation.signs box27758_14_gram75_run0 0 0 1 9 (86701299932039) false = box27758_14_gram75_left := by decide +kernel

private def box27758_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram75_run0 0 0 1 9 (86701299932039) true).map Grid.toRows)
private def box27758_14_gram75_right : Option (Grid 12) := box27758_14_gram75_rightRows.map Grid.ofRows
private theorem box27758_14_gram75_right_eq : splitChild? row27758Orientation.signs box27758_14_gram75_run0 0 0 1 9 (86701299932039) true = box27758_14_gram75_right := by decide +kernel

private def box27758_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram75_left.bind (run row27758Orientation.signs 25 0x86a4a8648451a45085baa098a896a9868694b584a06484918091a0518541a950a450a8966094a0648193509140919541a950))).map Grid.toRows)
private def box27758_14_gram76_run0 : Option (Grid 12) := box27758_14_gram76_run0Rows.map Grid.ofRows
private theorem box27758_14_gram76_run0_eq : (box27758_14_gram75_left.bind (run row27758Orientation.signs 25 0x86a4a8648451a45085baa098a896a9868694b584a06484918091a0518541a950a450a8966094a0648193509140919541a950)) = box27758_14_gram76_run0 := by decide +kernel

private theorem box27758_14_gram76_run : box27758_14_gram75_left.bind (run row27758Orientation.signs 25 0x86a4a8648451a45085baa098a896a9868694b584a06484918091a0518541a950a450a8966094a0648193509140919541a950) = box27758_14_gram76_run0 :=
  box27758_14_gram76_run0_eq

def box27758_14_gram76 : Tree 12 := .close 25 0x86a4a8648451a45085baa098a896a9868694b584a06484918091a0518541a950a450a8966094a0648193509140919541a950
private theorem box27758_14_gram76_checked : box27758_14_gram76.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram75_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram76_run (by decide +kernel)

private def box27758_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram75_right.bind (run row27758Orientation.signs 21 0x40a5a08585baa098a896a9868694b584a064849180914031a950a896609481934391509195419031a950))).map Grid.toRows)
private def box27758_14_gram77_run0 : Option (Grid 12) := box27758_14_gram77_run0Rows.map Grid.ofRows
private theorem box27758_14_gram77_run0_eq : (box27758_14_gram75_right.bind (run row27758Orientation.signs 21 0x40a5a08585baa098a896a9868694b584a064849180914031a950a896609481934391509195419031a950)) = box27758_14_gram77_run0 := by decide +kernel

private theorem box27758_14_gram77_run : box27758_14_gram75_right.bind (run row27758Orientation.signs 21 0x40a5a08585baa098a896a9868694b584a064849180914031a950a896609481934391509195419031a950) = box27758_14_gram77_run0 :=
  box27758_14_gram77_run0_eq

def box27758_14_gram77 : Tree 12 := .close 21 0x40a5a08585baa098a896a9868694b584a064849180914031a950a896609481934391509195419031a950
private theorem box27758_14_gram77_checked : box27758_14_gram77.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram77_run (by decide +kernel)

def box27758_14_gram75 : Tree 12 := .split 9 0xa051a154a450a051a154a450a051a0646094 1 9 (86701299932039) box27758_14_gram76 box27758_14_gram77
private theorem box27758_14_gram75_checked : box27758_14_gram75.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram75_run box27758_14_gram75_left_eq box27758_14_gram75_right_eq box27758_14_gram76_checked box27758_14_gram77_checked

private def box27758_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram74_right.bind (run row27758Orientation.signs 32 0xa283a263a2538253a382a852a3523250a32085ba52a852a6a296829686a5a285a864926442815231a821a950a450213085baa896a29682964296218492649253a052b5324281a261a0615231a95032502130b398b28752a682964296a1652184926465939253a05287914281b971a261a06132502150654052106398619852a682964296b1a5a1658694659461946094618497649264b183925342812130))).map Grid.toRows)
private def box27758_14_gram78_run0 : Option (Grid 12) := box27758_14_gram78_run0Rows.map Grid.ofRows
private theorem box27758_14_gram78_run0_eq : (box27758_14_gram74_right.bind (run row27758Orientation.signs 32 0xa283a263a2538253a382a852a3523250a32085ba52a852a6a296829686a5a285a864926442815231a821a950a450213085baa896a29682964296218492649253a052b5324281a261a0615231a95032502130b398b28752a682964296a1652184926465939253a05287914281b971a261a06132502150654052106398619852a682964296b1a5a1658694659461946094618497649264b183925342812130)) = box27758_14_gram78_run0 := by decide +kernel

private def box27758_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram78_run0.bind (run row27758Orientation.signs 32 0xa283a263a2538253a382a852a3523250a32085ba52a852a6a296829686a5a285a864926442815231a821a950a450213085baa896a29682964296218492649253a052b5324281a261a0615231a95032502130b398b28752a682964296a165))).map Grid.toRows)
private def box27758_14_gram78_run32 : Option (Grid 12) := box27758_14_gram78_run32Rows.map Grid.ofRows
private theorem box27758_14_gram78_run32_eq : (box27758_14_gram78_run0.bind (run row27758Orientation.signs 32 0xa283a263a2538253a382a852a3523250a32085ba52a852a6a296829686a5a285a864926442815231a821a950a450213085baa896a29682964296218492649253a052b5324281a261a0615231a95032502130b398b28752a682964296a165)) = box27758_14_gram78_run32 := by decide +kernel

private def box27758_14_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram78_run32.bind (run row27758Orientation.signs 15 0xa283a263a2538253a382a852a3523250a32085ba52a852a6a296829686a5))).map Grid.toRows)
private def box27758_14_gram78_run64 : Option (Grid 12) := box27758_14_gram78_run64Rows.map Grid.ofRows
private theorem box27758_14_gram78_run64_eq : (box27758_14_gram78_run32.bind (run row27758Orientation.signs 15 0xa283a263a2538253a382a852a3523250a32085ba52a852a6a296829686a5)) = box27758_14_gram78_run64 := by decide +kernel

private theorem box27758_14_gram78_run : box27758_14_gram74_right.bind (run row27758Orientation.signs 79 0xa283a263a2538253a382a852a3523250a32085ba52a852a6a296829686a5a285a864926442815231a821a950a450213085baa896a29682964296218492649253a052b5324281a261a0615231a95032502130b398b28752a682964296a1652184926465939253a05287914281b971a261a06132502150654052106398619852a682964296b1a5a1658694659461946094618497649264b183925342812130) = box27758_14_gram78_run64 :=
  run_from_eq row27758Orientation.signs 32 47 0xa283a263a2538253a382a852a3523250a32085ba52a852a6a296829686a5a285a864926442815231a821a950a450213085baa896a29682964296218492649253a052b5324281a261a0615231a95032502130b398b28752a682964296a1652184926465939253a05287914281b971a261a06132502150654052106398619852a682964296b1a5a1658694659461946094618497649264b183925342812130 box27758_14_gram78_run0_eq (run_from_eq row27758Orientation.signs 32 15 0xa283a263a2538253a382a852a3523250a32085ba52a852a6a296829686a5a285a864926442815231a821a950a450213085baa896a29682964296218492649253a052b5324281a261a0615231a95032502130b398b28752a682964296a165 box27758_14_gram78_run32_eq (box27758_14_gram78_run64_eq))

def box27758_14_gram78 : Tree 12 := .close 79 0xa283a263a2538253a382a852a3523250a32085ba52a852a6a296829686a5a285a864926442815231a821a950a450213085baa896a29682964296218492649253a052b5324281a261a0615231a95032502130b398b28752a682964296a1652184926465939253a05287914281b971a261a06132502150654052106398619852a682964296b1a5a1658694659461946094618497649264b183925342812130
private theorem box27758_14_gram78_checked : box27758_14_gram78.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram78_run (by decide +kernel)

def box27758_14_gram74 : Tree 12 := .split 40 0xb398b9713250521042968264b1839253b18242812130b398429682644281b9713250521052a66594826495402130b58465936093b1839053849185415341403132508230869461948193439180915091 4 6 (-43755762762664) box27758_14_gram75 box27758_14_gram78
private theorem box27758_14_gram74_checked : box27758_14_gram74.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram74_run box27758_14_gram74_left_eq box27758_14_gram74_right_eq box27758_14_gram75_checked box27758_14_gram78_checked

def box27758_14_gram72 : Tree 12 := .split 14 0x9253521021303250521021303250521052a665402130609497643264 1 9 (78264244637447) box27758_14_gram73 box27758_14_gram74
private theorem box27758_14_gram72_checked : box27758_14_gram72.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram72_run box27758_14_gram72_left_eq box27758_14_gram72_right_eq box27758_14_gram73_checked box27758_14_gram74_checked

def box27758_14_gram66 : Tree 12 := .split 10 0xa154a49595409153905353414031954043915091 4 6 (-54794006694653) box27758_14_gram67 box27758_14_gram72
theorem box27758_14_gram66_checked : box27758_14_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram66_run box27758_14_gram66_left_eq box27758_14_gram66_right_eq box27758_14_gram67_checked box27758_14_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
