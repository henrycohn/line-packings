module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

/-! # Gram checks for row 13172 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram72_left.bind (run row13172Orientation.signs 5 0x84708730a07370434031))).map Grid.toRows)
private def box13172_15_gram73_run0 : Option (Grid 12) := box13172_15_gram73_run0Rows.map Grid.ofRows
private theorem box13172_15_gram73_run0_eq : (box13172_15_gram72_left.bind (run row13172Orientation.signs 5 0x84708730a07370434031)) = box13172_15_gram73_run0 := by decide +kernel

private theorem box13172_15_gram73_run : box13172_15_gram72_left.bind (run row13172Orientation.signs 5 0x84708730a07370434031) = box13172_15_gram73_run0 :=
  box13172_15_gram73_run0_eq

private def box13172_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram73_run0 0 0 3 10 (-99479285667001) false).map Grid.toRows)
private def box13172_15_gram73_left : Option (Grid 12) := box13172_15_gram73_leftRows.map Grid.ofRows
private theorem box13172_15_gram73_left_eq : splitChild? row13172Orientation.signs box13172_15_gram73_run0 0 0 3 10 (-99479285667001) false = box13172_15_gram73_left := by decide +kernel

private def box13172_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram73_run0 0 0 3 10 (-99479285667001) true).map Grid.toRows)
private def box13172_15_gram73_right : Option (Grid 12) := box13172_15_gram73_rightRows.map Grid.ofRows
private theorem box13172_15_gram73_right_eq : splitChild? row13172Orientation.signs box13172_15_gram73_run0 0 0 3 10 (-99479285667001) true = box13172_15_gram73_right := by decide +kernel

private def box13172_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram73_left.bind (run row13172Orientation.signs 19 0xb3a8b0a8a87387a3a8b38740b3a8b3a7a8b3a8738473b7408740b3a8b3a7b0a470a3a873a031))).map Grid.toRows)
private def box13172_15_gram74_run0 : Option (Grid 12) := box13172_15_gram74_run0Rows.map Grid.ofRows
private theorem box13172_15_gram74_run0_eq : (box13172_15_gram73_left.bind (run row13172Orientation.signs 19 0xb3a8b0a8a87387a3a8b38740b3a8b3a7a8b3a8738473b7408740b3a8b3a7b0a470a3a873a031)) = box13172_15_gram74_run0 := by decide +kernel

private theorem box13172_15_gram74_run : box13172_15_gram73_left.bind (run row13172Orientation.signs 19 0xb3a8b0a8a87387a3a8b38740b3a8b3a7a8b3a8738473b7408740b3a8b3a7b0a470a3a873a031) = box13172_15_gram74_run0 :=
  box13172_15_gram74_run0_eq

private def box13172_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram74_run0 0 0 3 4 (78840944725448) false).map Grid.toRows)
private def box13172_15_gram74_left : Option (Grid 12) := box13172_15_gram74_leftRows.map Grid.ofRows
private theorem box13172_15_gram74_left_eq : splitChild? row13172Orientation.signs box13172_15_gram74_run0 0 0 3 4 (78840944725448) false = box13172_15_gram74_left := by decide +kernel

private def box13172_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram74_run0 0 0 3 4 (78840944725448) true).map Grid.toRows)
private def box13172_15_gram74_right : Option (Grid 12) := box13172_15_gram74_rightRows.map Grid.ofRows
private theorem box13172_15_gram74_right_eq : splitChild? row13172Orientation.signs box13172_15_gram74_run0 0 0 3 4 (78840944725448) true = box13172_15_gram74_right := by decide +kernel

private def box13172_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram74_left.bind (run row13172Orientation.signs 4 0xba83a873a3b4b3a4))).map Grid.toRows)
private def box13172_15_gram75_run0 : Option (Grid 12) := box13172_15_gram75_run0Rows.map Grid.ofRows
private theorem box13172_15_gram75_run0_eq : (box13172_15_gram74_left.bind (run row13172Orientation.signs 4 0xba83a873a3b4b3a4)) = box13172_15_gram75_run0 := by decide +kernel

private theorem box13172_15_gram75_run : box13172_15_gram74_left.bind (run row13172Orientation.signs 4 0xba83a873a3b4b3a4) = box13172_15_gram75_run0 :=
  box13172_15_gram75_run0_eq

def box13172_15_gram75 : Tree 12 := .close 4 0xba83a873a3b4b3a4
private theorem box13172_15_gram75_checked : box13172_15_gram75.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram75_run (by decide +kernel)

private def box13172_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram74_right.bind (run row13172Orientation.signs 22 0x54805340507450435480b74053a8b3a7a5745074b0435043b3415480b740b14053a88473b043704350434031))).map Grid.toRows)
private def box13172_15_gram76_run0 : Option (Grid 12) := box13172_15_gram76_run0Rows.map Grid.ofRows
private theorem box13172_15_gram76_run0_eq : (box13172_15_gram74_right.bind (run row13172Orientation.signs 22 0x54805340507450435480b74053a8b3a7a5745074b0435043b3415480b740b14053a88473b043704350434031)) = box13172_15_gram76_run0 := by decide +kernel

private theorem box13172_15_gram76_run : box13172_15_gram74_right.bind (run row13172Orientation.signs 22 0x54805340507450435480b74053a8b3a7a5745074b0435043b3415480b740b14053a88473b043704350434031) = box13172_15_gram76_run0 :=
  box13172_15_gram76_run0_eq

private def box13172_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram76_run0 0 0 3 10 (-104489266211657) false).map Grid.toRows)
private def box13172_15_gram76_left : Option (Grid 12) := box13172_15_gram76_leftRows.map Grid.ofRows
private theorem box13172_15_gram76_left_eq : splitChild? row13172Orientation.signs box13172_15_gram76_run0 0 0 3 10 (-104489266211657) false = box13172_15_gram76_left := by decide +kernel

private def box13172_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram76_run0 0 0 3 10 (-104489266211657) true).map Grid.toRows)
private def box13172_15_gram76_right : Option (Grid 12) := box13172_15_gram76_rightRows.map Grid.ofRows
private theorem box13172_15_gram76_right_eq : splitChild? row13172Orientation.signs box13172_15_gram76_run0 0 0 3 10 (-104489266211657) true = box13172_15_gram76_right := by decide +kernel

private def box13172_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram76_left.bind (run row13172Orientation.signs 7 0x537474bab7a3b3a8b3a7a8b3a873))).map Grid.toRows)
private def box13172_15_gram77_run0 : Option (Grid 12) := box13172_15_gram77_run0Rows.map Grid.ofRows
private theorem box13172_15_gram77_run0_eq : (box13172_15_gram76_left.bind (run row13172Orientation.signs 7 0x537474bab7a3b3a8b3a7a8b3a873)) = box13172_15_gram77_run0 := by decide +kernel

private theorem box13172_15_gram77_run : box13172_15_gram76_left.bind (run row13172Orientation.signs 7 0x537474bab7a3b3a8b3a7a8b3a873) = box13172_15_gram77_run0 :=
  box13172_15_gram77_run0_eq

private def box13172_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram77_run0 0 0 3 4 (83737402002632) false).map Grid.toRows)
private def box13172_15_gram77_left : Option (Grid 12) := box13172_15_gram77_leftRows.map Grid.ofRows
private theorem box13172_15_gram77_left_eq : splitChild? row13172Orientation.signs box13172_15_gram77_run0 0 0 3 4 (83737402002632) false = box13172_15_gram77_left := by decide +kernel

private def box13172_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram77_run0 0 0 3 4 (83737402002632) true).map Grid.toRows)
private def box13172_15_gram77_right : Option (Grid 12) := box13172_15_gram77_rightRows.map Grid.ofRows
private theorem box13172_15_gram77_right_eq : splitChild? row13172Orientation.signs box13172_15_gram77_run0 0 0 3 4 (83737402002632) true = box13172_15_gram77_right := by decide +kernel

private def box13172_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram77_left.bind (run row13172Orientation.signs 7 0x5483847353a8a574537454b374a3))).map Grid.toRows)
private def box13172_15_gram78_run0 : Option (Grid 12) := box13172_15_gram78_run0Rows.map Grid.ofRows
private theorem box13172_15_gram78_run0_eq : (box13172_15_gram77_left.bind (run row13172Orientation.signs 7 0x5483847353a8a574537454b374a3)) = box13172_15_gram78_run0 := by decide +kernel

private theorem box13172_15_gram78_run : box13172_15_gram77_left.bind (run row13172Orientation.signs 7 0x5483847353a8a574537454b374a3) = box13172_15_gram78_run0 :=
  box13172_15_gram78_run0_eq

def box13172_15_gram78 : Tree 12 := .close 7 0x5483847353a8a574537454b374a3
private theorem box13172_15_gram78_checked : box13172_15_gram78.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram78_run (by decide +kernel)

private def box13172_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram77_right.bind (run row13172Orientation.signs 7 0x54b353a8a5745374a8b354b3b341))).map Grid.toRows)
private def box13172_15_gram79_run0 : Option (Grid 12) := box13172_15_gram79_run0Rows.map Grid.ofRows
private theorem box13172_15_gram79_run0_eq : (box13172_15_gram77_right.bind (run row13172Orientation.signs 7 0x54b353a8a5745374a8b354b3b341)) = box13172_15_gram79_run0 := by decide +kernel

private theorem box13172_15_gram79_run : box13172_15_gram77_right.bind (run row13172Orientation.signs 7 0x54b353a8a5745374a8b354b3b341) = box13172_15_gram79_run0 :=
  box13172_15_gram79_run0_eq

private def box13172_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram79_run0 0 0 3 10 (-106994256483985) false).map Grid.toRows)
private def box13172_15_gram79_left : Option (Grid 12) := box13172_15_gram79_leftRows.map Grid.ofRows
private theorem box13172_15_gram79_left_eq : splitChild? row13172Orientation.signs box13172_15_gram79_run0 0 0 3 10 (-106994256483985) false = box13172_15_gram79_left := by decide +kernel

private def box13172_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram79_run0 0 0 3 10 (-106994256483985) true).map Grid.toRows)
private def box13172_15_gram79_right : Option (Grid 12) := box13172_15_gram79_rightRows.map Grid.ofRows
private theorem box13172_15_gram79_right_eq : splitChild? row13172Orientation.signs box13172_15_gram79_run0 0 0 3 10 (-106994256483985) true = box13172_15_gram79_right := by decide +kernel

private def box13172_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram79_left.bind (run row13172Orientation.signs 3 0xb3a75374a8b3))).map Grid.toRows)
private def box13172_15_gram80_run0 : Option (Grid 12) := box13172_15_gram80_run0Rows.map Grid.ofRows
private theorem box13172_15_gram80_run0_eq : (box13172_15_gram79_left.bind (run row13172Orientation.signs 3 0xb3a75374a8b3)) = box13172_15_gram80_run0 := by decide +kernel

private theorem box13172_15_gram80_run : box13172_15_gram79_left.bind (run row13172Orientation.signs 3 0xb3a75374a8b3) = box13172_15_gram80_run0 :=
  box13172_15_gram80_run0_eq

private def box13172_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram80_run0 0 0 3 4 (86185630641224) false).map Grid.toRows)
private def box13172_15_gram80_left : Option (Grid 12) := box13172_15_gram80_leftRows.map Grid.ofRows
private theorem box13172_15_gram80_left_eq : splitChild? row13172Orientation.signs box13172_15_gram80_run0 0 0 3 4 (86185630641224) false = box13172_15_gram80_left := by decide +kernel

private def box13172_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram80_run0 0 0 3 4 (86185630641224) true).map Grid.toRows)
private def box13172_15_gram80_right : Option (Grid 12) := box13172_15_gram80_rightRows.map Grid.ofRows
private theorem box13172_15_gram80_right_eq : splitChild? row13172Orientation.signs box13172_15_gram80_run0 0 0 3 4 (86185630641224) true = box13172_15_gram80_right := by decide +kernel

private def box13172_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram80_left.bind (run row13172Orientation.signs 9 0xa853a54354ba53a8a5b4a574537454b374a3))).map Grid.toRows)
private def box13172_15_gram81_run0 : Option (Grid 12) := box13172_15_gram81_run0Rows.map Grid.ofRows
private theorem box13172_15_gram81_run0_eq : (box13172_15_gram80_left.bind (run row13172Orientation.signs 9 0xa853a54354ba53a8a5b4a574537454b374a3)) = box13172_15_gram81_run0 := by decide +kernel

private theorem box13172_15_gram81_run : box13172_15_gram80_left.bind (run row13172Orientation.signs 9 0xa853a54354ba53a8a5b4a574537454b374a3) = box13172_15_gram81_run0 :=
  box13172_15_gram81_run0_eq

def box13172_15_gram81 : Tree 12 := .close 9 0xa853a54354ba53a8a5b4a574537454b374a3
private theorem box13172_15_gram81_checked : box13172_15_gram81.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram80_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram81_run (by decide +kernel)

private def box13172_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram80_right.bind (run row13172Orientation.signs 12 0x53845374748354838473845353a8a574537454b374a3a873))).map Grid.toRows)
private def box13172_15_gram82_run0 : Option (Grid 12) := box13172_15_gram82_run0Rows.map Grid.ofRows
private theorem box13172_15_gram82_run0_eq : (box13172_15_gram80_right.bind (run row13172Orientation.signs 12 0x53845374748354838473845353a8a574537454b374a3a873)) = box13172_15_gram82_run0 := by decide +kernel

private theorem box13172_15_gram82_run : box13172_15_gram80_right.bind (run row13172Orientation.signs 12 0x53845374748354838473845353a8a574537454b374a3a873) = box13172_15_gram82_run0 :=
  box13172_15_gram82_run0_eq

def box13172_15_gram82 : Tree 12 := .close 12 0x53845374748354838473845353a8a574537454b374a3a873
private theorem box13172_15_gram82_checked : box13172_15_gram82.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram80_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram82_run (by decide +kernel)

def box13172_15_gram80 : Tree 12 := .split 3 0xb3a75374a8b3 3 4 (86185630641224) box13172_15_gram81 box13172_15_gram82
private theorem box13172_15_gram80_checked : box13172_15_gram80.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram79_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram80_run box13172_15_gram80_left_eq box13172_15_gram80_right_eq box13172_15_gram81_checked box13172_15_gram82_checked

private def box13172_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram79_right.bind (run row13172Orientation.signs 9 0x54a3a5835483847053a8a574537474a3a873))).map Grid.toRows)
private def box13172_15_gram83_run0 : Option (Grid 12) := box13172_15_gram83_run0Rows.map Grid.ofRows
private theorem box13172_15_gram83_run0_eq : (box13172_15_gram79_right.bind (run row13172Orientation.signs 9 0x54a3a5835483847053a8a574537474a3a873)) = box13172_15_gram83_run0 := by decide +kernel

private theorem box13172_15_gram83_run : box13172_15_gram79_right.bind (run row13172Orientation.signs 9 0x54a3a5835483847053a8a574537474a3a873) = box13172_15_gram83_run0 :=
  box13172_15_gram83_run0_eq

def box13172_15_gram83 : Tree 12 := .close 9 0x54a3a5835483847053a8a574537474a3a873
private theorem box13172_15_gram83_checked : box13172_15_gram83.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram83_run (by decide +kernel)

def box13172_15_gram79 : Tree 12 := .split 7 0x54b353a8a5745374a8b354b3b341 3 10 (-106994256483985) box13172_15_gram80 box13172_15_gram83
private theorem box13172_15_gram79_checked : box13172_15_gram79.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram79_run box13172_15_gram79_left_eq box13172_15_gram79_right_eq box13172_15_gram80_checked box13172_15_gram83_checked

def box13172_15_gram77 : Tree 12 := .split 7 0x537474bab7a3b3a8b3a7a8b3a873 3 4 (83737402002632) box13172_15_gram78 box13172_15_gram79
private theorem box13172_15_gram77_checked : box13172_15_gram77.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram77_run box13172_15_gram77_left_eq box13172_15_gram77_right_eq box13172_15_gram78_checked box13172_15_gram79_checked

private def box13172_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram76_right.bind (run row13172Orientation.signs 5 0x10a3a04343bab3a4a073))).map Grid.toRows)
private def box13172_15_gram84_run0 : Option (Grid 12) := box13172_15_gram84_run0Rows.map Grid.ofRows
private theorem box13172_15_gram84_run0_eq : (box13172_15_gram76_right.bind (run row13172Orientation.signs 5 0x10a3a04343bab3a4a073)) = box13172_15_gram84_run0 := by decide +kernel

private theorem box13172_15_gram84_run : box13172_15_gram76_right.bind (run row13172Orientation.signs 5 0x10a3a04343bab3a4a073) = box13172_15_gram84_run0 :=
  box13172_15_gram84_run0_eq

def box13172_15_gram84 : Tree 12 := .close 5 0x10a3a04343bab3a4a073
private theorem box13172_15_gram84_checked : box13172_15_gram84.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram84_run (by decide +kernel)

def box13172_15_gram76 : Tree 12 := .split 22 0x54805340507450435480b74053a8b3a7a5745074b0435043b3415480b740b14053a88473b043704350434031 3 10 (-104489266211657) box13172_15_gram77 box13172_15_gram84
private theorem box13172_15_gram76_checked : box13172_15_gram76.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram76_run box13172_15_gram76_left_eq box13172_15_gram76_right_eq box13172_15_gram77_checked box13172_15_gram84_checked

def box13172_15_gram74 : Tree 12 := .split 19 0xb3a8b0a8a87387a3a8b38740b3a8b3a7a8b3a8738473b7408740b3a8b3a7b0a470a3a873a031 3 4 (78840944725448) box13172_15_gram75 box13172_15_gram76
private theorem box13172_15_gram74_checked : box13172_15_gram74.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram74_run box13172_15_gram74_left_eq box13172_15_gram74_right_eq box13172_15_gram75_checked box13172_15_gram76_checked

private def box13172_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram73_right.bind (run row13172Orientation.signs 4 0x30a4a073a043a031))).map Grid.toRows)
private def box13172_15_gram85_run0 : Option (Grid 12) := box13172_15_gram85_run0Rows.map Grid.ofRows
private theorem box13172_15_gram85_run0_eq : (box13172_15_gram73_right.bind (run row13172Orientation.signs 4 0x30a4a073a043a031)) = box13172_15_gram85_run0 := by decide +kernel

private theorem box13172_15_gram85_run : box13172_15_gram73_right.bind (run row13172Orientation.signs 4 0x30a4a073a043a031) = box13172_15_gram85_run0 :=
  box13172_15_gram85_run0_eq

def box13172_15_gram85 : Tree 12 := .close 4 0x30a4a073a043a031
private theorem box13172_15_gram85_checked : box13172_15_gram85.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram73_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram85_run (by decide +kernel)

def box13172_15_gram73 : Tree 12 := .split 5 0x84708730a07370434031 3 10 (-99479285667001) box13172_15_gram74 box13172_15_gram85
theorem box13172_15_gram73_checked : box13172_15_gram73.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram73_run box13172_15_gram73_left_eq box13172_15_gram73_right_eq box13172_15_gram74_checked box13172_15_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
