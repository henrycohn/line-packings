module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

/-! # Gram checks for row 27689 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram69_left.bind (run row27689Orientation.signs 2 0x82717531))).map Grid.toRows)
private def box27689_12_gram70_run0 : Option (Grid 12) := box27689_12_gram70_run0Rows.map Grid.ofRows
private theorem box27689_12_gram70_run0_eq : (box27689_12_gram69_left.bind (run row27689Orientation.signs 2 0x82717531)) = box27689_12_gram70_run0 := by decide +kernel

private theorem box27689_12_gram70_run : box27689_12_gram69_left.bind (run row27689Orientation.signs 2 0x82717531) = box27689_12_gram70_run0 :=
  box27689_12_gram70_run0_eq

private def box27689_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram70_run0 0 0 3 7 (97379342164345) false).map Grid.toRows)
private def box27689_12_gram70_left : Option (Grid 12) := box27689_12_gram70_leftRows.map Grid.ofRows
private theorem box27689_12_gram70_left_eq : splitChild? row27689Orientation.signs box27689_12_gram70_run0 0 0 3 7 (97379342164345) false = box27689_12_gram70_left := by decide +kernel

private def box27689_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram70_run0 0 0 3 7 (97379342164345) true).map Grid.toRows)
private def box27689_12_gram70_right : Option (Grid 12) := box27689_12_gram70_rightRows.map Grid.ofRows
private theorem box27689_12_gram70_right_eq : splitChild? row27689Orientation.signs box27689_12_gram70_run0 0 0 3 7 (97379342164345) true = box27689_12_gram70_right := by decide +kernel

private def box27689_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram70_left.bind (run row27689Orientation.signs 32 0xa387b375617575a38273807371538053537173517031762132a0218085a7a387617575a3a2738273a07380737153a0538053537173517031762132a02180327085a7a387617575a38273a07380737153a053805353717351705170315031327085a7a38775a3a07380737153537173517051a38775a371535371735170315031a38761a5a68575a371535371735185a7a38775a38573a153715353717351a38775a3715353717351a38775a3715353717351a17575a3715350435471537175a39541543143a7a3879173))).map Grid.toRows)
private def box27689_12_gram71_run0 : Option (Grid 12) := box27689_12_gram71_run0Rows.map Grid.ofRows
private theorem box27689_12_gram71_run0_eq : (box27689_12_gram70_left.bind (run row27689Orientation.signs 32 0xa387b375617575a38273807371538053537173517031762132a0218085a7a387617575a3a2738273a07380737153a0538053537173517031762132a02180327085a7a387617575a38273a07380737153a053805353717351705170315031327085a7a38775a3a07380737153537173517051a38775a371535371735170315031a38761a5a68575a371535371735185a7a38775a38573a153715353717351a38775a3715353717351a38775a3715353717351a17575a3715350435471537175a39541543143a7a3879173)) = box27689_12_gram71_run0 := by decide +kernel

private def box27689_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram71_run0.bind (run row27689Orientation.signs 32 0xa387b375617575a38273807371538053537173517031762132a0218085a7a387617575a3a2738273a07380737153a0538053537173517031762132a02180327085a7a387617575a38273a07380737153a053805353717351705170315031327085a7a38775a3a07380737153537173517051a38775a371535371735170315031a38761a5a68575a37153))).map Grid.toRows)
private def box27689_12_gram71_run32 : Option (Grid 12) := box27689_12_gram71_run32Rows.map Grid.ofRows
private theorem box27689_12_gram71_run32_eq : (box27689_12_gram71_run0.bind (run row27689Orientation.signs 32 0xa387b375617575a38273807371538053537173517031762132a0218085a7a387617575a3a2738273a07380737153a0538053537173517031762132a02180327085a7a387617575a38273a07380737153a053805353717351705170315031327085a7a38775a3a07380737153537173517051a38775a371535371735170315031a38761a5a68575a37153)) = box27689_12_gram71_run32 := by decide +kernel

private def box27689_12_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram71_run32.bind (run row27689Orientation.signs 32 0xa387b375617575a38273807371538053537173517031762132a0218085a7a387617575a3a2738273a07380737153a0538053537173517031762132a02180327085a7a387617575a38273))).map Grid.toRows)
private def box27689_12_gram71_run64 : Option (Grid 12) := box27689_12_gram71_run64Rows.map Grid.ofRows
private theorem box27689_12_gram71_run64_eq : (box27689_12_gram71_run32.bind (run row27689Orientation.signs 32 0xa387b375617575a38273807371538053537173517031762132a0218085a7a387617575a3a2738273a07380737153a0538053537173517031762132a02180327085a7a387617575a38273)) = box27689_12_gram71_run64 := by decide +kernel

private def box27689_12_gram71_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram71_run64.bind (run row27689Orientation.signs 5 0xa387b375617575a38273))).map Grid.toRows)
private def box27689_12_gram71_run96 : Option (Grid 12) := box27689_12_gram71_run96Rows.map Grid.ofRows
private theorem box27689_12_gram71_run96_eq : (box27689_12_gram71_run64.bind (run row27689Orientation.signs 5 0xa387b375617575a38273)) = box27689_12_gram71_run96 := by decide +kernel

private theorem box27689_12_gram71_run : box27689_12_gram70_left.bind (run row27689Orientation.signs 101 0xa387b375617575a38273807371538053537173517031762132a0218085a7a387617575a3a2738273a07380737153a0538053537173517031762132a02180327085a7a387617575a38273a07380737153a053805353717351705170315031327085a7a38775a3a07380737153537173517051a38775a371535371735170315031a38761a5a68575a371535371735185a7a38775a38573a153715353717351a38775a3715353717351a38775a3715353717351a17575a3715350435471537175a39541543143a7a3879173) = box27689_12_gram71_run96 :=
  run_from_eq row27689Orientation.signs 32 69 0xa387b375617575a38273807371538053537173517031762132a0218085a7a387617575a3a2738273a07380737153a0538053537173517031762132a02180327085a7a387617575a38273a07380737153a053805353717351705170315031327085a7a38775a3a07380737153537173517051a38775a371535371735170315031a38761a5a68575a371535371735185a7a38775a38573a153715353717351a38775a3715353717351a38775a3715353717351a17575a3715350435471537175a39541543143a7a3879173 box27689_12_gram71_run0_eq (run_from_eq row27689Orientation.signs 32 37 0xa387b375617575a38273807371538053537173517031762132a0218085a7a387617575a3a2738273a07380737153a0538053537173517031762132a02180327085a7a387617575a38273a07380737153a053805353717351705170315031327085a7a38775a3a07380737153537173517051a38775a371535371735170315031a38761a5a68575a37153 box27689_12_gram71_run32_eq (run_from_eq row27689Orientation.signs 32 5 0xa387b375617575a38273807371538053537173517031762132a0218085a7a387617575a3a2738273a07380737153a0538053537173517031762132a02180327085a7a387617575a38273 box27689_12_gram71_run64_eq (box27689_12_gram71_run96_eq)))

private def box27689_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram71_run96 0 0 1 7 (-80084005866784) false).map Grid.toRows)
private def box27689_12_gram71_left : Option (Grid 12) := box27689_12_gram71_leftRows.map Grid.ofRows
private theorem box27689_12_gram71_left_eq : splitChild? row27689Orientation.signs box27689_12_gram71_run96 0 0 1 7 (-80084005866784) false = box27689_12_gram71_left := by decide +kernel

private def box27689_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram71_run96 0 0 1 7 (-80084005866784) true).map Grid.toRows)
private def box27689_12_gram71_right : Option (Grid 12) := box27689_12_gram71_rightRows.map Grid.ofRows
private theorem box27689_12_gram71_right_eq : splitChild? row27689Orientation.signs box27689_12_gram71_run96 0 0 1 7 (-80084005866784) true = box27689_12_gram71_right := by decide +kernel

private def box27689_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram71_left.bind (run row27689Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27689_12_gram72_run0 : Option (Grid 12) := box27689_12_gram72_run0Rows.map Grid.ofRows
private theorem box27689_12_gram72_run0_eq : (box27689_12_gram71_left.bind (run row27689Orientation.signs 1 0x7531)) = box27689_12_gram72_run0 := by decide +kernel

private theorem box27689_12_gram72_run : box27689_12_gram71_left.bind (run row27689Orientation.signs 1 0x7531) = box27689_12_gram72_run0 :=
  box27689_12_gram72_run0_eq

def box27689_12_gram72 : Tree 12 := .close 1 0x7531
private theorem box27689_12_gram72_checked : box27689_12_gram72.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram72_run (by decide +kernel)

private def box27689_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram71_right.bind (run row27689Orientation.signs 32 0x43b9b397b485b375975475a3b5738573b372847154715371b261735143515431327085a7a38795b6b576b1769675617575a3b193b573817397539543914354715371437173514351705176212180))).map Grid.toRows)
private def box27689_12_gram73_run0 : Option (Grid 12) := box27689_12_gram73_run0Rows.map Grid.ofRows
private theorem box27689_12_gram73_run0_eq : (box27689_12_gram71_right.bind (run row27689Orientation.signs 32 0x43b9b397b485b375975475a3b5738573b372847154715371b261735143515431327085a7a38795b6b576b1769675617575a3b193b573817397539543914354715371437173514351705176212180)) = box27689_12_gram73_run0 := by decide +kernel

private def box27689_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram73_run0.bind (run row27689Orientation.signs 7 0x43b9b397b485b375975475a3b573))).map Grid.toRows)
private def box27689_12_gram73_run32 : Option (Grid 12) := box27689_12_gram73_run32Rows.map Grid.ofRows
private theorem box27689_12_gram73_run32_eq : (box27689_12_gram73_run0.bind (run row27689Orientation.signs 7 0x43b9b397b485b375975475a3b573)) = box27689_12_gram73_run32 := by decide +kernel

private theorem box27689_12_gram73_run : box27689_12_gram71_right.bind (run row27689Orientation.signs 39 0x43b9b397b485b375975475a3b5738573b372847154715371b261735143515431327085a7a38795b6b576b1769675617575a3b193b573817397539543914354715371437173514351705176212180) = box27689_12_gram73_run32 :=
  run_from_eq row27689Orientation.signs 32 7 0x43b9b397b485b375975475a3b5738573b372847154715371b261735143515431327085a7a38795b6b576b1769675617575a3b193b573817397539543914354715371437173514351705176212180 box27689_12_gram73_run0_eq (box27689_12_gram73_run32_eq)

def box27689_12_gram73 : Tree 12 := .close 39 0x43b9b397b485b375975475a3b5738573b372847154715371b261735143515431327085a7a38795b6b576b1769675617575a3b193b573817397539543914354715371437173514351705176212180
private theorem box27689_12_gram73_checked : box27689_12_gram73.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram73_run (by decide +kernel)

def box27689_12_gram71 : Tree 12 := .split 101 0xa387b375617575a38273807371538053537173517031762132a0218085a7a387617575a3a2738273a07380737153a0538053537173517031762132a02180327085a7a387617575a38273a07380737153a053805353717351705170315031327085a7a38775a3a07380737153537173517051a38775a371535371735170315031a38761a5a68575a371535371735185a7a38775a38573a153715353717351a38775a3715353717351a38775a3715353717351a17575a3715350435471537175a39541543143a7a3879173 1 7 (-80084005866784) box27689_12_gram72 box27689_12_gram73
private theorem box27689_12_gram71_checked : box27689_12_gram71.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram71_run box27689_12_gram71_left_eq box27689_12_gram71_right_eq box27689_12_gram72_checked box27689_12_gram73_checked

private def box27689_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram70_right.bind (run row27689Orientation.signs 5 0x75a375a885a7a3877531))).map Grid.toRows)
private def box27689_12_gram74_run0 : Option (Grid 12) := box27689_12_gram74_run0Rows.map Grid.ofRows
private theorem box27689_12_gram74_run0_eq : (box27689_12_gram70_right.bind (run row27689Orientation.signs 5 0x75a375a885a7a3877531)) = box27689_12_gram74_run0 := by decide +kernel

private theorem box27689_12_gram74_run : box27689_12_gram70_right.bind (run row27689Orientation.signs 5 0x75a375a885a7a3877531) = box27689_12_gram74_run0 :=
  box27689_12_gram74_run0_eq

def box27689_12_gram74 : Tree 12 := .close 5 0x75a375a885a7a3877531
private theorem box27689_12_gram74_checked : box27689_12_gram74.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram74_run (by decide +kernel)

def box27689_12_gram70 : Tree 12 := .split 2 0x82717531 3 7 (97379342164345) box27689_12_gram71 box27689_12_gram74
theorem box27689_12_gram70_checked : box27689_12_gram70.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram70_run box27689_12_gram70_left_eq box27689_12_gram70_right_eq box27689_12_gram71_checked box27689_12_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
