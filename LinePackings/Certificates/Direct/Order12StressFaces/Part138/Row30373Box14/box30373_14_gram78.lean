module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

/-! # Gram checks for row 30373 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram77_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_14_gram78_run0 : Option (Grid 12) := box30373_14_gram78_run0Rows.map Grid.ofRows
private theorem box30373_14_gram78_run0_eq : (box30373_14_gram77_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_14_gram78_run0 := by decide +kernel

private theorem box30373_14_gram78_run : box30373_14_gram77_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_14_gram78_run0 :=
  box30373_14_gram78_run0_eq

private def box30373_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram78_run0 0 0 0 9 (199346841066606) false).map Grid.toRows)
private def box30373_14_gram78_left : Option (Grid 12) := box30373_14_gram78_leftRows.map Grid.ofRows
private theorem box30373_14_gram78_left_eq : splitChild? row30373Orientation.signs box30373_14_gram78_run0 0 0 0 9 (199346841066606) false = box30373_14_gram78_left := by decide +kernel

private def box30373_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram78_run0 0 0 0 9 (199346841066606) true).map Grid.toRows)
private def box30373_14_gram78_right : Option (Grid 12) := box30373_14_gram78_rightRows.map Grid.ofRows
private theorem box30373_14_gram78_right_eq : splitChild? row30373Orientation.signs box30373_14_gram78_run0 0 0 0 9 (199346841066606) true = box30373_14_gram78_right := by decide +kernel

private def box30373_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram78_left.bind (run row30373Orientation.signs 32 0xa294a9749274a954425374a274924392a97254314231548042a7a2b672853194a5748293ba709270921084b974b943b9b397b297b097b4957285a0848293b45382532153543184b04390b780b580b4809270325084105410b398b097a097849380937093409397839853849243914091423143903190b7803270925091509530b0977285978395837053983082104210708598538053409191509510921080934093985391524390987095109210))).map Grid.toRows)
private def box30373_14_gram79_run0 : Option (Grid 12) := box30373_14_gram79_run0Rows.map Grid.ofRows
private theorem box30373_14_gram79_run0_eq : (box30373_14_gram78_left.bind (run row30373Orientation.signs 32 0xa294a9749274a954425374a274924392a97254314231548042a7a2b672853194a5748293ba709270921084b974b943b9b397b297b097b4957285a0848293b45382532153543184b04390b780b580b4809270325084105410b398b097a097849380937093409397839853849243914091423143903190b7803270925091509530b0977285978395837053983082104210708598538053409191509510921080934093985391524390987095109210)) = box30373_14_gram79_run0 := by decide +kernel

private def box30373_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram79_run0.bind (run row30373Orientation.signs 32 0xa294a9749274a954425374a274924392a97254314231548042a7a2b672853194a5748293ba709270921084b974b943b9b397b297b097b4957285a0848293b45382532153543184b04390b780b580b4809270325084105410b398b097a09784938093709340939783985384924391))).map Grid.toRows)
private def box30373_14_gram79_run32 : Option (Grid 12) := box30373_14_gram79_run32Rows.map Grid.ofRows
private theorem box30373_14_gram79_run32_eq : (box30373_14_gram79_run0.bind (run row30373Orientation.signs 32 0xa294a9749274a954425374a274924392a97254314231548042a7a2b672853194a5748293ba709270921084b974b943b9b397b297b097b4957285a0848293b45382532153543184b04390b780b580b4809270325084105410b398b097a09784938093709340939783985384924391)) = box30373_14_gram79_run32 := by decide +kernel

private def box30373_14_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram79_run32.bind (run row30373Orientation.signs 23 0xa294a9749274a954425374a274924392a97254314231548042a7a2b672853194a5748293ba709270921084b974b9))).map Grid.toRows)
private def box30373_14_gram79_run64 : Option (Grid 12) := box30373_14_gram79_run64Rows.map Grid.ofRows
private theorem box30373_14_gram79_run64_eq : (box30373_14_gram79_run32.bind (run row30373Orientation.signs 23 0xa294a9749274a954425374a274924392a97254314231548042a7a2b672853194a5748293ba709270921084b974b9)) = box30373_14_gram79_run64 := by decide +kernel

private theorem box30373_14_gram79_run : box30373_14_gram78_left.bind (run row30373Orientation.signs 87 0xa294a9749274a954425374a274924392a97254314231548042a7a2b672853194a5748293ba709270921084b974b943b9b397b297b097b4957285a0848293b45382532153543184b04390b780b580b4809270325084105410b398b097a097849380937093409397839853849243914091423143903190b7803270925091509530b0977285978395837053983082104210708598538053409191509510921080934093985391524390987095109210) = box30373_14_gram79_run64 :=
  run_from_eq row30373Orientation.signs 32 55 0xa294a9749274a954425374a274924392a97254314231548042a7a2b672853194a5748293ba709270921084b974b943b9b397b297b097b4957285a0848293b45382532153543184b04390b780b580b4809270325084105410b398b097a097849380937093409397839853849243914091423143903190b7803270925091509530b0977285978395837053983082104210708598538053409191509510921080934093985391524390987095109210 box30373_14_gram79_run0_eq (run_from_eq row30373Orientation.signs 32 23 0xa294a9749274a954425374a274924392a97254314231548042a7a2b672853194a5748293ba709270921084b974b943b9b397b297b097b4957285a0848293b45382532153543184b04390b780b580b4809270325084105410b398b097a09784938093709340939783985384924391 box30373_14_gram79_run32_eq (box30373_14_gram79_run64_eq))

def box30373_14_gram79 : Tree 12 := .close 87 0xa294a9749274a954425374a274924392a97254314231548042a7a2b672853194a5748293ba709270921084b974b943b9b397b297b097b4957285a0848293b45382532153543184b04390b780b580b4809270325084105410b398b097a097849380937093409397839853849243914091423143903190b7803270925091509530b0977285978395837053983082104210708598538053409191509510921080934093985391524390987095109210
private theorem box30373_14_gram79_checked : box30373_14_gram79.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram78_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram79_run (by decide +kernel)

private def box30373_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram78_right.bind (run row30373Orientation.signs 5 0x91529510921098709130))).map Grid.toRows)
private def box30373_14_gram80_run0 : Option (Grid 12) := box30373_14_gram80_run0Rows.map Grid.ofRows
private theorem box30373_14_gram80_run0_eq : (box30373_14_gram78_right.bind (run row30373Orientation.signs 5 0x91529510921098709130)) = box30373_14_gram80_run0 := by decide +kernel

private theorem box30373_14_gram80_run : box30373_14_gram78_right.bind (run row30373Orientation.signs 5 0x91529510921098709130) = box30373_14_gram80_run0 :=
  box30373_14_gram80_run0_eq

private def box30373_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram80_run0 0 0 0 5 (110449713359907) false).map Grid.toRows)
private def box30373_14_gram80_left : Option (Grid 12) := box30373_14_gram80_leftRows.map Grid.ofRows
private theorem box30373_14_gram80_left_eq : splitChild? row30373Orientation.signs box30373_14_gram80_run0 0 0 0 5 (110449713359907) false = box30373_14_gram80_left := by decide +kernel

private def box30373_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram80_run0 0 0 0 5 (110449713359907) true).map Grid.toRows)
private def box30373_14_gram80_right : Option (Grid 12) := box30373_14_gram80_rightRows.map Grid.ofRows
private theorem box30373_14_gram80_right_eq : splitChild? row30373Orientation.signs box30373_14_gram80_run0 0 0 0 5 (110449713359907) true = box30373_14_gram80_right := by decide +kernel

private def box30373_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram80_left.bind (run row30373Orientation.signs 1 0x9530))).map Grid.toRows)
private def box30373_14_gram81_run0 : Option (Grid 12) := box30373_14_gram81_run0Rows.map Grid.ofRows
private theorem box30373_14_gram81_run0_eq : (box30373_14_gram80_left.bind (run row30373Orientation.signs 1 0x9530)) = box30373_14_gram81_run0 := by decide +kernel

private theorem box30373_14_gram81_run : box30373_14_gram80_left.bind (run row30373Orientation.signs 1 0x9530) = box30373_14_gram81_run0 :=
  box30373_14_gram81_run0_eq

def box30373_14_gram81 : Tree 12 := .close 1 0x9530
private theorem box30373_14_gram81_checked : box30373_14_gram81.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram81_run (by decide +kernel)

private def box30373_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram80_right.bind (run row30373Orientation.signs 11 0xa081612065976395a1944093a9723250915021509510))).map Grid.toRows)
private def box30373_14_gram82_run0 : Option (Grid 12) := box30373_14_gram82_run0Rows.map Grid.ofRows
private theorem box30373_14_gram82_run0_eq : (box30373_14_gram80_right.bind (run row30373Orientation.signs 11 0xa081612065976395a1944093a9723250915021509510)) = box30373_14_gram82_run0 := by decide +kernel

private theorem box30373_14_gram82_run : box30373_14_gram80_right.bind (run row30373Orientation.signs 11 0xa081612065976395a1944093a9723250915021509510) = box30373_14_gram82_run0 :=
  box30373_14_gram82_run0_eq

private def box30373_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram82_run0 0 0 0 9 (204338131404556) false).map Grid.toRows)
private def box30373_14_gram82_left : Option (Grid 12) := box30373_14_gram82_leftRows.map Grid.ofRows
private theorem box30373_14_gram82_left_eq : splitChild? row30373Orientation.signs box30373_14_gram82_run0 0 0 0 9 (204338131404556) false = box30373_14_gram82_left := by decide +kernel

private def box30373_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram82_run0 0 0 0 9 (204338131404556) true).map Grid.toRows)
private def box30373_14_gram82_right : Option (Grid 12) := box30373_14_gram82_rightRows.map Grid.ofRows
private theorem box30373_14_gram82_right_eq : splitChild? row30373Orientation.signs box30373_14_gram82_run0 0 0 0 9 (204338131404556) true = box30373_14_gram82_right := by decide +kernel

private def box30373_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram82_left.bind (run row30373Orientation.signs 32 0xb1a6b194a174b4537453749254924392613263b1543142313190b580b180ba703250b150915071503150215095309210b798b398b597b197b097a0976395439572959175817570935093985397537153905365925492613243914291325171903190925091509530951092104210))).map Grid.toRows)
private def box30373_14_gram83_run0 : Option (Grid 12) := box30373_14_gram83_run0Rows.map Grid.ofRows
private theorem box30373_14_gram83_run0_eq : (box30373_14_gram82_left.bind (run row30373Orientation.signs 32 0xb1a6b194a174b4537453749254924392613263b1543142313190b580b180ba703250b150915071503150215095309210b798b398b597b197b097a0976395439572959175817570935093985397537153905365925492613243914291325171903190925091509530951092104210)) = box30373_14_gram83_run0 := by decide +kernel

private def box30373_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram83_run0.bind (run row30373Orientation.signs 23 0xb1a6b194a174b4537453749254924392613263b1543142313190b580b180ba703250b15091507150315021509530))).map Grid.toRows)
private def box30373_14_gram83_run32 : Option (Grid 12) := box30373_14_gram83_run32Rows.map Grid.ofRows
private theorem box30373_14_gram83_run32_eq : (box30373_14_gram83_run0.bind (run row30373Orientation.signs 23 0xb1a6b194a174b4537453749254924392613263b1543142313190b580b180ba703250b15091507150315021509530)) = box30373_14_gram83_run32 := by decide +kernel

private theorem box30373_14_gram83_run : box30373_14_gram82_left.bind (run row30373Orientation.signs 55 0xb1a6b194a174b4537453749254924392613263b1543142313190b580b180ba703250b150915071503150215095309210b798b398b597b197b097a0976395439572959175817570935093985397537153905365925492613243914291325171903190925091509530951092104210) = box30373_14_gram83_run32 :=
  run_from_eq row30373Orientation.signs 32 23 0xb1a6b194a174b4537453749254924392613263b1543142313190b580b180ba703250b150915071503150215095309210b798b398b597b197b097a0976395439572959175817570935093985397537153905365925492613243914291325171903190925091509530951092104210 box30373_14_gram83_run0_eq (box30373_14_gram83_run32_eq)

def box30373_14_gram83 : Tree 12 := .close 55 0xb1a6b194a174b4537453749254924392613263b1543142313190b580b180ba703250b150915071503150215095309210b798b398b597b197b097a0976395439572959175817570935093985397537153905365925492613243914291325171903190925091509530951092104210
private theorem box30373_14_gram83_checked : box30373_14_gram83.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram83_run (by decide +kernel)

private def box30373_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram82_right.bind (run row30373Orientation.signs 27 0xa297a2b6a9545431ba70a570b270315054109210b798a597b097a097729570935093409398539753a592439131909250915095309510))).map Grid.toRows)
private def box30373_14_gram84_run0 : Option (Grid 12) := box30373_14_gram84_run0Rows.map Grid.ofRows
private theorem box30373_14_gram84_run0_eq : (box30373_14_gram82_right.bind (run row30373Orientation.signs 27 0xa297a2b6a9545431ba70a570b270315054109210b798a597b097a097729570935093409398539753a592439131909250915095309510)) = box30373_14_gram84_run0 := by decide +kernel

private theorem box30373_14_gram84_run : box30373_14_gram82_right.bind (run row30373Orientation.signs 27 0xa297a2b6a9545431ba70a570b270315054109210b798a597b097a097729570935093409398539753a592439131909250915095309510) = box30373_14_gram84_run0 :=
  box30373_14_gram84_run0_eq

def box30373_14_gram84 : Tree 12 := .close 27 0xa297a2b6a9545431ba70a570b270315054109210b798a597b097a097729570935093409398539753a592439131909250915095309510
private theorem box30373_14_gram84_checked : box30373_14_gram84.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram84_run (by decide +kernel)

def box30373_14_gram82 : Tree 12 := .split 11 0xa081612065976395a1944093a9723250915021509510 0 9 (204338131404556) box30373_14_gram83 box30373_14_gram84
private theorem box30373_14_gram82_checked : box30373_14_gram82.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram82_run box30373_14_gram82_left_eq box30373_14_gram82_right_eq box30373_14_gram83_checked box30373_14_gram84_checked

def box30373_14_gram80 : Tree 12 := .split 5 0x91529510921098709130 0 5 (110449713359907) box30373_14_gram81 box30373_14_gram82
private theorem box30373_14_gram80_checked : box30373_14_gram80.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram78_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram80_run box30373_14_gram80_left_eq box30373_14_gram80_right_eq box30373_14_gram81_checked box30373_14_gram82_checked

def box30373_14_gram78 : Tree 12 := .split 1 0x2150 0 9 (199346841066606) box30373_14_gram79 box30373_14_gram80
theorem box30373_14_gram78_checked : box30373_14_gram78.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram78_run box30373_14_gram78_left_eq box30373_14_gram78_right_eq box30373_14_gram79_checked box30373_14_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
