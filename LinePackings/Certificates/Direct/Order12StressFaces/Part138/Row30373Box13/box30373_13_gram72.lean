module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.Bounds

/-! # Gram checks for row 30373 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram71_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_13_gram72_run0 : Option (Grid 12) := box30373_13_gram72_run0Rows.map Grid.ofRows
private theorem box30373_13_gram72_run0_eq : (box30373_13_gram71_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_13_gram72_run0 := by decide +kernel

private theorem box30373_13_gram72_run : box30373_13_gram71_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_13_gram72_run0 :=
  box30373_13_gram72_run0_eq

private def box30373_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram72_run0 0 0 0 9 (198882571935341) false).map Grid.toRows)
private def box30373_13_gram72_left : Option (Grid 12) := box30373_13_gram72_leftRows.map Grid.ofRows
private theorem box30373_13_gram72_left_eq : splitChild? row30373Orientation.signs box30373_13_gram72_run0 0 0 0 9 (198882571935341) false = box30373_13_gram72_left := by decide +kernel

private def box30373_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram72_run0 0 0 0 9 (198882571935341) true).map Grid.toRows)
private def box30373_13_gram72_right : Option (Grid 12) := box30373_13_gram72_rightRows.map Grid.ofRows
private theorem box30373_13_gram72_right_eq : splitChild? row30373Orientation.signs box30373_13_gram72_run0 0 0 0 9 (198882571935341) true = box30373_13_gram72_right := by decide +kernel

private def box30373_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram72_left.bind (run row30373Orientation.signs 32 0x40212140421042a7a2b67285409382532153405354313190ba805480325084b974b943b9b397b297b097a097b49572853285a0848493829380937093509397839853b45390537053543184904390b780b580925082509510541092108210b398b597b09732958093709340939783985343914091319098709150953095109210))).map Grid.toRows)
private def box30373_13_gram73_run0 : Option (Grid 12) := box30373_13_gram73_run0Rows.map Grid.ofRows
private theorem box30373_13_gram73_run0_eq : (box30373_13_gram72_left.bind (run row30373Orientation.signs 32 0x40212140421042a7a2b67285409382532153405354313190ba805480325084b974b943b9b397b297b097a097b49572853285a0848493829380937093509397839853b45390537053543184904390b780b580925082509510541092108210b398b597b09732958093709340939783985343914091319098709150953095109210)) = box30373_13_gram73_run0 := by decide +kernel

private def box30373_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram73_run0.bind (run row30373Orientation.signs 32 0x40212140421042a7a2b67285409382532153405354313190ba805480325084b974b943b9b397b297b097a097b49572853285a084849382938093709350939783))).map Grid.toRows)
private def box30373_13_gram73_run32 : Option (Grid 12) := box30373_13_gram73_run32Rows.map Grid.ofRows
private theorem box30373_13_gram73_run32_eq : (box30373_13_gram73_run0.bind (run row30373Orientation.signs 32 0x40212140421042a7a2b67285409382532153405354313190ba805480325084b974b943b9b397b297b097a097b49572853285a084849382938093709350939783)) = box30373_13_gram73_run32 := by decide +kernel

private theorem box30373_13_gram73_run : box30373_13_gram72_left.bind (run row30373Orientation.signs 64 0x40212140421042a7a2b67285409382532153405354313190ba805480325084b974b943b9b397b297b097a097b49572853285a0848493829380937093509397839853b45390537053543184904390b780b580925082509510541092108210b398b597b09732958093709340939783985343914091319098709150953095109210) = box30373_13_gram73_run32 :=
  run_from_eq row30373Orientation.signs 32 32 0x40212140421042a7a2b67285409382532153405354313190ba805480325084b974b943b9b397b297b097a097b49572853285a0848493829380937093509397839853b45390537053543184904390b780b580925082509510541092108210b398b597b09732958093709340939783985343914091319098709150953095109210 box30373_13_gram73_run0_eq (box30373_13_gram73_run32_eq)

def box30373_13_gram73 : Tree 12 := .close 64 0x40212140421042a7a2b67285409382532153405354313190ba805480325084b974b943b9b397b297b097a097b49572853285a0848493829380937093509397839853b45390537053543184904390b780b580925082509510541092108210b398b597b09732958093709340939783985343914091319098709150953095109210
private theorem box30373_13_gram73_checked : box30373_13_gram73.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram73_run (by decide +kernel)

private def box30373_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram72_right.bind (run row30373Orientation.signs 2 0x98709130))).map Grid.toRows)
private def box30373_13_gram74_run0 : Option (Grid 12) := box30373_13_gram74_run0Rows.map Grid.ofRows
private theorem box30373_13_gram74_run0_eq : (box30373_13_gram72_right.bind (run row30373Orientation.signs 2 0x98709130)) = box30373_13_gram74_run0 := by decide +kernel

private theorem box30373_13_gram74_run : box30373_13_gram72_right.bind (run row30373Orientation.signs 2 0x98709130) = box30373_13_gram74_run0 :=
  box30373_13_gram74_run0_eq

private def box30373_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram74_run0 0 0 0 5 (110859595997424) false).map Grid.toRows)
private def box30373_13_gram74_left : Option (Grid 12) := box30373_13_gram74_leftRows.map Grid.ofRows
private theorem box30373_13_gram74_left_eq : splitChild? row30373Orientation.signs box30373_13_gram74_run0 0 0 0 5 (110859595997424) false = box30373_13_gram74_left := by decide +kernel

private def box30373_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram74_run0 0 0 0 5 (110859595997424) true).map Grid.toRows)
private def box30373_13_gram74_right : Option (Grid 12) := box30373_13_gram74_rightRows.map Grid.ofRows
private theorem box30373_13_gram74_right_eq : splitChild? row30373Orientation.signs box30373_13_gram74_run0 0 0 0 5 (110859595997424) true = box30373_13_gram74_right := by decide +kernel

private def box30373_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram74_left.bind (run row30373Orientation.signs 2 0x95309510))).map Grid.toRows)
private def box30373_13_gram75_run0 : Option (Grid 12) := box30373_13_gram75_run0Rows.map Grid.ofRows
private theorem box30373_13_gram75_run0_eq : (box30373_13_gram74_left.bind (run row30373Orientation.signs 2 0x95309510)) = box30373_13_gram75_run0 := by decide +kernel

private theorem box30373_13_gram75_run : box30373_13_gram74_left.bind (run row30373Orientation.signs 2 0x95309510) = box30373_13_gram75_run0 :=
  box30373_13_gram75_run0_eq

def box30373_13_gram75 : Tree 12 := .close 2 0x95309510
private theorem box30373_13_gram75_checked : box30373_13_gram75.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram74_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram75_run (by decide +kernel)

private def box30373_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram74_right.bind (run row30373Orientation.signs 6 0xa081a1944093915021509510))).map Grid.toRows)
private def box30373_13_gram76_run0 : Option (Grid 12) := box30373_13_gram76_run0Rows.map Grid.ofRows
private theorem box30373_13_gram76_run0_eq : (box30373_13_gram74_right.bind (run row30373Orientation.signs 6 0xa081a1944093915021509510)) = box30373_13_gram76_run0 := by decide +kernel

private theorem box30373_13_gram76_run : box30373_13_gram74_right.bind (run row30373Orientation.signs 6 0xa081a1944093915021509510) = box30373_13_gram76_run0 :=
  box30373_13_gram76_run0_eq

private def box30373_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram76_run0 0 0 0 9 (203921278885457) false).map Grid.toRows)
private def box30373_13_gram76_left : Option (Grid 12) := box30373_13_gram76_leftRows.map Grid.ofRows
private theorem box30373_13_gram76_left_eq : splitChild? row30373Orientation.signs box30373_13_gram76_run0 0 0 0 9 (203921278885457) false = box30373_13_gram76_left := by decide +kernel

private def box30373_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram76_run0 0 0 0 9 (203921278885457) true).map Grid.toRows)
private def box30373_13_gram76_right : Option (Grid 12) := box30373_13_gram76_rightRows.map Grid.ofRows
private theorem box30373_13_gram76_right_eq : splitChild? row30373Orientation.signs box30373_13_gram76_run0 0 0 0 9 (203921278885457) true = box30373_13_gram76_right := by decide +kernel

private def box30373_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram76_left.bind (run row30373Orientation.signs 3 0x935095309510))).map Grid.toRows)
private def box30373_13_gram77_run0 : Option (Grid 12) := box30373_13_gram77_run0Rows.map Grid.ofRows
private theorem box30373_13_gram77_run0_eq : (box30373_13_gram76_left.bind (run row30373Orientation.signs 3 0x935095309510)) = box30373_13_gram77_run0 := by decide +kernel

private theorem box30373_13_gram77_run : box30373_13_gram76_left.bind (run row30373Orientation.signs 3 0x935095309510) = box30373_13_gram77_run0 :=
  box30373_13_gram77_run0_eq

def box30373_13_gram77 : Tree 12 := .close 3 0x935095309510
private theorem box30373_13_gram77_checked : box30373_13_gram77.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram76_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram77_run (by decide +kernel)

private def box30373_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram76_right.bind (run row30373Orientation.signs 32 0xb2a6a295a574a95474537492439254314231ba70a970a570b2703250315021509210b798a597b097a0974395729532957093509398539753a592549243914291319092509150953092104210))).map Grid.toRows)
private def box30373_13_gram78_run0 : Option (Grid 12) := box30373_13_gram78_run0Rows.map Grid.ofRows
private theorem box30373_13_gram78_run0_eq : (box30373_13_gram76_right.bind (run row30373Orientation.signs 32 0xb2a6a295a574a95474537492439254314231ba70a970a570b2703250315021509210b798a597b097a0974395729532957093509398539753a592549243914291319092509150953092104210)) = box30373_13_gram78_run0 := by decide +kernel

private def box30373_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram78_run0.bind (run row30373Orientation.signs 6 0xb2a6a295a574a95474537492))).map Grid.toRows)
private def box30373_13_gram78_run32 : Option (Grid 12) := box30373_13_gram78_run32Rows.map Grid.ofRows
private theorem box30373_13_gram78_run32_eq : (box30373_13_gram78_run0.bind (run row30373Orientation.signs 6 0xb2a6a295a574a95474537492)) = box30373_13_gram78_run32 := by decide +kernel

private theorem box30373_13_gram78_run : box30373_13_gram76_right.bind (run row30373Orientation.signs 38 0xb2a6a295a574a95474537492439254314231ba70a970a570b2703250315021509210b798a597b097a0974395729532957093509398539753a592549243914291319092509150953092104210) = box30373_13_gram78_run32 :=
  run_from_eq row30373Orientation.signs 32 6 0xb2a6a295a574a95474537492439254314231ba70a970a570b2703250315021509210b798a597b097a0974395729532957093509398539753a592549243914291319092509150953092104210 box30373_13_gram78_run0_eq (box30373_13_gram78_run32_eq)

def box30373_13_gram78 : Tree 12 := .close 38 0xb2a6a295a574a95474537492439254314231ba70a970a570b2703250315021509210b798a597b097a0974395729532957093509398539753a592549243914291319092509150953092104210
private theorem box30373_13_gram78_checked : box30373_13_gram78.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram78_run (by decide +kernel)

def box30373_13_gram76 : Tree 12 := .split 6 0xa081a1944093915021509510 0 9 (203921278885457) box30373_13_gram77 box30373_13_gram78
private theorem box30373_13_gram76_checked : box30373_13_gram76.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram74_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram76_run box30373_13_gram76_left_eq box30373_13_gram76_right_eq box30373_13_gram77_checked box30373_13_gram78_checked

def box30373_13_gram74 : Tree 12 := .split 2 0x98709130 0 5 (110859595997424) box30373_13_gram75 box30373_13_gram76
private theorem box30373_13_gram74_checked : box30373_13_gram74.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram72_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram74_run box30373_13_gram74_left_eq box30373_13_gram74_right_eq box30373_13_gram75_checked box30373_13_gram76_checked

def box30373_13_gram72 : Tree 12 := .split 1 0x2150 0 9 (198882571935341) box30373_13_gram73 box30373_13_gram74
theorem box30373_13_gram72_checked : box30373_13_gram72.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram71_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram72_run box30373_13_gram72_left_eq box30373_13_gram72_right_eq box30373_13_gram73_checked box30373_13_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
