module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

/-! # Gram checks for row 27689 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram5_left.bind (run row27689Orientation.signs 7 0xb49343519541b0835471b38775a3))).map Grid.toRows)
private def box27689_14_gram6_run0 : Option (Grid 12) := box27689_14_gram6_run0Rows.map Grid.ofRows
private theorem box27689_14_gram6_run0_eq : (box27689_14_gram5_left.bind (run row27689Orientation.signs 7 0xb49343519541b0835471b38775a3)) = box27689_14_gram6_run0 := by decide +kernel

private theorem box27689_14_gram6_run : box27689_14_gram5_left.bind (run row27689Orientation.signs 7 0xb49343519541b0835471b38775a3) = box27689_14_gram6_run0 :=
  box27689_14_gram6_run0_eq

private def box27689_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram6_run0 0 0 1 7 (-93654743833776) false).map Grid.toRows)
private def box27689_14_gram6_left : Option (Grid 12) := box27689_14_gram6_leftRows.map Grid.ofRows
private theorem box27689_14_gram6_left_eq : splitChild? row27689Orientation.signs box27689_14_gram6_run0 0 0 1 7 (-93654743833776) false = box27689_14_gram6_left := by decide +kernel

private def box27689_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram6_run0 0 0 1 7 (-93654743833776) true).map Grid.toRows)
private def box27689_14_gram6_right : Option (Grid 12) := box27689_14_gram6_rightRows.map Grid.ofRows
private theorem box27689_14_gram6_right_eq : splitChild? row27689Orientation.signs box27689_14_gram6_run0 0 0 1 7 (-93654743833776) true = box27689_14_gram6_right := by decide +kernel

private def box27689_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram6_left.bind (run row27689Orientation.signs 4 0xb490b07343717031))).map Grid.toRows)
private def box27689_14_gram7_run0 : Option (Grid 12) := box27689_14_gram7_run0Rows.map Grid.ofRows
private theorem box27689_14_gram7_run0_eq : (box27689_14_gram6_left.bind (run row27689Orientation.signs 4 0xb490b07343717031)) = box27689_14_gram7_run0 := by decide +kernel

private theorem box27689_14_gram7_run : box27689_14_gram6_left.bind (run row27689Orientation.signs 4 0xb490b07343717031) = box27689_14_gram7_run0 :=
  box27689_14_gram7_run0_eq

private def box27689_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram7_run0 0 0 3 7 (43755762762663) false).map Grid.toRows)
private def box27689_14_gram7_left : Option (Grid 12) := box27689_14_gram7_leftRows.map Grid.ofRows
private theorem box27689_14_gram7_left_eq : splitChild? row27689Orientation.signs box27689_14_gram7_run0 0 0 3 7 (43755762762663) false = box27689_14_gram7_left := by decide +kernel

private def box27689_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram7_run0 0 0 3 7 (43755762762663) true).map Grid.toRows)
private def box27689_14_gram7_right : Option (Grid 12) := box27689_14_gram7_rightRows.map Grid.ofRows
private theorem box27689_14_gram7_right_eq : splitChild? row27689Orientation.signs box27689_14_gram7_run0 0 0 3 7 (43755762762663) true = box27689_14_gram7_right := by decide +kernel

private def box27689_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram7_left.bind (run row27689Orientation.signs 18 0xb174b473b741b341b49043b9b174b493b083b1739043403143b9b387b783807343717031))).map Grid.toRows)
private def box27689_14_gram8_run0 : Option (Grid 12) := box27689_14_gram8_run0Rows.map Grid.ofRows
private theorem box27689_14_gram8_run0_eq : (box27689_14_gram7_left.bind (run row27689Orientation.signs 18 0xb174b473b741b341b49043b9b174b493b083b1739043403143b9b387b783807343717031)) = box27689_14_gram8_run0 := by decide +kernel

private theorem box27689_14_gram8_run : box27689_14_gram7_left.bind (run row27689Orientation.signs 18 0xb174b473b741b341b49043b9b174b493b083b1739043403143b9b387b783807343717031) = box27689_14_gram8_run0 :=
  box27689_14_gram8_run0_eq

def box27689_14_gram8 : Tree 12 := .close 18 0xb174b473b741b341b49043b9b174b493b083b1739043403143b9b387b783807343717031
private theorem box27689_14_gram8_checked : box27689_14_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram8_run (by decide +kernel)

private def box27689_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram7_right.bind (run row27689Orientation.signs 32 0xb083b073403143b9b387b781b174b490403143b9b387b083b0738073b7817051b387b17475a3b78153715031b490b17475a3b0838073537170515031b49075a3b083b073807353717051403143b9b387a38775a35073537175317031))).map Grid.toRows)
private def box27689_14_gram9_run0 : Option (Grid 12) := box27689_14_gram9_run0Rows.map Grid.ofRows
private theorem box27689_14_gram9_run0_eq : (box27689_14_gram7_right.bind (run row27689Orientation.signs 32 0xb083b073403143b9b387b781b174b490403143b9b387b083b0738073b7817051b387b17475a3b78153715031b490b17475a3b0838073537170515031b49075a3b083b073807353717051403143b9b387a38775a35073537175317031)) = box27689_14_gram9_run0 := by decide +kernel

private def box27689_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram9_run0.bind (run row27689Orientation.signs 14 0xb083b073403143b9b387b781b174b490403143b9b387b083b0738073))).map Grid.toRows)
private def box27689_14_gram9_run32 : Option (Grid 12) := box27689_14_gram9_run32Rows.map Grid.ofRows
private theorem box27689_14_gram9_run32_eq : (box27689_14_gram9_run0.bind (run row27689Orientation.signs 14 0xb083b073403143b9b387b781b174b490403143b9b387b083b0738073)) = box27689_14_gram9_run32 := by decide +kernel

private theorem box27689_14_gram9_run : box27689_14_gram7_right.bind (run row27689Orientation.signs 46 0xb083b073403143b9b387b781b174b490403143b9b387b083b0738073b7817051b387b17475a3b78153715031b490b17475a3b0838073537170515031b49075a3b083b073807353717051403143b9b387a38775a35073537175317031) = box27689_14_gram9_run32 :=
  run_from_eq row27689Orientation.signs 32 14 0xb083b073403143b9b387b781b174b490403143b9b387b083b0738073b7817051b387b17475a3b78153715031b490b17475a3b0838073537170515031b49075a3b083b073807353717051403143b9b387a38775a35073537175317031 box27689_14_gram9_run0_eq (box27689_14_gram9_run32_eq)

private def box27689_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram9_run32 0 0 1 7 (-104467474096287) false).map Grid.toRows)
private def box27689_14_gram9_left : Option (Grid 12) := box27689_14_gram9_leftRows.map Grid.ofRows
private theorem box27689_14_gram9_left_eq : splitChild? row27689Orientation.signs box27689_14_gram9_run32 0 0 1 7 (-104467474096287) false = box27689_14_gram9_left := by decide +kernel

private def box27689_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram9_run32 0 0 1 7 (-104467474096287) true).map Grid.toRows)
private def box27689_14_gram9_right : Option (Grid 12) := box27689_14_gram9_rightRows.map Grid.ofRows
private theorem box27689_14_gram9_right_eq : splitChild? row27689Orientation.signs box27689_14_gram9_run32 0 0 1 7 (-104467474096287) true = box27689_14_gram9_right := by decide +kernel

private def box27689_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram9_left.bind (run row27689Orientation.signs 11 0x43b9b4a8a475847575a3ba7385715471537143717531))).map Grid.toRows)
private def box27689_14_gram10_run0 : Option (Grid 12) := box27689_14_gram10_run0Rows.map Grid.ofRows
private theorem box27689_14_gram10_run0_eq : (box27689_14_gram9_left.bind (run row27689Orientation.signs 11 0x43b9b4a8a475847575a3ba7385715471537143717531)) = box27689_14_gram10_run0 := by decide +kernel

private theorem box27689_14_gram10_run : box27689_14_gram9_left.bind (run row27689Orientation.signs 11 0x43b9b4a8a475847575a3ba7385715471537143717531) = box27689_14_gram10_run0 :=
  box27689_14_gram10_run0_eq

def box27689_14_gram10 : Tree 12 := .close 11 0x43b9b4a8a475847575a3ba7385715471537143717531
private theorem box27689_14_gram10_checked : box27689_14_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram10_run (by decide +kernel)

private def box27689_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram9_right.bind (run row27689Orientation.signs 21 0x7043705175415431403143b9b387b39475a3b781b471b490b187b174b08381738073537143717031b490))).map Grid.toRows)
private def box27689_14_gram11_run0 : Option (Grid 12) := box27689_14_gram11_run0Rows.map Grid.ofRows
private theorem box27689_14_gram11_run0_eq : (box27689_14_gram9_right.bind (run row27689Orientation.signs 21 0x7043705175415431403143b9b387b39475a3b781b471b490b187b174b08381738073537143717031b490)) = box27689_14_gram11_run0 := by decide +kernel

private theorem box27689_14_gram11_run : box27689_14_gram9_right.bind (run row27689Orientation.signs 21 0x7043705175415431403143b9b387b39475a3b781b471b490b187b174b08381738073537143717031b490) = box27689_14_gram11_run0 :=
  box27689_14_gram11_run0_eq

def box27689_14_gram11 : Tree 12 := .close 21 0x7043705175415431403143b9b387b39475a3b781b471b490b187b174b08381738073537143717031b490
private theorem box27689_14_gram11_checked : box27689_14_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram11_run (by decide +kernel)

def box27689_14_gram9 : Tree 12 := .split 46 0xb083b073403143b9b387b781b174b490403143b9b387b083b0738073b7817051b387b17475a3b78153715031b490b17475a3b0838073537170515031b49075a3b083b073807353717051403143b9b387a38775a35073537175317031 1 7 (-104467474096287) box27689_14_gram10 box27689_14_gram11
private theorem box27689_14_gram9_checked : box27689_14_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram9_run box27689_14_gram9_left_eq box27689_14_gram9_right_eq box27689_14_gram10_checked box27689_14_gram11_checked

def box27689_14_gram7 : Tree 12 := .split 4 0xb490b07343717031 3 7 (43755762762663) box27689_14_gram8 box27689_14_gram9
private theorem box27689_14_gram7_checked : box27689_14_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram7_run box27689_14_gram7_left_eq box27689_14_gram7_right_eq box27689_14_gram8_checked box27689_14_gram9_checked

private def box27689_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram6_right.bind (run row27689Orientation.signs 4 0xb493a07243717031))).map Grid.toRows)
private def box27689_14_gram12_run0 : Option (Grid 12) := box27689_14_gram12_run0Rows.map Grid.ofRows
private theorem box27689_14_gram12_run0_eq : (box27689_14_gram6_right.bind (run row27689Orientation.signs 4 0xb493a07243717031)) = box27689_14_gram12_run0 := by decide +kernel

private theorem box27689_14_gram12_run : box27689_14_gram6_right.bind (run row27689Orientation.signs 4 0xb493a07243717031) = box27689_14_gram12_run0 :=
  box27689_14_gram12_run0_eq

private def box27689_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram12_run0 0 0 3 7 (43755762762663) false).map Grid.toRows)
private def box27689_14_gram12_left : Option (Grid 12) := box27689_14_gram12_leftRows.map Grid.ofRows
private theorem box27689_14_gram12_left_eq : splitChild? row27689Orientation.signs box27689_14_gram12_run0 0 0 3 7 (43755762762663) false = box27689_14_gram12_left := by decide +kernel

private def box27689_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram12_run0 0 0 3 7 (43755762762663) true).map Grid.toRows)
private def box27689_14_gram12_right : Option (Grid 12) := box27689_14_gram12_rightRows.map Grid.ofRows
private theorem box27689_14_gram12_right_eq : splitChild? row27689Orientation.signs box27689_14_gram12_run0 0 0 3 7 (43755762762663) true = box27689_14_gram12_right := by decide +kernel

private def box27689_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram12_left.bind (run row27689Orientation.signs 7 0x3174714343b9b49343b9b3874371))).map Grid.toRows)
private def box27689_14_gram13_run0 : Option (Grid 12) := box27689_14_gram13_run0Rows.map Grid.ofRows
private theorem box27689_14_gram13_run0_eq : (box27689_14_gram12_left.bind (run row27689Orientation.signs 7 0x3174714343b9b49343b9b3874371)) = box27689_14_gram13_run0 := by decide +kernel

private theorem box27689_14_gram13_run : box27689_14_gram12_left.bind (run row27689Orientation.signs 7 0x3174714343b9b49343b9b3874371) = box27689_14_gram13_run0 :=
  box27689_14_gram13_run0_eq

def box27689_14_gram13 : Tree 12 := .close 7 0x3174714343b9b49343b9b3874371
private theorem box27689_14_gram13_checked : box27689_14_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram13_run (by decide +kernel)

private def box27689_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram12_right.bind (run row27689Orientation.signs 2 0x97b4a387))).map Grid.toRows)
private def box27689_14_gram14_run0 : Option (Grid 12) := box27689_14_gram14_run0Rows.map Grid.ofRows
private theorem box27689_14_gram14_run0_eq : (box27689_14_gram12_right.bind (run row27689Orientation.signs 2 0x97b4a387)) = box27689_14_gram14_run0 := by decide +kernel

private theorem box27689_14_gram14_run : box27689_14_gram12_right.bind (run row27689Orientation.signs 2 0x97b4a387) = box27689_14_gram14_run0 :=
  box27689_14_gram14_run0_eq

private def box27689_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram14_run0 0 0 1 7 (-82842013571265) false).map Grid.toRows)
private def box27689_14_gram14_left : Option (Grid 12) := box27689_14_gram14_leftRows.map Grid.ofRows
private theorem box27689_14_gram14_left_eq : splitChild? row27689Orientation.signs box27689_14_gram14_run0 0 0 1 7 (-82842013571265) false = box27689_14_gram14_left := by decide +kernel

private def box27689_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram14_run0 0 0 1 7 (-82842013571265) true).map Grid.toRows)
private def box27689_14_gram14_right : Option (Grid 12) := box27689_14_gram14_rightRows.map Grid.ofRows
private theorem box27689_14_gram14_right_eq : splitChild? row27689Orientation.signs box27689_14_gram14_run0 0 0 1 7 (-82842013571265) true = box27689_14_gram14_right := by decide +kernel

private def box27689_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram14_left.bind (run row27689Orientation.signs 32 0xb174b490b0839043403143b9b387b781b174b490b083403143b9b38786b46184b7816485b174ba73b4906481857184715471403175a3b08381738073867143717031))).map Grid.toRows)
private def box27689_14_gram15_run0 : Option (Grid 12) := box27689_14_gram15_run0Rows.map Grid.ofRows
private theorem box27689_14_gram15_run0_eq : (box27689_14_gram14_left.bind (run row27689Orientation.signs 32 0xb174b490b0839043403143b9b387b781b174b490b083403143b9b38786b46184b7816485b174ba73b4906481857184715471403175a3b08381738073867143717031)) = box27689_14_gram15_run0 := by decide +kernel

private def box27689_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram15_run0.bind (run row27689Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27689_14_gram15_run32 : Option (Grid 12) := box27689_14_gram15_run32Rows.map Grid.ofRows
private theorem box27689_14_gram15_run32_eq : (box27689_14_gram15_run0.bind (run row27689Orientation.signs 1 0xb174)) = box27689_14_gram15_run32 := by decide +kernel

private theorem box27689_14_gram15_run : box27689_14_gram14_left.bind (run row27689Orientation.signs 33 0xb174b490b0839043403143b9b387b781b174b490b083403143b9b38786b46184b7816485b174ba73b4906481857184715471403175a3b08381738073867143717031) = box27689_14_gram15_run32 :=
  run_from_eq row27689Orientation.signs 32 1 0xb174b490b0839043403143b9b387b781b174b490b083403143b9b38786b46184b7816485b174ba73b4906481857184715471403175a3b08381738073867143717031 box27689_14_gram15_run0_eq (box27689_14_gram15_run32_eq)

private def box27689_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram15_run32 0 0 3 7 (49274884728658) false).map Grid.toRows)
private def box27689_14_gram15_left : Option (Grid 12) := box27689_14_gram15_leftRows.map Grid.ofRows
private theorem box27689_14_gram15_left_eq : splitChild? row27689Orientation.signs box27689_14_gram15_run32 0 0 3 7 (49274884728658) false = box27689_14_gram15_left := by decide +kernel

private def box27689_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram15_run32 0 0 3 7 (49274884728658) true).map Grid.toRows)
private def box27689_14_gram15_right : Option (Grid 12) := box27689_14_gram15_rightRows.map Grid.ofRows
private theorem box27689_14_gram15_right_eq : splitChild? row27689Orientation.signs box27689_14_gram15_run32 0 0 3 7 (49274884728658) true = box27689_14_gram15_right := by decide +kernel

private def box27689_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram15_left.bind (run row27689Orientation.signs 11 0x43b9b471b174b493b17343b9b397b387b39443719740))).map Grid.toRows)
private def box27689_14_gram16_run0 : Option (Grid 12) := box27689_14_gram16_run0Rows.map Grid.ofRows
private theorem box27689_14_gram16_run0_eq : (box27689_14_gram15_left.bind (run row27689Orientation.signs 11 0x43b9b471b174b493b17343b9b397b387b39443719740)) = box27689_14_gram16_run0 := by decide +kernel

private theorem box27689_14_gram16_run : box27689_14_gram15_left.bind (run row27689Orientation.signs 11 0x43b9b471b174b493b17343b9b397b387b39443719740) = box27689_14_gram16_run0 :=
  box27689_14_gram16_run0_eq

def box27689_14_gram16 : Tree 12 := .close 11 0x43b9b471b174b493b17343b9b397b387b39443719740
private theorem box27689_14_gram16_checked : box27689_14_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram16_run (by decide +kernel)

private def box27689_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram15_right.bind (run row27689Orientation.signs 32 0x756276527632753276b163b932b7b39752b6b57661a5b17496a375a3a973a673b2735273a6536372763276b1b781b5715371b261a9b0b490974063b9b397b38796856185b17498b375a390a3b083a97395738573b17386b1b781957153714031a9b032a0b49098409740914043a7b397b3876185b17475a390a3b083a9738573b173a1732173a073b781a471847153714031a9b0b49032709740ba87b387a387a18775a3b083a9738173a07380739043b781537143717031))).map Grid.toRows)
private def box27689_14_gram17_run0 : Option (Grid 12) := box27689_14_gram17_run0Rows.map Grid.ofRows
private theorem box27689_14_gram17_run0_eq : (box27689_14_gram15_right.bind (run row27689Orientation.signs 32 0x756276527632753276b163b932b7b39752b6b57661a5b17496a375a3a973a673b2735273a6536372763276b1b781b5715371b261a9b0b490974063b9b397b38796856185b17498b375a390a3b083a97395738573b17386b1b781957153714031a9b032a0b49098409740914043a7b397b3876185b17475a390a3b083a9738573b173a1732173a073b781a471847153714031a9b0b49032709740ba87b387a387a18775a3b083a9738173a07380739043b781537143717031)) = box27689_14_gram17_run0 := by decide +kernel

private def box27689_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram17_run0.bind (run row27689Orientation.signs 32 0x756276527632753276b163b932b7b39752b6b57661a5b17496a375a3a973a673b2735273a6536372763276b1b781b5715371b261a9b0b490974063b9b397b38796856185b17498b375a390a3b083a97395738573b17386b1b781957153714031a9b032a0b49098409740914043a7b397b3876185b17475a3))).map Grid.toRows)
private def box27689_14_gram17_run32 : Option (Grid 12) := box27689_14_gram17_run32Rows.map Grid.ofRows
private theorem box27689_14_gram17_run32_eq : (box27689_14_gram17_run0.bind (run row27689Orientation.signs 32 0x756276527632753276b163b932b7b39752b6b57661a5b17496a375a3a973a673b2735273a6536372763276b1b781b5715371b261a9b0b490974063b9b397b38796856185b17498b375a390a3b083a97395738573b17386b1b781957153714031a9b032a0b49098409740914043a7b397b3876185b17475a3)) = box27689_14_gram17_run32 := by decide +kernel

private def box27689_14_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram17_run32.bind (run row27689Orientation.signs 28 0x756276527632753276b163b932b7b39752b6b57661a5b17496a375a3a973a673b2735273a6536372763276b1b781b5715371b261a9b0b490))).map Grid.toRows)
private def box27689_14_gram17_run64 : Option (Grid 12) := box27689_14_gram17_run64Rows.map Grid.ofRows
private theorem box27689_14_gram17_run64_eq : (box27689_14_gram17_run32.bind (run row27689Orientation.signs 28 0x756276527632753276b163b932b7b39752b6b57661a5b17496a375a3a973a673b2735273a6536372763276b1b781b5715371b261a9b0b490)) = box27689_14_gram17_run64 := by decide +kernel

private theorem box27689_14_gram17_run : box27689_14_gram15_right.bind (run row27689Orientation.signs 92 0x756276527632753276b163b932b7b39752b6b57661a5b17496a375a3a973a673b2735273a6536372763276b1b781b5715371b261a9b0b490974063b9b397b38796856185b17498b375a390a3b083a97395738573b17386b1b781957153714031a9b032a0b49098409740914043a7b397b3876185b17475a390a3b083a9738573b173a1732173a073b781a471847153714031a9b0b49032709740ba87b387a387a18775a3b083a9738173a07380739043b781537143717031) = box27689_14_gram17_run64 :=
  run_from_eq row27689Orientation.signs 32 60 0x756276527632753276b163b932b7b39752b6b57661a5b17496a375a3a973a673b2735273a6536372763276b1b781b5715371b261a9b0b490974063b9b397b38796856185b17498b375a390a3b083a97395738573b17386b1b781957153714031a9b032a0b49098409740914043a7b397b3876185b17475a390a3b083a9738573b173a1732173a073b781a471847153714031a9b0b49032709740ba87b387a387a18775a3b083a9738173a07380739043b781537143717031 box27689_14_gram17_run0_eq (run_from_eq row27689Orientation.signs 32 28 0x756276527632753276b163b932b7b39752b6b57661a5b17496a375a3a973a673b2735273a6536372763276b1b781b5715371b261a9b0b490974063b9b397b38796856185b17498b375a390a3b083a97395738573b17386b1b781957153714031a9b032a0b49098409740914043a7b397b3876185b17475a3 box27689_14_gram17_run32_eq (box27689_14_gram17_run64_eq))

def box27689_14_gram17 : Tree 12 := .close 92 0x756276527632753276b163b932b7b39752b6b57661a5b17496a375a3a973a673b2735273a6536372763276b1b781b5715371b261a9b0b490974063b9b397b38796856185b17498b375a390a3b083a97395738573b17386b1b781957153714031a9b032a0b49098409740914043a7b397b3876185b17475a390a3b083a9738573b173a1732173a073b781a471847153714031a9b0b49032709740ba87b387a387a18775a3b083a9738173a07380739043b781537143717031
private theorem box27689_14_gram17_checked : box27689_14_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram17_run (by decide +kernel)

def box27689_14_gram15 : Tree 12 := .split 33 0xb174b490b0839043403143b9b387b781b174b490b083403143b9b38786b46184b7816485b174ba73b4906481857184715471403175a3b08381738073867143717031 3 7 (49274884728658) box27689_14_gram16 box27689_14_gram17
private theorem box27689_14_gram15_checked : box27689_14_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram15_run box27689_14_gram15_left_eq box27689_14_gram15_right_eq box27689_14_gram16_checked box27689_14_gram17_checked

private def box27689_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram14_right.bind (run row27689Orientation.signs 18 0xb083403143b9b38764858573547175a364818671a4718471a1738173b073807343717031))).map Grid.toRows)
private def box27689_14_gram18_run0 : Option (Grid 12) := box27689_14_gram18_run0Rows.map Grid.ofRows
private theorem box27689_14_gram18_run0_eq : (box27689_14_gram14_right.bind (run row27689Orientation.signs 18 0xb083403143b9b38764858573547175a364818671a4718471a1738173b073807343717031)) = box27689_14_gram18_run0 := by decide +kernel

private theorem box27689_14_gram18_run : box27689_14_gram14_right.bind (run row27689Orientation.signs 18 0xb083403143b9b38764858573547175a364818671a4718471a1738173b073807343717031) = box27689_14_gram18_run0 :=
  box27689_14_gram18_run0_eq

private def box27689_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram18_run0 0 0 3 7 (49274884728658) false).map Grid.toRows)
private def box27689_14_gram18_left : Option (Grid 12) := box27689_14_gram18_leftRows.map Grid.ofRows
private theorem box27689_14_gram18_left_eq : splitChild? row27689Orientation.signs box27689_14_gram18_run0 0 0 3 7 (49274884728658) false = box27689_14_gram18_left := by decide +kernel

private def box27689_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram18_run0 0 0 3 7 (49274884728658) true).map Grid.toRows)
private def box27689_14_gram18_right : Option (Grid 12) := box27689_14_gram18_rightRows.map Grid.ofRows
private theorem box27689_14_gram18_right_eq : splitChild? row27689Orientation.signs box27689_14_gram18_run0 0 0 3 7 (49274884728658) true = box27689_14_gram18_right := by decide +kernel

private def box27689_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram18_left.bind (run row27689Orientation.signs 32 0xb17661a5b174a673a1736372763276b1b49063b99685617586b4b394b17475a398738573b173b0739043763295715371403197b032a0b4909840974063b943b99685648586b4b394618498b375a3b0838573a0739143904364819571847153414031b490327098409740914043b996b7b387a387648586b4b39475a3b08385738173807391439043537143717031b490))).map Grid.toRows)
private def box27689_14_gram19_run0 : Option (Grid 12) := box27689_14_gram19_run0Rows.map Grid.ofRows
private theorem box27689_14_gram19_run0_eq : (box27689_14_gram18_left.bind (run row27689Orientation.signs 32 0xb17661a5b174a673a1736372763276b1b49063b99685617586b4b394b17475a398738573b173b0739043763295715371403197b032a0b4909840974063b943b99685648586b4b394618498b375a3b0838573a0739143904364819571847153414031b490327098409740914043b996b7b387a387648586b4b39475a3b08385738173807391439043537143717031b490)) = box27689_14_gram19_run0 := by decide +kernel

private def box27689_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram19_run0.bind (run row27689Orientation.signs 32 0xb17661a5b174a673a1736372763276b1b49063b99685617586b4b394b17475a398738573b173b0739043763295715371403197b032a0b4909840974063b943b99685648586b4b394618498b375a3b083))).map Grid.toRows)
private def box27689_14_gram19_run32 : Option (Grid 12) := box27689_14_gram19_run32Rows.map Grid.ofRows
private theorem box27689_14_gram19_run32_eq : (box27689_14_gram19_run0.bind (run row27689Orientation.signs 32 0xb17661a5b174a673a1736372763276b1b49063b99685617586b4b394b17475a398738573b173b0739043763295715371403197b032a0b4909840974063b943b99685648586b4b394618498b375a3b083)) = box27689_14_gram19_run32 := by decide +kernel

private def box27689_14_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram19_run32.bind (run row27689Orientation.signs 8 0xb17661a5b174a673a1736372763276b1))).map Grid.toRows)
private def box27689_14_gram19_run64 : Option (Grid 12) := box27689_14_gram19_run64Rows.map Grid.ofRows
private theorem box27689_14_gram19_run64_eq : (box27689_14_gram19_run32.bind (run row27689Orientation.signs 8 0xb17661a5b174a673a1736372763276b1)) = box27689_14_gram19_run64 := by decide +kernel

private theorem box27689_14_gram19_run : box27689_14_gram18_left.bind (run row27689Orientation.signs 72 0xb17661a5b174a673a1736372763276b1b49063b99685617586b4b394b17475a398738573b173b0739043763295715371403197b032a0b4909840974063b943b99685648586b4b394618498b375a3b0838573a0739143904364819571847153414031b490327098409740914043b996b7b387a387648586b4b39475a3b08385738173807391439043537143717031b490) = box27689_14_gram19_run64 :=
  run_from_eq row27689Orientation.signs 32 40 0xb17661a5b174a673a1736372763276b1b49063b99685617586b4b394b17475a398738573b173b0739043763295715371403197b032a0b4909840974063b943b99685648586b4b394618498b375a3b0838573a0739143904364819571847153414031b490327098409740914043b996b7b387a387648586b4b39475a3b08385738173807391439043537143717031b490 box27689_14_gram19_run0_eq (run_from_eq row27689Orientation.signs 32 8 0xb17661a5b174a673a1736372763276b1b49063b99685617586b4b394b17475a398738573b173b0739043763295715371403197b032a0b4909840974063b943b99685648586b4b394618498b375a3b083 box27689_14_gram19_run32_eq (box27689_14_gram19_run64_eq))

def box27689_14_gram19 : Tree 12 := .close 72 0xb17661a5b174a673a1736372763276b1b49063b99685617586b4b394b17475a398738573b173b0739043763295715371403197b032a0b4909840974063b943b99685648586b4b394618498b375a3b0838573a0739143904364819571847153414031b490327098409740914043b996b7b387a387648586b4b39475a3b08385738173807391439043537143717031b490
private theorem box27689_14_gram19_checked : box27689_14_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram19_run (by decide +kernel)

private def box27689_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram18_right.bind (run row27689Orientation.signs 32 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9b38795b696856175b394b17497a375a3b083a97398738573b1739143904386b1b781b5719571537140317621a9b0b49098409740914084a743a7b387618586b4b3946184b17497a375a3b083a9738573b17391439043b781a47153714031a9b032a0b490a940974084a743a7b387648586b4b394b17475a3b083ba738573a1732173a0739043b7816481a4718471547153714031a9b0b490327043a7b387a387a187a087648586b4b394b17475a3b083a173817380739043537143717031b490))).map Grid.toRows)
private def box27689_14_gram20_run0 : Option (Grid 12) := box27689_14_gram20_run0Rows.map Grid.ofRows
private theorem box27689_14_gram20_run0_eq : (box27689_14_gram18_right.bind (run row27689Orientation.signs 32 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9b38795b696856175b394b17497a375a3b083a97398738573b1739143904386b1b781b5719571537140317621a9b0b49098409740914084a743a7b387618586b4b3946184b17497a375a3b083a9738573b17391439043b781a47153714031a9b032a0b490a940974084a743a7b387648586b4b394b17475a3b083ba738573a1732173a0739043b7816481a4718471547153714031a9b0b490327043a7b387a387a187a087648586b4b394b17475a3b083a173817380739043537143717031b490)) = box27689_14_gram20_run0 := by decide +kernel

private def box27689_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram20_run0.bind (run row27689Orientation.signs 32 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9b38795b696856175b394b17497a375a3b083a97398738573b1739143904386b1b781b5719571537140317621a9b0b49098409740914084a743a7b387618586b4b3946184b17497a375a3b083a9738573b17391439043b781a47153714031a9b032a0b490a940974084a743a7b387648586b4b394b17475a3b083ba738573a173))).map Grid.toRows)
private def box27689_14_gram20_run32 : Option (Grid 12) := box27689_14_gram20_run32Rows.map Grid.ofRows
private theorem box27689_14_gram20_run32_eq : (box27689_14_gram20_run0.bind (run row27689Orientation.signs 32 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9b38795b696856175b394b17497a375a3b083a97398738573b1739143904386b1b781b5719571537140317621a9b0b49098409740914084a743a7b387618586b4b3946184b17497a375a3b083a9738573b17391439043b781a47153714031a9b032a0b490a940974084a743a7b387648586b4b394b17475a3b083ba738573a173)) = box27689_14_gram20_run32 := by decide +kernel

private def box27689_14_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram20_run32.bind (run row27689Orientation.signs 32 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9b38795b696856175b394b17497a375a3b083a97398738573b1739143904386b1b781b5719571537140317621a9b0b49098409740914084a743a7b387618586b4))).map Grid.toRows)
private def box27689_14_gram20_run64 : Option (Grid 12) := box27689_14_gram20_run64Rows.map Grid.ofRows
private theorem box27689_14_gram20_run64_eq : (box27689_14_gram20_run32.bind (run row27689Orientation.signs 32 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9b38795b696856175b394b17497a375a3b083a97398738573b1739143904386b1b781b5719571537140317621a9b0b49098409740914084a743a7b387618586b4)) = box27689_14_gram20_run64 := by decide +kernel

private def box27689_14_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram20_run64.bind (run row27689Orientation.signs 32 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9))).map Grid.toRows)
private def box27689_14_gram20_run96 : Option (Grid 12) := box27689_14_gram20_run96Rows.map Grid.ofRows
private theorem box27689_14_gram20_run96_eq : (box27689_14_gram20_run64.bind (run row27689Orientation.signs 32 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9)) = box27689_14_gram20_run96 := by decide +kernel

private def box27689_14_gram20_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram20_run96.bind (run row27689Orientation.signs 32 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673))).map Grid.toRows)
private def box27689_14_gram20_run128 : Option (Grid 12) := box27689_14_gram20_run128Rows.map Grid.ofRows
private theorem box27689_14_gram20_run128_eq : (box27689_14_gram20_run96.bind (run row27689Orientation.signs 32 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673)) = box27689_14_gram20_run128 := by decide +kernel

private def box27689_14_gram20_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram20_run128.bind (run row27689Orientation.signs 1 0x40b6))).map Grid.toRows)
private def box27689_14_gram20_run160 : Option (Grid 12) := box27689_14_gram20_run160Rows.map Grid.ofRows
private theorem box27689_14_gram20_run160_eq : (box27689_14_gram20_run128.bind (run row27689Orientation.signs 1 0x40b6)) = box27689_14_gram20_run160 := by decide +kernel

private theorem box27689_14_gram20_run : box27689_14_gram18_right.bind (run row27689Orientation.signs 161 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9b38795b696856175b394b17497a375a3b083a97398738573b1739143904386b1b781b5719571537140317621a9b0b49098409740914084a743a7b387618586b4b3946184b17497a375a3b083a9738573b17391439043b781a47153714031a9b032a0b490a940974084a743a7b387648586b4b394b17475a3b083ba738573a1732173a0739043b7816481a4718471547153714031a9b0b490327043a7b387a387a187a087648586b4b394b17475a3b083a173817380739043537143717031b490) = box27689_14_gram20_run160 :=
  run_from_eq row27689Orientation.signs 32 129 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9b38795b696856175b394b17497a375a3b083a97398738573b1739143904386b1b781b5719571537140317621a9b0b49098409740914084a743a7b387618586b4b3946184b17497a375a3b083a9738573b17391439043b781a47153714031a9b032a0b490a940974084a743a7b387648586b4b394b17475a3b083ba738573a1732173a0739043b7816481a4718471547153714031a9b0b490327043a7b387a387a187a087648586b4b394b17475a3b083a173817380739043537143717031b490 box27689_14_gram20_run0_eq (run_from_eq row27689Orientation.signs 32 97 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9b38795b696856175b394b17497a375a3b083a97398738573b1739143904386b1b781b5719571537140317621a9b0b49098409740914084a743a7b387618586b4b3946184b17497a375a3b083a9738573b17391439043b781a47153714031a9b032a0b490a940974084a743a7b387648586b4b394b17475a3b083ba738573a173 box27689_14_gram20_run32_eq (run_from_eq row27689Orientation.signs 32 65 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9b38795b696856175b394b17497a375a3b083a97398738573b1739143904386b1b781b5719571537140317621a9b0b49098409740914084a743a7b387618586b4 box27689_14_gram20_run64_eq (run_from_eq row27689Orientation.signs 32 33 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9 box27689_14_gram20_run96_eq (run_from_eq row27689Orientation.signs 32 1 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673 box27689_14_gram20_run128_eq (box27689_14_gram20_run160_eq)))))

def box27689_14_gram20 : Tree 12 := .close 161 0x40b6b0846493807363726072706276b1b49063b9b176b07661a5b394b174b0836083a673967363726072763286b176b1b781b49063b96175b394b17497a3b0839673b1736372b072763276b1b781b261a9b0b49063b9b38796856175b394b17497a375a3b083a9739873b173763286b176b1b78195715371a9b0b4909840974063b9b38795b696856175b394b17497a375a3b083a97398738573b1739143904386b1b781b5719571537140317621a9b0b49098409740914084a743a7b387618586b4b3946184b17497a375a3b083a9738573b17391439043b781a47153714031a9b032a0b490a940974084a743a7b387648586b4b394b17475a3b083ba738573a1732173a0739043b7816481a4718471547153714031a9b0b490327043a7b387a387a187a087648586b4b394b17475a3b083a173817380739043537143717031b490
private theorem box27689_14_gram20_checked : box27689_14_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram20_run (by decide +kernel)

def box27689_14_gram18 : Tree 12 := .split 18 0xb083403143b9b38764858573547175a364818671a4718471a1738173b073807343717031 3 7 (49274884728658) box27689_14_gram19 box27689_14_gram20
private theorem box27689_14_gram18_checked : box27689_14_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram18_run box27689_14_gram18_left_eq box27689_14_gram18_right_eq box27689_14_gram19_checked box27689_14_gram20_checked

def box27689_14_gram14 : Tree 12 := .split 2 0x97b4a387 1 7 (-82842013571265) box27689_14_gram15 box27689_14_gram18
private theorem box27689_14_gram14_checked : box27689_14_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram14_run box27689_14_gram14_left_eq box27689_14_gram14_right_eq box27689_14_gram15_checked box27689_14_gram18_checked

def box27689_14_gram12 : Tree 12 := .split 4 0xb493a07243717031 3 7 (43755762762663) box27689_14_gram13 box27689_14_gram14
private theorem box27689_14_gram12_checked : box27689_14_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram12_run box27689_14_gram12_left_eq box27689_14_gram12_right_eq box27689_14_gram13_checked box27689_14_gram14_checked

def box27689_14_gram6 : Tree 12 := .split 7 0xb49343519541b0835471b38775a3 1 7 (-93654743833776) box27689_14_gram7 box27689_14_gram12
theorem box27689_14_gram6_checked : box27689_14_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram6_run box27689_14_gram6_left_eq box27689_14_gram6_right_eq box27689_14_gram7_checked box27689_14_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
