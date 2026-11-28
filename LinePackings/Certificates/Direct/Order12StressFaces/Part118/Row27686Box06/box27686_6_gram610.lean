module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram609_left.bind (run row27686Orientation.signs 5 0xa9414375a47154717031))).map Grid.toRows)
private def box27686_6_gram610_run0 : Option (Grid 12) := box27686_6_gram610_run0Rows.map Grid.ofRows
private theorem box27686_6_gram610_run0_eq : (box27686_6_gram609_left.bind (run row27686Orientation.signs 5 0xa9414375a47154717031)) = box27686_6_gram610_run0 := by decide +kernel

private theorem box27686_6_gram610_run : box27686_6_gram609_left.bind (run row27686Orientation.signs 5 0xa9414375a47154717031) = box27686_6_gram610_run0 :=
  box27686_6_gram610_run0_eq

private def box27686_6_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram610_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram610_left : Option (Grid 12) := box27686_6_gram610_leftRows.map Grid.ofRows
private theorem box27686_6_gram610_left_eq : splitChild? row27686Orientation.signs box27686_6_gram610_run0 0 0 1 10 (134486167441727) false = box27686_6_gram610_left := by decide +kernel

private def box27686_6_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram610_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram610_right : Option (Grid 12) := box27686_6_gram610_rightRows.map Grid.ofRows
private theorem box27686_6_gram610_right_eq : splitChild? row27686Orientation.signs box27686_6_gram610_run0 0 0 1 10 (134486167441727) true = box27686_6_gram610_right := by decide +kernel

private def box27686_6_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram610_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_6_gram611_run0 : Option (Grid 12) := box27686_6_gram611_run0Rows.map Grid.ofRows
private theorem box27686_6_gram611_run0_eq : (box27686_6_gram610_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_6_gram611_run0 := by decide +kernel

private theorem box27686_6_gram611_run : box27686_6_gram610_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_6_gram611_run0 :=
  box27686_6_gram611_run0_eq

private def box27686_6_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram611_run0 0 0 3 7 (23933542475792) false).map Grid.toRows)
private def box27686_6_gram611_left : Option (Grid 12) := box27686_6_gram611_leftRows.map Grid.ofRows
private theorem box27686_6_gram611_left_eq : splitChild? row27686Orientation.signs box27686_6_gram611_run0 0 0 3 7 (23933542475792) false = box27686_6_gram611_left := by decide +kernel

private def box27686_6_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram611_run0 0 0 3 7 (23933542475792) true).map Grid.toRows)
private def box27686_6_gram611_right : Option (Grid 12) := box27686_6_gram611_rightRows.map Grid.ofRows
private theorem box27686_6_gram611_right_eq : splitChild? row27686Orientation.signs box27686_6_gram611_run0 0 0 3 7 (23933542475792) true = box27686_6_gram611_right := by decide +kernel

private theorem box27686_6_gram612_run : box27686_6_gram611_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram611_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram611_left

private def box27686_6_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram611_left 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram612_left : Option (Grid 12) := box27686_6_gram612_leftRows.map Grid.ofRows
private theorem box27686_6_gram612_left_eq : splitChild? row27686Orientation.signs box27686_6_gram611_left 0 0 1 7 (-99188796756202) false = box27686_6_gram612_left := by decide +kernel

private def box27686_6_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram611_left 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram612_right : Option (Grid 12) := box27686_6_gram612_rightRows.map Grid.ofRows
private theorem box27686_6_gram612_right_eq : splitChild? row27686Orientation.signs box27686_6_gram611_left 0 0 1 7 (-99188796756202) true = box27686_6_gram612_right := by decide +kernel

private def box27686_6_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram612_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_6_gram613_run0 : Option (Grid 12) := box27686_6_gram613_run0Rows.map Grid.ofRows
private theorem box27686_6_gram613_run0_eq : (box27686_6_gram612_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031)) = box27686_6_gram613_run0 := by decide +kernel

private theorem box27686_6_gram613_run : box27686_6_gram612_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031) = box27686_6_gram613_run0 :=
  box27686_6_gram613_run0_eq

def box27686_6_gram613 : Tree 12 := .close 12 0xa094a983a3414031981080a3a0739143a471a37143717031
private theorem box27686_6_gram613_checked : box27686_6_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram612_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram613_run (by decide +kernel)

private def box27686_6_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram612_right.bind (run row27686Orientation.signs 17 0x40a880a4a0948493a983a0738073809198719731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_6_gram614_run0 : Option (Grid 12) := box27686_6_gram614_run0Rows.map Grid.ofRows
private theorem box27686_6_gram614_run0_eq : (box27686_6_gram612_right.bind (run row27686Orientation.signs 17 0x40a880a4a0948493a983a0738073809198719731403187a39143a471a37143717031)) = box27686_6_gram614_run0 := by decide +kernel

private theorem box27686_6_gram614_run : box27686_6_gram612_right.bind (run row27686Orientation.signs 17 0x40a880a4a0948493a983a0738073809198719731403187a39143a471a37143717031) = box27686_6_gram614_run0 :=
  box27686_6_gram614_run0_eq

def box27686_6_gram614 : Tree 12 := .close 17 0x40a880a4a0948493a983a0738073809198719731403187a39143a471a37143717031
private theorem box27686_6_gram614_checked : box27686_6_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram612_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram614_run (by decide +kernel)

def box27686_6_gram612 : Tree 12 := .split 0 0x0 1 7 (-99188796756202) box27686_6_gram613 box27686_6_gram614
private theorem box27686_6_gram612_checked : box27686_6_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram611_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram612_run box27686_6_gram612_left_eq box27686_6_gram612_right_eq box27686_6_gram613_checked box27686_6_gram614_checked

private def box27686_6_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram611_right.bind (run row27686Orientation.signs 32 0x9174819397839873917387a187a38193978398739173a341a490917487a3a9839783a341a49087a3a983a073a341a490984084a78793a98398a08073a341a490a94087a3a983a073a341a490a9839840849398719740843080739741a940914087a3a073a34140319143a37143717031))).map Grid.toRows)
private def box27686_6_gram615_run0 : Option (Grid 12) := box27686_6_gram615_run0Rows.map Grid.ofRows
private theorem box27686_6_gram615_run0_eq : (box27686_6_gram611_right.bind (run row27686Orientation.signs 32 0x9174819397839873917387a187a38193978398739173a341a490917487a3a9839783a341a49087a3a983a073a341a490984084a78793a98398a08073a341a490a94087a3a983a073a341a490a9839840849398719740843080739741a940914087a3a073a34140319143a37143717031)) = box27686_6_gram615_run0 := by decide +kernel

private def box27686_6_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram615_run0.bind (run row27686Orientation.signs 24 0x9174819397839873917387a187a38193978398739173a341a490917487a3a9839783a341a49087a3a983a073a341a490))).map Grid.toRows)
private def box27686_6_gram615_run32 : Option (Grid 12) := box27686_6_gram615_run32Rows.map Grid.ofRows
private theorem box27686_6_gram615_run32_eq : (box27686_6_gram615_run0.bind (run row27686Orientation.signs 24 0x9174819397839873917387a187a38193978398739173a341a490917487a3a9839783a341a49087a3a983a073a341a490)) = box27686_6_gram615_run32 := by decide +kernel

private theorem box27686_6_gram615_run : box27686_6_gram611_right.bind (run row27686Orientation.signs 56 0x9174819397839873917387a187a38193978398739173a341a490917487a3a9839783a341a49087a3a983a073a341a490984084a78793a98398a08073a341a490a94087a3a983a073a341a490a9839840849398719740843080739741a940914087a3a073a34140319143a37143717031) = box27686_6_gram615_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x9174819397839873917387a187a38193978398739173a341a490917487a3a9839783a341a49087a3a983a073a341a490984084a78793a98398a08073a341a490a94087a3a983a073a341a490a9839840849398719740843080739741a940914087a3a073a34140319143a37143717031 box27686_6_gram615_run0_eq (box27686_6_gram615_run32_eq)

private def box27686_6_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram615_run32 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram615_left : Option (Grid 12) := box27686_6_gram615_leftRows.map Grid.ofRows
private theorem box27686_6_gram615_left_eq : splitChild? row27686Orientation.signs box27686_6_gram615_run32 0 0 1 7 (-99188796756202) false = box27686_6_gram615_left := by decide +kernel

private def box27686_6_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram615_run32 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram615_right : Option (Grid 12) := box27686_6_gram615_rightRows.map Grid.ofRows
private theorem box27686_6_gram615_right_eq : splitChild? row27686Orientation.signs box27686_6_gram615_run32 0 0 1 7 (-99188796756202) true = box27686_6_gram615_right := by decide +kernel

private def box27686_6_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram615_left.bind (run row27686Orientation.signs 4 0x8174849387a14371))).map Grid.toRows)
private def box27686_6_gram616_run0 : Option (Grid 12) := box27686_6_gram616_run0Rows.map Grid.ofRows
private theorem box27686_6_gram616_run0_eq : (box27686_6_gram615_left.bind (run row27686Orientation.signs 4 0x8174849387a14371)) = box27686_6_gram616_run0 := by decide +kernel

private theorem box27686_6_gram616_run : box27686_6_gram615_left.bind (run row27686Orientation.signs 4 0x8174849387a14371) = box27686_6_gram616_run0 :=
  box27686_6_gram616_run0_eq

def box27686_6_gram616 : Tree 12 := .close 4 0x8174849387a14371
private theorem box27686_6_gram616_checked : box27686_6_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram615_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram616_run (by decide +kernel)

private def box27686_6_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram615_right.bind (run row27686Orientation.signs 10 0xa0848493a0839873807387a18091a471a3714371))).map Grid.toRows)
private def box27686_6_gram617_run0 : Option (Grid 12) := box27686_6_gram617_run0Rows.map Grid.ofRows
private theorem box27686_6_gram617_run0_eq : (box27686_6_gram615_right.bind (run row27686Orientation.signs 10 0xa0848493a0839873807387a18091a471a3714371)) = box27686_6_gram617_run0 := by decide +kernel

private theorem box27686_6_gram617_run : box27686_6_gram615_right.bind (run row27686Orientation.signs 10 0xa0848493a0839873807387a18091a471a3714371) = box27686_6_gram617_run0 :=
  box27686_6_gram617_run0_eq

def box27686_6_gram617 : Tree 12 := .close 10 0xa0848493a0839873807387a18091a471a3714371
private theorem box27686_6_gram617_checked : box27686_6_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram615_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram617_run (by decide +kernel)

def box27686_6_gram615 : Tree 12 := .split 56 0x9174819397839873917387a187a38193978398739173a341a490917487a3a9839783a341a49087a3a983a073a341a490984084a78793a98398a08073a341a490a94087a3a983a073a341a490a9839840849398719740843080739741a940914087a3a073a34140319143a37143717031 1 7 (-99188796756202) box27686_6_gram616 box27686_6_gram617
private theorem box27686_6_gram615_checked : box27686_6_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram611_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram615_run box27686_6_gram615_left_eq box27686_6_gram615_right_eq box27686_6_gram616_checked box27686_6_gram617_checked

def box27686_6_gram611 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (23933542475792) box27686_6_gram612 box27686_6_gram615
private theorem box27686_6_gram611_checked : box27686_6_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram610_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram611_run box27686_6_gram611_left_eq box27686_6_gram611_right_eq box27686_6_gram612_checked box27686_6_gram615_checked

private def box27686_6_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram610_right.bind (run row27686Orientation.signs 2 0xa0515073))).map Grid.toRows)
private def box27686_6_gram618_run0 : Option (Grid 12) := box27686_6_gram618_run0Rows.map Grid.ofRows
private theorem box27686_6_gram618_run0_eq : (box27686_6_gram610_right.bind (run row27686Orientation.signs 2 0xa0515073)) = box27686_6_gram618_run0 := by decide +kernel

private theorem box27686_6_gram618_run : box27686_6_gram610_right.bind (run row27686Orientation.signs 2 0xa0515073) = box27686_6_gram618_run0 :=
  box27686_6_gram618_run0_eq

private def box27686_6_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram618_run0 0 0 3 7 (23933542475792) false).map Grid.toRows)
private def box27686_6_gram618_left : Option (Grid 12) := box27686_6_gram618_leftRows.map Grid.ofRows
private theorem box27686_6_gram618_left_eq : splitChild? row27686Orientation.signs box27686_6_gram618_run0 0 0 3 7 (23933542475792) false = box27686_6_gram618_left := by decide +kernel

private def box27686_6_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram618_run0 0 0 3 7 (23933542475792) true).map Grid.toRows)
private def box27686_6_gram618_right : Option (Grid 12) := box27686_6_gram618_rightRows.map Grid.ofRows
private theorem box27686_6_gram618_right_eq : splitChild? row27686Orientation.signs box27686_6_gram618_run0 0 0 3 7 (23933542475792) true = box27686_6_gram618_right := by decide +kernel

private def box27686_6_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram618_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_6_gram619_run0 : Option (Grid 12) := box27686_6_gram619_run0Rows.map Grid.ofRows
private theorem box27686_6_gram619_run0_eq : (box27686_6_gram618_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_6_gram619_run0 := by decide +kernel

private theorem box27686_6_gram619_run : box27686_6_gram618_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_6_gram619_run0 :=
  box27686_6_gram619_run0_eq

private def box27686_6_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram619_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram619_left : Option (Grid 12) := box27686_6_gram619_leftRows.map Grid.ofRows
private theorem box27686_6_gram619_left_eq : splitChild? row27686Orientation.signs box27686_6_gram619_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram619_left := by decide +kernel

private def box27686_6_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram619_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram619_right : Option (Grid 12) := box27686_6_gram619_rightRows.map Grid.ofRows
private theorem box27686_6_gram619_right_eq : splitChild? row27686Orientation.signs box27686_6_gram619_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram619_right := by decide +kernel

private def box27686_6_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram619_left.bind (run row27686Orientation.signs 28 0xa940b398b783987397409073a05150319840974084a787a387938493807398715371a34140313270974087a375a1a471a371437197417031))).map Grid.toRows)
private def box27686_6_gram620_run0 : Option (Grid 12) := box27686_6_gram620_run0Rows.map Grid.ofRows
private theorem box27686_6_gram620_run0_eq : (box27686_6_gram619_left.bind (run row27686Orientation.signs 28 0xa940b398b783987397409073a05150319840974084a787a387938493807398715371a34140313270974087a375a1a471a371437197417031)) = box27686_6_gram620_run0 := by decide +kernel

private theorem box27686_6_gram620_run : box27686_6_gram619_left.bind (run row27686Orientation.signs 28 0xa940b398b783987397409073a05150319840974084a787a387938493807398715371a34140313270974087a375a1a471a371437197417031) = box27686_6_gram620_run0 :=
  box27686_6_gram620_run0_eq

private def box27686_6_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram620_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram620_left : Option (Grid 12) := box27686_6_gram620_leftRows.map Grid.ofRows
private theorem box27686_6_gram620_left_eq : splitChild? row27686Orientation.signs box27686_6_gram620_run0 0 0 1 10 (146251957670235) false = box27686_6_gram620_left := by decide +kernel

private def box27686_6_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram620_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram620_right : Option (Grid 12) := box27686_6_gram620_rightRows.map Grid.ofRows
private theorem box27686_6_gram620_right_eq : splitChild? row27686Orientation.signs box27686_6_gram620_run0 0 0 1 10 (146251957670235) true = box27686_6_gram620_right := by decide +kernel

private def box27686_6_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram620_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_6_gram621_run0 : Option (Grid 12) := box27686_6_gram621_run0Rows.map Grid.ofRows
private theorem box27686_6_gram621_run0_eq : (box27686_6_gram620_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_6_gram621_run0 := by decide +kernel

private theorem box27686_6_gram621_run : box27686_6_gram620_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_6_gram621_run0 :=
  box27686_6_gram621_run0_eq

def box27686_6_gram621 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_6_gram621_checked : box27686_6_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram620_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram621_run (by decide +kernel)

private def box27686_6_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram620_right.bind (run row27686Orientation.signs 9 0x52b6b2a3b573a2735273b3a9b794a983a341))).map Grid.toRows)
private def box27686_6_gram622_run0 : Option (Grid 12) := box27686_6_gram622_run0Rows.map Grid.ofRows
private theorem box27686_6_gram622_run0_eq : (box27686_6_gram620_right.bind (run row27686Orientation.signs 9 0x52b6b2a3b573a2735273b3a9b794a983a341)) = box27686_6_gram622_run0 := by decide +kernel

private theorem box27686_6_gram622_run : box27686_6_gram620_right.bind (run row27686Orientation.signs 9 0x52b6b2a3b573a2735273b3a9b794a983a341) = box27686_6_gram622_run0 :=
  box27686_6_gram622_run0_eq

def box27686_6_gram622 : Tree 12 := .close 9 0x52b6b2a3b573a2735273b3a9b794a983a341
private theorem box27686_6_gram622_checked : box27686_6_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram620_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram622_run (by decide +kernel)

def box27686_6_gram620 : Tree 12 := .split 28 0xa940b398b783987397409073a05150319840974084a787a387938493807398715371a34140313270974087a375a1a471a371437197417031 1 10 (146251957670235) box27686_6_gram621 box27686_6_gram622
private theorem box27686_6_gram620_checked : box27686_6_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram619_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram620_run box27686_6_gram620_left_eq box27686_6_gram620_right_eq box27686_6_gram621_checked box27686_6_gram622_checked

private def box27686_6_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram619_right.bind (run row27686Orientation.signs 20 0x87938493a940984084a78793849380739871974087a32173a07340313270a471a371437197417031))).map Grid.toRows)
private def box27686_6_gram623_run0 : Option (Grid 12) := box27686_6_gram623_run0Rows.map Grid.ofRows
private theorem box27686_6_gram623_run0_eq : (box27686_6_gram619_right.bind (run row27686Orientation.signs 20 0x87938493a940984084a78793849380739871974087a32173a07340313270a471a371437197417031)) = box27686_6_gram623_run0 := by decide +kernel

private theorem box27686_6_gram623_run : box27686_6_gram619_right.bind (run row27686Orientation.signs 20 0x87938493a940984084a78793849380739871974087a32173a07340313270a471a371437197417031) = box27686_6_gram623_run0 :=
  box27686_6_gram623_run0_eq

private def box27686_6_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram623_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram623_left : Option (Grid 12) := box27686_6_gram623_leftRows.map Grid.ofRows
private theorem box27686_6_gram623_left_eq : splitChild? row27686Orientation.signs box27686_6_gram623_run0 0 0 1 10 (146251957670235) false = box27686_6_gram623_left := by decide +kernel

private def box27686_6_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram623_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram623_right : Option (Grid 12) := box27686_6_gram623_rightRows.map Grid.ofRows
private theorem box27686_6_gram623_right_eq : splitChild? row27686Orientation.signs box27686_6_gram623_run0 0 0 1 10 (146251957670235) true = box27686_6_gram623_right := by decide +kernel

private def box27686_6_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram623_left.bind (run row27686Orientation.signs 14 0xa094a084a9838073a341a49084a787a390a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_6_gram624_run0 : Option (Grid 12) := box27686_6_gram624_run0Rows.map Grid.ofRows
private theorem box27686_6_gram624_run0_eq : (box27686_6_gram623_left.bind (run row27686Orientation.signs 14 0xa094a084a9838073a341a49084a787a390a3a983a073a471a371a341)) = box27686_6_gram624_run0 := by decide +kernel

private theorem box27686_6_gram624_run : box27686_6_gram623_left.bind (run row27686Orientation.signs 14 0xa094a084a9838073a341a49084a787a390a3a983a073a471a371a341) = box27686_6_gram624_run0 :=
  box27686_6_gram624_run0_eq

def box27686_6_gram624 : Tree 12 := .close 14 0xa094a084a9838073a341a49084a787a390a3a983a073a471a371a341
private theorem box27686_6_gram624_checked : box27686_6_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram623_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram624_run (by decide +kernel)

private def box27686_6_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram623_right.bind (run row27686Orientation.signs 32 0x76a3a693769363727691967176216321a94096b861a59873917376a2a0515031a62186219740914061a597a387a390a3a983a2738273a0735371a051a341a62161a5a67587a3a273507375a1a471a341))).map Grid.toRows)
private def box27686_6_gram625_run0 : Option (Grid 12) := box27686_6_gram625_run0Rows.map Grid.ofRows
private theorem box27686_6_gram625_run0_eq : (box27686_6_gram623_right.bind (run row27686Orientation.signs 32 0x76a3a693769363727691967176216321a94096b861a59873917376a2a0515031a62186219740914061a597a387a390a3a983a2738273a0735371a051a341a62161a5a67587a3a273507375a1a471a341)) = box27686_6_gram625_run0 := by decide +kernel

private def box27686_6_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram625_run0.bind (run row27686Orientation.signs 8 0x76a3a693769363727691967176216321))).map Grid.toRows)
private def box27686_6_gram625_run32 : Option (Grid 12) := box27686_6_gram625_run32Rows.map Grid.ofRows
private theorem box27686_6_gram625_run32_eq : (box27686_6_gram625_run0.bind (run row27686Orientation.signs 8 0x76a3a693769363727691967176216321)) = box27686_6_gram625_run32 := by decide +kernel

private theorem box27686_6_gram625_run : box27686_6_gram623_right.bind (run row27686Orientation.signs 40 0x76a3a693769363727691967176216321a94096b861a59873917376a2a0515031a62186219740914061a597a387a390a3a983a2738273a0735371a051a341a62161a5a67587a3a273507375a1a471a341) = box27686_6_gram625_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x76a3a693769363727691967176216321a94096b861a59873917376a2a0515031a62186219740914061a597a387a390a3a983a2738273a0735371a051a341a62161a5a67587a3a273507375a1a471a341 box27686_6_gram625_run0_eq (box27686_6_gram625_run32_eq)

def box27686_6_gram625 : Tree 12 := .close 40 0x76a3a693769363727691967176216321a94096b861a59873917376a2a0515031a62186219740914061a597a387a390a3a983a2738273a0735371a051a341a62161a5a67587a3a273507375a1a471a341
private theorem box27686_6_gram625_checked : box27686_6_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram623_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram625_run (by decide +kernel)

def box27686_6_gram623 : Tree 12 := .split 20 0x87938493a940984084a78793849380739871974087a32173a07340313270a471a371437197417031 1 10 (146251957670235) box27686_6_gram624 box27686_6_gram625
private theorem box27686_6_gram623_checked : box27686_6_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram619_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram623_run box27686_6_gram623_left_eq box27686_6_gram623_right_eq box27686_6_gram624_checked box27686_6_gram625_checked

def box27686_6_gram619 : Tree 12 := .split 2 0x91434371 1 7 (-99188796756202) box27686_6_gram620 box27686_6_gram623
private theorem box27686_6_gram619_checked : box27686_6_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram618_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram619_run box27686_6_gram619_left_eq box27686_6_gram619_right_eq box27686_6_gram620_checked box27686_6_gram623_checked

private def box27686_6_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram618_right.bind (run row27686Orientation.signs 5 0x97314031917391434371))).map Grid.toRows)
private def box27686_6_gram626_run0 : Option (Grid 12) := box27686_6_gram626_run0Rows.map Grid.ofRows
private theorem box27686_6_gram626_run0_eq : (box27686_6_gram618_right.bind (run row27686Orientation.signs 5 0x97314031917391434371)) = box27686_6_gram626_run0 := by decide +kernel

private theorem box27686_6_gram626_run : box27686_6_gram618_right.bind (run row27686Orientation.signs 5 0x97314031917391434371) = box27686_6_gram626_run0 :=
  box27686_6_gram626_run0_eq

private def box27686_6_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram626_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram626_left : Option (Grid 12) := box27686_6_gram626_leftRows.map Grid.ofRows
private theorem box27686_6_gram626_left_eq : splitChild? row27686Orientation.signs box27686_6_gram626_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram626_left := by decide +kernel

private def box27686_6_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram626_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram626_right : Option (Grid 12) := box27686_6_gram626_rightRows.map Grid.ofRows
private theorem box27686_6_gram626_right_eq : splitChild? row27686Orientation.signs box27686_6_gram626_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram626_right := by decide +kernel

private def box27686_6_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram626_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b781b3a9b3988793b193a9839873a9409840974084a7b79497a387a38493a9835273a07390738073809198715371a34140313270a940974087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram627_run0 : Option (Grid 12) := box27686_6_gram627_run0Rows.map Grid.ofRows
private theorem box27686_6_gram627_run0_eq : (box27686_6_gram626_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b781b3a9b3988793b193a9839873a9409840974084a7b79497a387a38493a9835273a07390738073809198715371a34140313270a940974087a3914375a1a471a37143717031)) = box27686_6_gram627_run0 := by decide +kernel

private def box27686_6_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram627_run0.bind (run row27686Orientation.signs 7 0x52b6b2a3b573a273b781b3a9b398))).map Grid.toRows)
private def box27686_6_gram627_run32 : Option (Grid 12) := box27686_6_gram627_run32Rows.map Grid.ofRows
private theorem box27686_6_gram627_run32_eq : (box27686_6_gram627_run0.bind (run row27686Orientation.signs 7 0x52b6b2a3b573a273b781b3a9b398)) = box27686_6_gram627_run32 := by decide +kernel

private theorem box27686_6_gram627_run : box27686_6_gram626_left.bind (run row27686Orientation.signs 39 0x52b6b2a3b573a273b781b3a9b3988793b193a9839873a9409840974084a7b79497a387a38493a9835273a07390738073809198715371a34140313270a940974087a3914375a1a471a37143717031) = box27686_6_gram627_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b2a3b573a273b781b3a9b3988793b193a9839873a9409840974084a7b79497a387a38493a9835273a07390738073809198715371a34140313270a940974087a3914375a1a471a37143717031 box27686_6_gram627_run0_eq (box27686_6_gram627_run32_eq)

def box27686_6_gram627 : Tree 12 := .close 39 0x52b6b2a3b573a273b781b3a9b3988793b193a9839873a9409840974084a7b79497a387a38493a9835273a07390738073809198715371a34140313270a940974087a3914375a1a471a37143717031
private theorem box27686_6_gram627_checked : box27686_6_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram627_run (by decide +kernel)

private def box27686_6_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram626_right.bind (run row27686Orientation.signs 18 0xa940984084a787938493927321738073987140313270974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_6_gram628_run0 : Option (Grid 12) := box27686_6_gram628_run0Rows.map Grid.ofRows
private theorem box27686_6_gram628_run0_eq : (box27686_6_gram626_right.bind (run row27686Orientation.signs 18 0xa940984084a787938493927321738073987140313270974087a39143a471a37143717031)) = box27686_6_gram628_run0 := by decide +kernel

private theorem box27686_6_gram628_run : box27686_6_gram626_right.bind (run row27686Orientation.signs 18 0xa940984084a787938493927321738073987140313270974087a39143a471a37143717031) = box27686_6_gram628_run0 :=
  box27686_6_gram628_run0_eq

private def box27686_6_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram628_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram628_left : Option (Grid 12) := box27686_6_gram628_leftRows.map Grid.ofRows
private theorem box27686_6_gram628_left_eq : splitChild? row27686Orientation.signs box27686_6_gram628_run0 0 0 1 10 (146251957670235) false = box27686_6_gram628_left := by decide +kernel

private def box27686_6_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram628_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram628_right : Option (Grid 12) := box27686_6_gram628_rightRows.map Grid.ofRows
private theorem box27686_6_gram628_right_eq : splitChild? row27686Orientation.signs box27686_6_gram628_run0 0 0 1 10 (146251957670235) true = box27686_6_gram628_right := by decide +kernel

private def box27686_6_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram628_left.bind (run row27686Orientation.signs 8 0xa09490a3a983a073a471a371a051a341))).map Grid.toRows)
private def box27686_6_gram629_run0 : Option (Grid 12) := box27686_6_gram629_run0Rows.map Grid.ofRows
private theorem box27686_6_gram629_run0_eq : (box27686_6_gram628_left.bind (run row27686Orientation.signs 8 0xa09490a3a983a073a471a371a051a341)) = box27686_6_gram629_run0 := by decide +kernel

private theorem box27686_6_gram629_run : box27686_6_gram628_left.bind (run row27686Orientation.signs 8 0xa09490a3a983a073a471a371a051a341) = box27686_6_gram629_run0 :=
  box27686_6_gram629_run0_eq

def box27686_6_gram629 : Tree 12 := .close 8 0xa09490a3a983a073a471a371a051a341
private theorem box27686_6_gram629_checked : box27686_6_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram628_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram629_run (by decide +kernel)

private def box27686_6_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram628_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b265b2a3b193b573b792a6219740b3a9b39861a5b794a9839873a273a341a62192a0a94061a5917497a387a392a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_6_gram630_run0 : Option (Grid 12) := box27686_6_gram630_run0Rows.map Grid.ofRows
private theorem box27686_6_gram630_run0_eq : (box27686_6_gram628_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b265b2a3b193b573b792a6219740b3a9b39861a5b794a9839873a273a341a62192a0a94061a5917497a387a392a390a3a983a2735273a07375a1a471a051a341)) = box27686_6_gram630_run0 := by decide +kernel

private def box27686_6_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram630_run0.bind (run row27686Orientation.signs 4 0x21b6b1a561a5ba65))).map Grid.toRows)
private def box27686_6_gram630_run32 : Option (Grid 12) := box27686_6_gram630_run32Rows.map Grid.ofRows
private theorem box27686_6_gram630_run32_eq : (box27686_6_gram630_run0.bind (run row27686Orientation.signs 4 0x21b6b1a561a5ba65)) = box27686_6_gram630_run32 := by decide +kernel

private theorem box27686_6_gram630_run : box27686_6_gram628_right.bind (run row27686Orientation.signs 36 0x21b6b1a561a5ba65b265b2a3b193b573b792a6219740b3a9b39861a5b794a9839873a273a341a62192a0a94061a5917497a387a392a390a3a983a2735273a07375a1a471a051a341) = box27686_6_gram630_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x21b6b1a561a5ba65b265b2a3b193b573b792a6219740b3a9b39861a5b794a9839873a273a341a62192a0a94061a5917497a387a392a390a3a983a2735273a07375a1a471a051a341 box27686_6_gram630_run0_eq (box27686_6_gram630_run32_eq)

def box27686_6_gram630 : Tree 12 := .close 36 0x21b6b1a561a5ba65b265b2a3b193b573b792a6219740b3a9b39861a5b794a9839873a273a341a62192a0a94061a5917497a387a392a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_6_gram630_checked : box27686_6_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram628_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram630_run (by decide +kernel)

def box27686_6_gram628 : Tree 12 := .split 18 0xa940984084a787938493927321738073987140313270974087a39143a471a37143717031 1 10 (146251957670235) box27686_6_gram629 box27686_6_gram630
private theorem box27686_6_gram628_checked : box27686_6_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram626_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram628_run box27686_6_gram628_left_eq box27686_6_gram628_right_eq box27686_6_gram629_checked box27686_6_gram630_checked

def box27686_6_gram626 : Tree 12 := .split 5 0x97314031917391434371 1 7 (-99188796756202) box27686_6_gram627 box27686_6_gram628
private theorem box27686_6_gram626_checked : box27686_6_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram618_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram626_run box27686_6_gram626_left_eq box27686_6_gram626_right_eq box27686_6_gram627_checked box27686_6_gram628_checked

def box27686_6_gram618 : Tree 12 := .split 2 0xa0515073 3 7 (23933542475792) box27686_6_gram619 box27686_6_gram626
private theorem box27686_6_gram618_checked : box27686_6_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram610_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram618_run box27686_6_gram618_left_eq box27686_6_gram618_right_eq box27686_6_gram619_checked box27686_6_gram626_checked

def box27686_6_gram610 : Tree 12 := .split 5 0xa9414375a47154717031 1 10 (134486167441727) box27686_6_gram611 box27686_6_gram618
theorem box27686_6_gram610_checked : box27686_6_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram609_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram610_run box27686_6_gram610_left_eq box27686_6_gram610_right_eq box27686_6_gram611_checked box27686_6_gram618_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
