module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram601_right.bind (run row27686Orientation.signs 5 0x21732130321021302173))).map Grid.toRows)
private def box27686_2_gram611_run0 : Option (Grid 12) := box27686_2_gram611_run0Rows.map Grid.ofRows
private theorem box27686_2_gram611_run0_eq : (box27686_2_gram601_right.bind (run row27686Orientation.signs 5 0x21732130321021302173)) = box27686_2_gram611_run0 := by decide +kernel

private theorem box27686_2_gram611_run : box27686_2_gram601_right.bind (run row27686Orientation.signs 5 0x21732130321021302173) = box27686_2_gram611_run0 :=
  box27686_2_gram611_run0_eq

private def box27686_2_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram611_run0 0 0 1 7 (-38388397075799) false).map Grid.toRows)
private def box27686_2_gram611_left : Option (Grid 12) := box27686_2_gram611_leftRows.map Grid.ofRows
private theorem box27686_2_gram611_left_eq : splitChild? row27686Orientation.signs box27686_2_gram611_run0 0 0 1 7 (-38388397075799) false = box27686_2_gram611_left := by decide +kernel

private def box27686_2_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram611_run0 0 0 1 7 (-38388397075799) true).map Grid.toRows)
private def box27686_2_gram611_right : Option (Grid 12) := box27686_2_gram611_rightRows.map Grid.ofRows
private theorem box27686_2_gram611_right_eq : splitChild? row27686Orientation.signs box27686_2_gram611_run0 0 0 1 7 (-38388397075799) true = box27686_2_gram611_right := by decide +kernel

private def box27686_2_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram611_left.bind (run row27686Orientation.signs 8 0x9541547121303210217375a121303210))).map Grid.toRows)
private def box27686_2_gram612_run0 : Option (Grid 12) := box27686_2_gram612_run0Rows.map Grid.ofRows
private theorem box27686_2_gram612_run0_eq : (box27686_2_gram611_left.bind (run row27686Orientation.signs 8 0x9541547121303210217375a121303210)) = box27686_2_gram612_run0 := by decide +kernel

private theorem box27686_2_gram612_run : box27686_2_gram611_left.bind (run row27686Orientation.signs 8 0x9541547121303210217375a121303210) = box27686_2_gram612_run0 :=
  box27686_2_gram612_run0_eq

private def box27686_2_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram612_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram612_left : Option (Grid 12) := box27686_2_gram612_leftRows.map Grid.ofRows
private theorem box27686_2_gram612_left_eq : splitChild? row27686Orientation.signs box27686_2_gram612_run0 0 0 1 10 (133219048460435) false = box27686_2_gram612_left := by decide +kernel

private def box27686_2_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram612_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram612_right : Option (Grid 12) := box27686_2_gram612_rightRows.map Grid.ofRows
private theorem box27686_2_gram612_right_eq : splitChild? row27686Orientation.signs box27686_2_gram612_run0 0 0 1 10 (133219048460435) true = box27686_2_gram612_right := by decide +kernel

private def box27686_2_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram612_left.bind (run row27686Orientation.signs 2 0x437575a1))).map Grid.toRows)
private def box27686_2_gram613_run0 : Option (Grid 12) := box27686_2_gram613_run0Rows.map Grid.ofRows
private theorem box27686_2_gram613_run0_eq : (box27686_2_gram612_left.bind (run row27686Orientation.signs 2 0x437575a1)) = box27686_2_gram613_run0 := by decide +kernel

private theorem box27686_2_gram613_run : box27686_2_gram612_left.bind (run row27686Orientation.signs 2 0x437575a1) = box27686_2_gram613_run0 :=
  box27686_2_gram613_run0_eq

private def box27686_2_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram613_run0 0 0 3 7 (46648825831258) false).map Grid.toRows)
private def box27686_2_gram613_left : Option (Grid 12) := box27686_2_gram613_leftRows.map Grid.ofRows
private theorem box27686_2_gram613_left_eq : splitChild? row27686Orientation.signs box27686_2_gram613_run0 0 0 3 7 (46648825831258) false = box27686_2_gram613_left := by decide +kernel

private def box27686_2_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram613_run0 0 0 3 7 (46648825831258) true).map Grid.toRows)
private def box27686_2_gram613_right : Option (Grid 12) := box27686_2_gram613_rightRows.map Grid.ofRows
private theorem box27686_2_gram613_right_eq : splitChild? row27686Orientation.signs box27686_2_gram613_run0 0 0 3 7 (46648825831258) true = box27686_2_gram613_right := by decide +kernel

private def box27686_2_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram613_left.bind (run row27686Orientation.signs 24 0x61a53210a62121303210a27321732130321061a52173a6537653635221306320321087a3527321736072a37153717031))).map Grid.toRows)
private def box27686_2_gram614_run0 : Option (Grid 12) := box27686_2_gram614_run0Rows.map Grid.ofRows
private theorem box27686_2_gram614_run0_eq : (box27686_2_gram613_left.bind (run row27686Orientation.signs 24 0x61a53210a62121303210a27321732130321061a52173a6537653635221306320321087a3527321736072a37153717031)) = box27686_2_gram614_run0 := by decide +kernel

private theorem box27686_2_gram614_run : box27686_2_gram613_left.bind (run row27686Orientation.signs 24 0x61a53210a62121303210a27321732130321061a52173a6537653635221306320321087a3527321736072a37153717031) = box27686_2_gram614_run0 :=
  box27686_2_gram614_run0_eq

private def box27686_2_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram614_run0 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram614_left : Option (Grid 12) := box27686_2_gram614_leftRows.map Grid.ofRows
private theorem box27686_2_gram614_left_eq : splitChild? row27686Orientation.signs box27686_2_gram614_run0 0 0 1 7 (-50242228498879) false = box27686_2_gram614_left := by decide +kernel

private def box27686_2_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram614_run0 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram614_right : Option (Grid 12) := box27686_2_gram614_rightRows.map Grid.ofRows
private theorem box27686_2_gram614_right_eq : splitChild? row27686Orientation.signs box27686_2_gram614_run0 0 0 1 7 (-50242228498879) true = box27686_2_gram614_right := by decide +kernel

private def box27686_2_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram614_left.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385738073a382873298719671857153718261974197314031a62186217621321061a587a382a3a27382732173914387a175a1a471a3714371a621))).map Grid.toRows)
private def box27686_2_gram615_run0 : Option (Grid 12) := box27686_2_gram615_run0Rows.map Grid.ofRows
private theorem box27686_2_gram615_run0_eq : (box27686_2_gram614_left.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385738073a382873298719671857153718261974197314031a62186217621321061a587a382a3a27382732173914387a175a1a471a3714371a621)) = box27686_2_gram615_run0 := by decide +kernel

private def box27686_2_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram615_run0.bind (run row27686Orientation.signs 2 0x409884a7))).map Grid.toRows)
private def box27686_2_gram615_run32 : Option (Grid 12) := box27686_2_gram615_run32Rows.map Grid.ofRows
private theorem box27686_2_gram615_run32_eq : (box27686_2_gram615_run0.bind (run row27686Orientation.signs 2 0x409884a7)) = box27686_2_gram615_run32 := by decide +kernel

private theorem box27686_2_gram615_run : box27686_2_gram614_left.bind (run row27686Orientation.signs 34 0x409884a798b686a587a385738073a382873298719671857153718261974197314031a62186217621321061a587a382a3a27382732173914387a175a1a471a3714371a621) = box27686_2_gram615_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409884a798b686a587a385738073a382873298719671857153718261974197314031a62186217621321061a587a382a3a27382732173914387a175a1a471a3714371a621 box27686_2_gram615_run0_eq (box27686_2_gram615_run32_eq)

def box27686_2_gram615 : Tree 12 := .close 34 0x409884a798b686a587a385738073a382873298719671857153718261974197314031a62186217621321061a587a382a3a27382732173914387a175a1a471a3714371a621
private theorem box27686_2_gram615_checked : box27686_2_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram614_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram615_run (by decide +kernel)

private def box27686_2_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram614_right.bind (run row27686Orientation.signs 29 0x8197918798b686a587a385a385738173a382a671967182619741973186217621213032106175a27382732173914387a175a1a371537143717621))).map Grid.toRows)
private def box27686_2_gram616_run0 : Option (Grid 12) := box27686_2_gram616_run0Rows.map Grid.ofRows
private theorem box27686_2_gram616_run0_eq : (box27686_2_gram614_right.bind (run row27686Orientation.signs 29 0x8197918798b686a587a385a385738173a382a671967182619741973186217621213032106175a27382732173914387a175a1a371537143717621)) = box27686_2_gram616_run0 := by decide +kernel

private theorem box27686_2_gram616_run : box27686_2_gram614_right.bind (run row27686Orientation.signs 29 0x8197918798b686a587a385a385738173a382a671967182619741973186217621213032106175a27382732173914387a175a1a371537143717621) = box27686_2_gram616_run0 :=
  box27686_2_gram616_run0_eq

def box27686_2_gram616 : Tree 12 := .close 29 0x8197918798b686a587a385a385738173a382a671967182619741973186217621213032106175a27382732173914387a175a1a371537143717621
private theorem box27686_2_gram616_checked : box27686_2_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram614_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram616_run (by decide +kernel)

def box27686_2_gram614 : Tree 12 := .split 24 0x61a53210a62121303210a27321732130321061a52173a6537653635221306320321087a3527321736072a37153717031 1 7 (-50242228498879) box27686_2_gram615 box27686_2_gram616
private theorem box27686_2_gram614_checked : box27686_2_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram613_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram614_run box27686_2_gram614_left_eq box27686_2_gram614_right_eq box27686_2_gram615_checked box27686_2_gram616_checked

private def box27686_2_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram613_right.bind (run row27686Orientation.signs 12 0x21303210217321303210217340312130321087a3a3714371))).map Grid.toRows)
private def box27686_2_gram617_run0 : Option (Grid 12) := box27686_2_gram617_run0Rows.map Grid.ofRows
private theorem box27686_2_gram617_run0_eq : (box27686_2_gram613_right.bind (run row27686Orientation.signs 12 0x21303210217321303210217340312130321087a3a3714371)) = box27686_2_gram617_run0 := by decide +kernel

private theorem box27686_2_gram617_run : box27686_2_gram613_right.bind (run row27686Orientation.signs 12 0x21303210217321303210217340312130321087a3a3714371) = box27686_2_gram617_run0 :=
  box27686_2_gram617_run0_eq

private def box27686_2_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram617_run0 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram617_left : Option (Grid 12) := box27686_2_gram617_leftRows.map Grid.ofRows
private theorem box27686_2_gram617_left_eq : splitChild? row27686Orientation.signs box27686_2_gram617_run0 0 0 1 7 (-50242228498879) false = box27686_2_gram617_left := by decide +kernel

private def box27686_2_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram617_run0 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram617_right : Option (Grid 12) := box27686_2_gram617_rightRows.map Grid.ofRows
private theorem box27686_2_gram617_right_eq : splitChild? row27686Orientation.signs box27686_2_gram617_run0 0 0 1 7 (-50242228498879) true = box27686_2_gram617_right := by decide +kernel

private def box27686_2_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram617_left.bind (run row27686Orientation.signs 32 0x98b696a5a685857387a1967195719741a6218621a9409840914096b886a561a5819385738273217376a2857187419031a62198409140321061a58493a9839783a27321738073a653635284715371403184a063209810321084a787a352732173a07380739143a072607287a175a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_2_gram618_run0 : Option (Grid 12) := box27686_2_gram618_run0Rows.map Grid.ofRows
private theorem box27686_2_gram618_run0_eq : (box27686_2_gram617_left.bind (run row27686Orientation.signs 32 0x98b696a5a685857387a1967195719741a6218621a9409840914096b886a561a5819385738273217376a2857187419031a62198409140321061a58493a9839783a27321738073a653635284715371403184a063209810321084a787a352732173a07380739143a072607287a175a1a471a3715371437170313210)) = box27686_2_gram618_run0 := by decide +kernel

private def box27686_2_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram618_run0.bind (run row27686Orientation.signs 29 0x98b696a5a685857387a1967195719741a6218621a9409840914096b886a561a5819385738273217376a2857187419031a62198409140321061a5))).map Grid.toRows)
private def box27686_2_gram618_run32 : Option (Grid 12) := box27686_2_gram618_run32Rows.map Grid.ofRows
private theorem box27686_2_gram618_run32_eq : (box27686_2_gram618_run0.bind (run row27686Orientation.signs 29 0x98b696a5a685857387a1967195719741a6218621a9409840914096b886a561a5819385738273217376a2857187419031a62198409140321061a5)) = box27686_2_gram618_run32 := by decide +kernel

private theorem box27686_2_gram618_run : box27686_2_gram617_left.bind (run row27686Orientation.signs 61 0x98b696a5a685857387a1967195719741a6218621a9409840914096b886a561a5819385738273217376a2857187419031a62198409140321061a58493a9839783a27321738073a653635284715371403184a063209810321084a787a352732173a07380739143a072607287a175a1a471a3715371437170313210) = box27686_2_gram618_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x98b696a5a685857387a1967195719741a6218621a9409840914096b886a561a5819385738273217376a2857187419031a62198409140321061a58493a9839783a27321738073a653635284715371403184a063209810321084a787a352732173a07380739143a072607287a175a1a471a3715371437170313210 box27686_2_gram618_run0_eq (box27686_2_gram618_run32_eq)

def box27686_2_gram618 : Tree 12 := .close 61 0x98b696a5a685857387a1967195719741a6218621a9409840914096b886a561a5819385738273217376a2857187419031a62198409140321061a58493a9839783a27321738073a653635284715371403184a063209810321084a787a352732173a07380739143a072607287a175a1a471a3715371437170313210
private theorem box27686_2_gram618_checked : box27686_2_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram617_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram618_run (by decide +kernel)

private def box27686_2_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram617_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827396718621762191402130321061a5827381732173a65376536352987153719741973140312130321087a3527321739143637287a175a1a3715371437121303210))).map Grid.toRows)
private def box27686_2_gram619_run0 : Option (Grid 12) := box27686_2_gram619_run0Rows.map Grid.ofRows
private theorem box27686_2_gram619_run0_eq : (box27686_2_gram617_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827396718621762191402130321061a5827381732173a65376536352987153719741973140312130321087a3527321739143637287a175a1a3715371437121303210)) = box27686_2_gram619_run0 := by decide +kernel

private def box27686_2_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram619_run0.bind (run row27686Orientation.signs 6 0x826186b996b898b661758273))).map Grid.toRows)
private def box27686_2_gram619_run32 : Option (Grid 12) := box27686_2_gram619_run32Rows.map Grid.ofRows
private theorem box27686_2_gram619_run32_eq : (box27686_2_gram619_run0.bind (run row27686Orientation.signs 6 0x826186b996b898b661758273)) = box27686_2_gram619_run32 := by decide +kernel

private theorem box27686_2_gram619_run : box27686_2_gram617_right.bind (run row27686Orientation.signs 38 0x826186b996b898b66175827396718621762191402130321061a5827381732173a65376536352987153719741973140312130321087a3527321739143637287a175a1a3715371437121303210) = box27686_2_gram619_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x826186b996b898b66175827396718621762191402130321061a5827381732173a65376536352987153719741973140312130321087a3527321739143637287a175a1a3715371437121303210 box27686_2_gram619_run0_eq (box27686_2_gram619_run32_eq)

def box27686_2_gram619 : Tree 12 := .close 38 0x826186b996b898b66175827396718621762191402130321061a5827381732173a65376536352987153719741973140312130321087a3527321739143637287a175a1a3715371437121303210
private theorem box27686_2_gram619_checked : box27686_2_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram617_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram619_run (by decide +kernel)

def box27686_2_gram617 : Tree 12 := .split 12 0x21303210217321303210217340312130321087a3a3714371 1 7 (-50242228498879) box27686_2_gram618 box27686_2_gram619
private theorem box27686_2_gram617_checked : box27686_2_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram613_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram617_run box27686_2_gram617_left_eq box27686_2_gram617_right_eq box27686_2_gram618_checked box27686_2_gram619_checked

def box27686_2_gram613 : Tree 12 := .split 2 0x437575a1 3 7 (46648825831258) box27686_2_gram614 box27686_2_gram617
private theorem box27686_2_gram613_checked : box27686_2_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram612_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram613_run box27686_2_gram613_left_eq box27686_2_gram613_right_eq box27686_2_gram614_checked box27686_2_gram617_checked

private def box27686_2_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram612_right.bind (run row27686Orientation.signs 6 0x537143a787a175a1a471a371))).map Grid.toRows)
private def box27686_2_gram620_run0 : Option (Grid 12) := box27686_2_gram620_run0Rows.map Grid.ofRows
private theorem box27686_2_gram620_run0_eq : (box27686_2_gram612_right.bind (run row27686Orientation.signs 6 0x537143a787a175a1a471a371)) = box27686_2_gram620_run0 := by decide +kernel

private theorem box27686_2_gram620_run : box27686_2_gram612_right.bind (run row27686Orientation.signs 6 0x537143a787a175a1a471a371) = box27686_2_gram620_run0 :=
  box27686_2_gram620_run0_eq

private def box27686_2_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram620_run0 0 0 3 7 (46648825831258) false).map Grid.toRows)
private def box27686_2_gram620_left : Option (Grid 12) := box27686_2_gram620_leftRows.map Grid.ofRows
private theorem box27686_2_gram620_left_eq : splitChild? row27686Orientation.signs box27686_2_gram620_run0 0 0 3 7 (46648825831258) false = box27686_2_gram620_left := by decide +kernel

private def box27686_2_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram620_run0 0 0 3 7 (46648825831258) true).map Grid.toRows)
private def box27686_2_gram620_right : Option (Grid 12) := box27686_2_gram620_rightRows.map Grid.ofRows
private theorem box27686_2_gram620_right_eq : splitChild? row27686Orientation.signs box27686_2_gram620_run0 0 0 3 7 (46648825831258) true = box27686_2_gram620_right := by decide +kernel

private def box27686_2_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram620_left.bind (run row27686Orientation.signs 27 0x321061a5a27382732173a6212130321061a5213032102173a6219140321061a5a27340312130321043a787a3217376536372a3714371))).map Grid.toRows)
private def box27686_2_gram621_run0 : Option (Grid 12) := box27686_2_gram621_run0Rows.map Grid.ofRows
private theorem box27686_2_gram621_run0_eq : (box27686_2_gram620_left.bind (run row27686Orientation.signs 27 0x321061a5a27382732173a6212130321061a5213032102173a6219140321061a5a27340312130321043a787a3217376536372a3714371)) = box27686_2_gram621_run0 := by decide +kernel

private theorem box27686_2_gram621_run : box27686_2_gram620_left.bind (run row27686Orientation.signs 27 0x321061a5a27382732173a6212130321061a5213032102173a6219140321061a5a27340312130321043a787a3217376536372a3714371) = box27686_2_gram621_run0 :=
  box27686_2_gram621_run0_eq

private def box27686_2_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram621_run0 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram621_left : Option (Grid 12) := box27686_2_gram621_leftRows.map Grid.ofRows
private theorem box27686_2_gram621_left_eq : splitChild? row27686Orientation.signs box27686_2_gram621_run0 0 0 1 7 (-50242228498879) false = box27686_2_gram621_left := by decide +kernel

private def box27686_2_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram621_run0 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram621_right : Option (Grid 12) := box27686_2_gram621_rightRows.map Grid.ofRows
private theorem box27686_2_gram621_right_eq : splitChild? row27686Orientation.signs box27686_2_gram621_run0 0 0 1 7 (-50242228498879) true = box27686_2_gram621_right := by decide +kernel

private def box27686_2_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram621_left.bind (run row27686Orientation.signs 32 0x326132a063b9b39898b686a561a5a693a9838573a273a073a3828732967163718261974197317621a94098409140321086b998b661a5a27382732173a07380739143967170519741a3415041973150314031a621862176219840321084a743a761a5a97487a38493a27321738073985395439143a07275a18571a4715471a371537143717031a621))).map Grid.toRows)
private def box27686_2_gram622_run0 : Option (Grid 12) := box27686_2_gram622_run0Rows.map Grid.ofRows
private theorem box27686_2_gram622_run0_eq : (box27686_2_gram621_left.bind (run row27686Orientation.signs 32 0x326132a063b9b39898b686a561a5a693a9838573a273a073a3828732967163718261974197317621a94098409140321086b998b661a5a27382732173a07380739143967170519741a3415041973150314031a621862176219840321084a743a761a5a97487a38493a27321738073985395439143a07275a18571a4715471a371537143717031a621)) = box27686_2_gram622_run0 := by decide +kernel

private def box27686_2_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram622_run0.bind (run row27686Orientation.signs 32 0x326132a063b9b39898b686a561a5a693a9838573a273a073a3828732967163718261974197317621a94098409140321086b998b661a5a27382732173a07380739143967170519741))).map Grid.toRows)
private def box27686_2_gram622_run32 : Option (Grid 12) := box27686_2_gram622_run32Rows.map Grid.ofRows
private theorem box27686_2_gram622_run32_eq : (box27686_2_gram622_run0.bind (run row27686Orientation.signs 32 0x326132a063b9b39898b686a561a5a693a9838573a273a073a3828732967163718261974197317621a94098409140321086b998b661a5a27382732173a07380739143967170519741)) = box27686_2_gram622_run32 := by decide +kernel

private def box27686_2_gram622_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram622_run32.bind (run row27686Orientation.signs 4 0x326132a063b9b398))).map Grid.toRows)
private def box27686_2_gram622_run64 : Option (Grid 12) := box27686_2_gram622_run64Rows.map Grid.ofRows
private theorem box27686_2_gram622_run64_eq : (box27686_2_gram622_run32.bind (run row27686Orientation.signs 4 0x326132a063b9b398)) = box27686_2_gram622_run64 := by decide +kernel

private theorem box27686_2_gram622_run : box27686_2_gram621_left.bind (run row27686Orientation.signs 68 0x326132a063b9b39898b686a561a5a693a9838573a273a073a3828732967163718261974197317621a94098409140321086b998b661a5a27382732173a07380739143967170519741a3415041973150314031a621862176219840321084a743a761a5a97487a38493a27321738073985395439143a07275a18571a4715471a371537143717031a621) = box27686_2_gram622_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x326132a063b9b39898b686a561a5a693a9838573a273a073a3828732967163718261974197317621a94098409140321086b998b661a5a27382732173a07380739143967170519741a3415041973150314031a621862176219840321084a743a761a5a97487a38493a27321738073985395439143a07275a18571a4715471a371537143717031a621 box27686_2_gram622_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x326132a063b9b39898b686a561a5a693a9838573a273a073a3828732967163718261974197317621a94098409140321086b998b661a5a27382732173a07380739143967170519741 box27686_2_gram622_run32_eq (box27686_2_gram622_run64_eq))

def box27686_2_gram622 : Tree 12 := .close 68 0x326132a063b9b39898b686a561a5a693a9838573a273a073a3828732967163718261974197317621a94098409140321086b998b661a5a27382732173a07380739143967170519741a3415041973150314031a621862176219840321084a743a761a5a97487a38493a27321738073985395439143a07275a18571a4715471a371537143717031a621
private theorem box27686_2_gram622_checked : box27686_2_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram621_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram622_run (by decide +kernel)

private def box27686_2_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram621_right.bind (run row27686Orientation.signs 22 0x63b9b39898b6637575a396718671537197619731762121303210617587a375a321739143a371537143717621))).map Grid.toRows)
private def box27686_2_gram623_run0 : Option (Grid 12) := box27686_2_gram623_run0Rows.map Grid.ofRows
private theorem box27686_2_gram623_run0_eq : (box27686_2_gram621_right.bind (run row27686Orientation.signs 22 0x63b9b39898b6637575a396718671537197619731762121303210617587a375a321739143a371537143717621)) = box27686_2_gram623_run0 := by decide +kernel

private theorem box27686_2_gram623_run : box27686_2_gram621_right.bind (run row27686Orientation.signs 22 0x63b9b39898b6637575a396718671537197619731762121303210617587a375a321739143a371537143717621) = box27686_2_gram623_run0 :=
  box27686_2_gram623_run0_eq

def box27686_2_gram623 : Tree 12 := .close 22 0x63b9b39898b6637575a396718671537197619731762121303210617587a375a321739143a371537143717621
private theorem box27686_2_gram623_checked : box27686_2_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram621_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram623_run (by decide +kernel)

def box27686_2_gram621 : Tree 12 := .split 27 0x321061a5a27382732173a6212130321061a5213032102173a6219140321061a5a27340312130321043a787a3217376536372a3714371 1 7 (-50242228498879) box27686_2_gram622 box27686_2_gram623
private theorem box27686_2_gram621_checked : box27686_2_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram620_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram621_run box27686_2_gram621_left_eq box27686_2_gram621_right_eq box27686_2_gram622_checked box27686_2_gram623_checked

private def box27686_2_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram620_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a273a6212130321061a52173a621321061a5a273213032102173a65363522130321052732173637221303210217376a22130321087a3a2732173a371))).map Grid.toRows)
private def box27686_2_gram624_run0 : Option (Grid 12) := box27686_2_gram624_run0Rows.map Grid.ofRows
private theorem box27686_2_gram624_run0_eq : (box27686_2_gram620_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a273a6212130321061a52173a621321061a5a273213032102173a65363522130321052732173637221303210217376a22130321087a3a2732173a371)) = box27686_2_gram624_run0 := by decide +kernel

private def box27686_2_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram624_run0.bind (run row27686Orientation.signs 2 0x61a576a2))).map Grid.toRows)
private def box27686_2_gram624_run32 : Option (Grid 12) := box27686_2_gram624_run32Rows.map Grid.ofRows
private theorem box27686_2_gram624_run32_eq : (box27686_2_gram624_run0.bind (run row27686Orientation.signs 2 0x61a576a2)) = box27686_2_gram624_run32 := by decide +kernel

private theorem box27686_2_gram624_run : box27686_2_gram620_right.bind (run row27686Orientation.signs 34 0x61a576a2a62161a5a273a6212130321061a52173a621321061a5a273213032102173a65363522130321052732173637221303210217376a22130321087a3a2732173a371) = box27686_2_gram624_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a576a2a62161a5a273a6212130321061a52173a621321061a5a273213032102173a65363522130321052732173637221303210217376a22130321087a3a2732173a371 box27686_2_gram624_run0_eq (box27686_2_gram624_run32_eq)

private def box27686_2_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram624_run32 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram624_left : Option (Grid 12) := box27686_2_gram624_leftRows.map Grid.ofRows
private theorem box27686_2_gram624_left_eq : splitChild? row27686Orientation.signs box27686_2_gram624_run32 0 0 1 7 (-50242228498879) false = box27686_2_gram624_left := by decide +kernel

private def box27686_2_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram624_run32 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram624_right : Option (Grid 12) := box27686_2_gram624_rightRows.map Grid.ofRows
private theorem box27686_2_gram624_right_eq : splitChild? row27686Orientation.signs box27686_2_gram624_run32 0 0 1 7 (-50242228498879) true = box27686_2_gram624_right := by decide +kernel

private def box27686_2_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram624_left.bind (run row27686Orientation.signs 32 0xa09490a3a983a073a3828261403132a0a940984086b984a743a798b6a07380a2a382873296718261974186219840914086b998b661a58493827321739671974197319031a6218621762132a09840914061a58493a273827321738073914390434031a62132a084a743a761a587a3a2732173a07398539543a0728571a4715471a371537143717031a621))).map Grid.toRows)
private def box27686_2_gram625_run0 : Option (Grid 12) := box27686_2_gram625_run0Rows.map Grid.ofRows
private theorem box27686_2_gram625_run0_eq : (box27686_2_gram624_left.bind (run row27686Orientation.signs 32 0xa09490a3a983a073a3828261403132a0a940984086b984a743a798b6a07380a2a382873296718261974186219840914086b998b661a58493827321739671974197319031a6218621762132a09840914061a58493a273827321738073914390434031a62132a084a743a761a587a3a2732173a07398539543a0728571a4715471a371537143717031a621)) = box27686_2_gram625_run0 := by decide +kernel

private def box27686_2_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram625_run0.bind (run row27686Orientation.signs 32 0xa09490a3a983a073a3828261403132a0a940984086b984a743a798b6a07380a2a382873296718261974186219840914086b998b661a58493827321739671974197319031a62186217621))).map Grid.toRows)
private def box27686_2_gram625_run32 : Option (Grid 12) := box27686_2_gram625_run32Rows.map Grid.ofRows
private theorem box27686_2_gram625_run32_eq : (box27686_2_gram625_run0.bind (run row27686Orientation.signs 32 0xa09490a3a983a073a3828261403132a0a940984086b984a743a798b6a07380a2a382873296718261974186219840914086b998b661a58493827321739671974197319031a62186217621)) = box27686_2_gram625_run32 := by decide +kernel

private def box27686_2_gram625_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram625_run32.bind (run row27686Orientation.signs 5 0xa09490a3a983a073a382))).map Grid.toRows)
private def box27686_2_gram625_run64 : Option (Grid 12) := box27686_2_gram625_run64Rows.map Grid.ofRows
private theorem box27686_2_gram625_run64_eq : (box27686_2_gram625_run32.bind (run row27686Orientation.signs 5 0xa09490a3a983a073a382)) = box27686_2_gram625_run64 := by decide +kernel

private theorem box27686_2_gram625_run : box27686_2_gram624_left.bind (run row27686Orientation.signs 69 0xa09490a3a983a073a3828261403132a0a940984086b984a743a798b6a07380a2a382873296718261974186219840914086b998b661a58493827321739671974197319031a6218621762132a09840914061a58493a273827321738073914390434031a62132a084a743a761a587a3a2732173a07398539543a0728571a4715471a371537143717031a621) = box27686_2_gram625_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0xa09490a3a983a073a3828261403132a0a940984086b984a743a798b6a07380a2a382873296718261974186219840914086b998b661a58493827321739671974197319031a6218621762132a09840914061a58493a273827321738073914390434031a62132a084a743a761a587a3a2732173a07398539543a0728571a4715471a371537143717031a621 box27686_2_gram625_run0_eq (run_from_eq row27686Orientation.signs 32 5 0xa09490a3a983a073a3828261403132a0a940984086b984a743a798b6a07380a2a382873296718261974186219840914086b998b661a58493827321739671974197319031a62186217621 box27686_2_gram625_run32_eq (box27686_2_gram625_run64_eq))

def box27686_2_gram625 : Tree 12 := .close 69 0xa09490a3a983a073a3828261403132a0a940984086b984a743a798b6a07380a2a382873296718261974186219840914086b998b661a58493827321739671974197319031a6218621762132a09840914061a58493a273827321738073914390434031a62132a084a743a761a587a3a2732173a07398539543a0728571a4715471a371537143717031a621
private theorem box27686_2_gram625_checked : box27686_2_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram624_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram625_run (by decide +kernel)

private def box27686_2_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram624_right.bind (run row27686Orientation.signs 32 0x63b8b3a6b3756375b794b76475a36493a673a653a3827632647163718261862132a0213086b963b9b39898b6b49661756493a2738273a0739853a372967186716471637182617051504197318621762132a09140213032106475617587a38573a27382739543a37254715371645150314031762132a021303210617587a3a2732173a0739143a07287a175a15471a37143717031762121303210))).map Grid.toRows)
private def box27686_2_gram626_run0 : Option (Grid 12) := box27686_2_gram626_run0Rows.map Grid.ofRows
private theorem box27686_2_gram626_run0_eq : (box27686_2_gram624_right.bind (run row27686Orientation.signs 32 0x63b8b3a6b3756375b794b76475a36493a673a653a3827632647163718261862132a0213086b963b9b39898b6b49661756493a2738273a0739853a372967186716471637182617051504197318621762132a09140213032106475617587a38573a27382739543a37254715371645150314031762132a021303210617587a3a2732173a0739143a07287a175a15471a37143717031762121303210)) = box27686_2_gram626_run0 := by decide +kernel

private def box27686_2_gram626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram626_run0.bind (run row27686Orientation.signs 32 0x63b8b3a6b3756375b794b76475a36493a673a653a3827632647163718261862132a0213086b963b9b39898b6b49661756493a2738273a0739853a372967186716471637182617051504197318621762132a09140213032106475))).map Grid.toRows)
private def box27686_2_gram626_run32 : Option (Grid 12) := box27686_2_gram626_run32Rows.map Grid.ofRows
private theorem box27686_2_gram626_run32_eq : (box27686_2_gram626_run0.bind (run row27686Orientation.signs 32 0x63b8b3a6b3756375b794b76475a36493a673a653a3827632647163718261862132a0213086b963b9b39898b6b49661756493a2738273a0739853a372967186716471637182617051504197318621762132a09140213032106475)) = box27686_2_gram626_run32 := by decide +kernel

private def box27686_2_gram626_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram626_run32.bind (run row27686Orientation.signs 13 0x63b8b3a6b3756375b794b76475a36493a673a653a38276326471))).map Grid.toRows)
private def box27686_2_gram626_run64 : Option (Grid 12) := box27686_2_gram626_run64Rows.map Grid.ofRows
private theorem box27686_2_gram626_run64_eq : (box27686_2_gram626_run32.bind (run row27686Orientation.signs 13 0x63b8b3a6b3756375b794b76475a36493a673a653a38276326471)) = box27686_2_gram626_run64 := by decide +kernel

private theorem box27686_2_gram626_run : box27686_2_gram624_right.bind (run row27686Orientation.signs 77 0x63b8b3a6b3756375b794b76475a36493a673a653a3827632647163718261862132a0213086b963b9b39898b6b49661756493a2738273a0739853a372967186716471637182617051504197318621762132a09140213032106475617587a38573a27382739543a37254715371645150314031762132a021303210617587a3a2732173a0739143a07287a175a15471a37143717031762121303210) = box27686_2_gram626_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x63b8b3a6b3756375b794b76475a36493a673a653a3827632647163718261862132a0213086b963b9b39898b6b49661756493a2738273a0739853a372967186716471637182617051504197318621762132a09140213032106475617587a38573a27382739543a37254715371645150314031762132a021303210617587a3a2732173a0739143a07287a175a15471a37143717031762121303210 box27686_2_gram626_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x63b8b3a6b3756375b794b76475a36493a673a653a3827632647163718261862132a0213086b963b9b39898b6b49661756493a2738273a0739853a372967186716471637182617051504197318621762132a09140213032106475 box27686_2_gram626_run32_eq (box27686_2_gram626_run64_eq))

def box27686_2_gram626 : Tree 12 := .close 77 0x63b8b3a6b3756375b794b76475a36493a673a653a3827632647163718261862132a0213086b963b9b39898b6b49661756493a2738273a0739853a372967186716471637182617051504197318621762132a09140213032106475617587a38573a27382739543a37254715371645150314031762132a021303210617587a3a2732173a0739143a07287a175a15471a37143717031762121303210
private theorem box27686_2_gram626_checked : box27686_2_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram624_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram626_run (by decide +kernel)

def box27686_2_gram624 : Tree 12 := .split 34 0x61a576a2a62161a5a273a6212130321061a52173a621321061a5a273213032102173a65363522130321052732173637221303210217376a22130321087a3a2732173a371 1 7 (-50242228498879) box27686_2_gram625 box27686_2_gram626
private theorem box27686_2_gram624_checked : box27686_2_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram620_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram624_run box27686_2_gram624_left_eq box27686_2_gram624_right_eq box27686_2_gram625_checked box27686_2_gram626_checked

def box27686_2_gram620 : Tree 12 := .split 6 0x537143a787a175a1a471a371 3 7 (46648825831258) box27686_2_gram621 box27686_2_gram624
private theorem box27686_2_gram620_checked : box27686_2_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram612_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram620_run box27686_2_gram620_left_eq box27686_2_gram620_right_eq box27686_2_gram621_checked box27686_2_gram624_checked

def box27686_2_gram612 : Tree 12 := .split 8 0x9541547121303210217375a121303210 1 10 (133219048460435) box27686_2_gram613 box27686_2_gram620
private theorem box27686_2_gram612_checked : box27686_2_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram611_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram612_run box27686_2_gram612_left_eq box27686_2_gram612_right_eq box27686_2_gram613_checked box27686_2_gram620_checked

private def box27686_2_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram611_right.bind (run row27686Orientation.signs 32 0xa672867176212130321061a582737032a62161a5a273a6212130321061a5a65363525273213063203210a97475a3a2732173a07353719740213032102173607275a1a471a3714371703121303210))).map Grid.toRows)
private def box27686_2_gram627_run0 : Option (Grid 12) := box27686_2_gram627_run0Rows.map Grid.ofRows
private theorem box27686_2_gram627_run0_eq : (box27686_2_gram611_right.bind (run row27686Orientation.signs 32 0xa672867176212130321061a582737032a62161a5a273a6212130321061a5a65363525273213063203210a97475a3a2732173a07353719740213032102173607275a1a471a3714371703121303210)) = box27686_2_gram627_run0 := by decide +kernel

private def box27686_2_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram627_run0.bind (run row27686Orientation.signs 7 0xa672867176212130321061a58273))).map Grid.toRows)
private def box27686_2_gram627_run32 : Option (Grid 12) := box27686_2_gram627_run32Rows.map Grid.ofRows
private theorem box27686_2_gram627_run32_eq : (box27686_2_gram627_run0.bind (run row27686Orientation.signs 7 0xa672867176212130321061a58273)) = box27686_2_gram627_run32 := by decide +kernel

private theorem box27686_2_gram627_run : box27686_2_gram611_right.bind (run row27686Orientation.signs 39 0xa672867176212130321061a582737032a62161a5a273a6212130321061a5a65363525273213063203210a97475a3a2732173a07353719740213032102173607275a1a471a3714371703121303210) = box27686_2_gram627_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa672867176212130321061a582737032a62161a5a273a6212130321061a5a65363525273213063203210a97475a3a2732173a07353719740213032102173607275a1a471a3714371703121303210 box27686_2_gram627_run0_eq (box27686_2_gram627_run32_eq)

private def box27686_2_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram627_run32 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram627_left : Option (Grid 12) := box27686_2_gram627_leftRows.map Grid.ofRows
private theorem box27686_2_gram627_left_eq : splitChild? row27686Orientation.signs box27686_2_gram627_run32 0 0 1 10 (133219048460435) false = box27686_2_gram627_left := by decide +kernel

private def box27686_2_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram627_run32 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram627_right : Option (Grid 12) := box27686_2_gram627_rightRows.map Grid.ofRows
private theorem box27686_2_gram627_right_eq : splitChild? row27686Orientation.signs box27686_2_gram627_run32 0 0 1 10 (133219048460435) true = box27686_2_gram627_right := by decide +kernel

private def box27686_2_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram627_left.bind (run row27686Orientation.signs 32 0x409884a798b686a587a396a385a380a3a9838573a073a3828732537182614031a621a321a940984096402130321063a884a743a76375617587a375a321a380a3a273a073a3828732813264a182a18671537182614031a621a321602143a7617587a375a3a273a3828261645161a582a1a671867153718271876161a587a3a27375a154a1a471a371a621a021))).map Grid.toRows)
private def box27686_2_gram628_run0 : Option (Grid 12) := box27686_2_gram628_run0Rows.map Grid.ofRows
private theorem box27686_2_gram628_run0_eq : (box27686_2_gram627_left.bind (run row27686Orientation.signs 32 0x409884a798b686a587a396a385a380a3a9838573a073a3828732537182614031a621a321a940984096402130321063a884a743a76375617587a375a321a380a3a273a073a3828732813264a182a18671537182614031a621a321602143a7617587a375a3a273a3828261645161a582a1a671867153718271876161a587a3a27375a154a1a471a371a621a021)) = box27686_2_gram628_run0 := by decide +kernel

private def box27686_2_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram628_run0.bind (run row27686Orientation.signs 32 0x409884a798b686a587a396a385a380a3a9838573a073a3828732537182614031a621a321a940984096402130321063a884a743a76375617587a375a321a380a3a273a073a3828732813264a1))).map Grid.toRows)
private def box27686_2_gram628_run32 : Option (Grid 12) := box27686_2_gram628_run32Rows.map Grid.ofRows
private theorem box27686_2_gram628_run32_eq : (box27686_2_gram628_run0.bind (run row27686Orientation.signs 32 0x409884a798b686a587a396a385a380a3a9838573a073a3828732537182614031a621a321a940984096402130321063a884a743a76375617587a375a321a380a3a273a073a3828732813264a1)) = box27686_2_gram628_run32 := by decide +kernel

private def box27686_2_gram628_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram628_run32.bind (run row27686Orientation.signs 6 0x409884a798b686a587a396a3))).map Grid.toRows)
private def box27686_2_gram628_run64 : Option (Grid 12) := box27686_2_gram628_run64Rows.map Grid.ofRows
private theorem box27686_2_gram628_run64_eq : (box27686_2_gram628_run32.bind (run row27686Orientation.signs 6 0x409884a798b686a587a396a3)) = box27686_2_gram628_run64 := by decide +kernel

private theorem box27686_2_gram628_run : box27686_2_gram627_left.bind (run row27686Orientation.signs 70 0x409884a798b686a587a396a385a380a3a9838573a073a3828732537182614031a621a321a940984096402130321063a884a743a76375617587a375a321a380a3a273a073a3828732813264a182a18671537182614031a621a321602143a7617587a375a3a273a3828261645161a582a1a671867153718271876161a587a3a27375a154a1a471a371a621a021) = box27686_2_gram628_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x409884a798b686a587a396a385a380a3a9838573a073a3828732537182614031a621a321a940984096402130321063a884a743a76375617587a375a321a380a3a273a073a3828732813264a182a18671537182614031a621a321602143a7617587a375a3a273a3828261645161a582a1a671867153718271876161a587a3a27375a154a1a471a371a621a021 box27686_2_gram628_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x409884a798b686a587a396a385a380a3a9838573a073a3828732537182614031a621a321a940984096402130321063a884a743a76375617587a375a321a380a3a273a073a3828732813264a1 box27686_2_gram628_run32_eq (box27686_2_gram628_run64_eq))

def box27686_2_gram628 : Tree 12 := .close 70 0x409884a798b686a587a396a385a380a3a9838573a073a3828732537182614031a621a321a940984096402130321063a884a743a76375617587a375a321a380a3a273a073a3828732813264a182a18671537182614031a621a321602143a7617587a375a3a273a3828261645161a582a1a671867153718271876161a587a3a27375a154a1a471a371a621a021
private theorem box27686_2_gram628_checked : box27686_2_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram627_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram628_run (by decide +kernel)

private def box27686_2_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram627_right.bind (run row27686Orientation.signs 32 0x763263717361763163b9b39898b661a59640647575a3a382a6728671826160216490964061a5647587a375a3a273a382a672647153718271826164514031602143a761a587a375a3a27354a182a1a471a371))).map Grid.toRows)
private def box27686_2_gram629_run0 : Option (Grid 12) := box27686_2_gram629_run0Rows.map Grid.ofRows
private theorem box27686_2_gram629_run0_eq : (box27686_2_gram627_right.bind (run row27686Orientation.signs 32 0x763263717361763163b9b39898b661a59640647575a3a382a6728671826160216490964061a5647587a375a3a273a382a672647153718271826164514031602143a761a587a375a3a27354a182a1a471a371)) = box27686_2_gram629_run0 := by decide +kernel

private def box27686_2_gram629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram629_run0.bind (run row27686Orientation.signs 9 0x763263717361763163b9b39898b661a59640))).map Grid.toRows)
private def box27686_2_gram629_run32 : Option (Grid 12) := box27686_2_gram629_run32Rows.map Grid.ofRows
private theorem box27686_2_gram629_run32_eq : (box27686_2_gram629_run0.bind (run row27686Orientation.signs 9 0x763263717361763163b9b39898b661a59640)) = box27686_2_gram629_run32 := by decide +kernel

private theorem box27686_2_gram629_run : box27686_2_gram627_right.bind (run row27686Orientation.signs 41 0x763263717361763163b9b39898b661a59640647575a3a382a6728671826160216490964061a5647587a375a3a273a382a672647153718271826164514031602143a761a587a375a3a27354a182a1a471a371) = box27686_2_gram629_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x763263717361763163b9b39898b661a59640647575a3a382a6728671826160216490964061a5647587a375a3a273a382a672647153718271826164514031602143a761a587a375a3a27354a182a1a471a371 box27686_2_gram629_run0_eq (box27686_2_gram629_run32_eq)

def box27686_2_gram629 : Tree 12 := .close 41 0x763263717361763163b9b39898b661a59640647575a3a382a6728671826160216490964061a5647587a375a3a273a382a672647153718271826164514031602143a761a587a375a3a27354a182a1a471a371
private theorem box27686_2_gram629_checked : box27686_2_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram627_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram629_run (by decide +kernel)

def box27686_2_gram627 : Tree 12 := .split 39 0xa672867176212130321061a582737032a62161a5a273a6212130321061a5a65363525273213063203210a97475a3a2732173a07353719740213032102173607275a1a471a3714371703121303210 1 10 (133219048460435) box27686_2_gram628 box27686_2_gram629
private theorem box27686_2_gram627_checked : box27686_2_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram611_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram627_run box27686_2_gram627_left_eq box27686_2_gram627_right_eq box27686_2_gram628_checked box27686_2_gram629_checked

def box27686_2_gram611 : Tree 12 := .split 5 0x21732130321021302173 1 7 (-38388397075799) box27686_2_gram612 box27686_2_gram627
theorem box27686_2_gram611_checked : box27686_2_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram601_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram611_run box27686_2_gram611_left_eq box27686_2_gram611_right_eq box27686_2_gram612_checked box27686_2_gram627_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
