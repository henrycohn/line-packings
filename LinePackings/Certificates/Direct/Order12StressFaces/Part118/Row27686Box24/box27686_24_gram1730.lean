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
private def box27686_24_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1729_left.bind (run row27686Orientation.signs 21 0x2130321061a521737032a6212130321061a5a27321739140213032104031a6212130321043a7a2732173))).map Grid.toRows)
private def box27686_24_gram1730_run0 : Option (Grid 12) := box27686_24_gram1730_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1730_run0_eq : (box27686_24_gram1729_left.bind (run row27686Orientation.signs 21 0x2130321061a521737032a6212130321061a5a27321739140213032104031a6212130321043a7a2732173)) = box27686_24_gram1730_run0 := by decide +kernel

private theorem box27686_24_gram1730_run : box27686_24_gram1729_left.bind (run row27686Orientation.signs 21 0x2130321061a521737032a6212130321061a5a27321739140213032104031a6212130321043a7a2732173) = box27686_24_gram1730_run0 :=
  box27686_24_gram1730_run0_eq

private def box27686_24_gram1730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1730_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1730_left : Option (Grid 12) := box27686_24_gram1730_leftRows.map Grid.ofRows
private theorem box27686_24_gram1730_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1730_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1730_left := by decide +kernel

private def box27686_24_gram1730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1730_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1730_right : Option (Grid 12) := box27686_24_gram1730_rightRows.map Grid.ofRows
private theorem box27686_24_gram1730_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1730_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1730_right := by decide +kernel

private def box27686_24_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1730_left.bind (run row27686Orientation.signs 5 0x95745471437197317621))).map Grid.toRows)
private def box27686_24_gram1731_run0 : Option (Grid 12) := box27686_24_gram1731_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1731_run0_eq : (box27686_24_gram1730_left.bind (run row27686Orientation.signs 5 0x95745471437197317621)) = box27686_24_gram1731_run0 := by decide +kernel

private theorem box27686_24_gram1731_run : box27686_24_gram1730_left.bind (run row27686Orientation.signs 5 0x95745471437197317621) = box27686_24_gram1731_run0 :=
  box27686_24_gram1731_run0_eq

private def box27686_24_gram1731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1731_run0 0 0 1 10 (128537770835581) false).map Grid.toRows)
private def box27686_24_gram1731_left : Option (Grid 12) := box27686_24_gram1731_leftRows.map Grid.ofRows
private theorem box27686_24_gram1731_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1731_run0 0 0 1 10 (128537770835581) false = box27686_24_gram1731_left := by decide +kernel

private def box27686_24_gram1731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1731_run0 0 0 1 10 (128537770835581) true).map Grid.toRows)
private def box27686_24_gram1731_right : Option (Grid 12) := box27686_24_gram1731_rightRows.map Grid.ofRows
private theorem box27686_24_gram1731_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1731_run0 0 0 1 10 (128537770835581) true = box27686_24_gram1731_right := by decide +kernel

private def box27686_24_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1731_left.bind (run row27686Orientation.signs 15 0x87a18173914061a54031a62143a7617587a3a27387a175a182a1a471a371))).map Grid.toRows)
private def box27686_24_gram1732_run0 : Option (Grid 12) := box27686_24_gram1732_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1732_run0_eq : (box27686_24_gram1731_left.bind (run row27686Orientation.signs 15 0x87a18173914061a54031a62143a7617587a3a27387a175a182a1a471a371)) = box27686_24_gram1732_run0 := by decide +kernel

private theorem box27686_24_gram1732_run : box27686_24_gram1731_left.bind (run row27686Orientation.signs 15 0x87a18173914061a54031a62143a7617587a3a27387a175a182a1a471a371) = box27686_24_gram1732_run0 :=
  box27686_24_gram1732_run0_eq

private def box27686_24_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1732_run0 0 0 3 7 (25173532746442) false).map Grid.toRows)
private def box27686_24_gram1732_left : Option (Grid 12) := box27686_24_gram1732_leftRows.map Grid.ofRows
private theorem box27686_24_gram1732_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1732_run0 0 0 3 7 (25173532746442) false = box27686_24_gram1732_left := by decide +kernel

private def box27686_24_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1732_run0 0 0 3 7 (25173532746442) true).map Grid.toRows)
private def box27686_24_gram1732_right : Option (Grid 12) := box27686_24_gram1732_rightRows.map Grid.ofRows
private theorem box27686_24_gram1732_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1732_run0 0 0 3 7 (25173532746442) true = box27686_24_gram1732_right := by decide +kernel

private def box27686_24_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1732_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967197318621762163219840914061a582a390a38473a273827381732173807391434031a621a9402130321084a743a7a97487a3a2732173a0737032a37143717031))).map Grid.toRows)
private def box27686_24_gram1733_run0 : Option (Grid 12) := box27686_24_gram1733_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1733_run0_eq : (box27686_24_gram1732_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967197318621762163219840914061a582a390a38473a273827381732173807391434031a621a9402130321084a743a7a97487a3a2732173a0737032a37143717031)) = box27686_24_gram1733_run0 := by decide +kernel

private def box27686_24_gram1733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1733_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69671))).map Grid.toRows)
private def box27686_24_gram1733_run32 : Option (Grid 12) := box27686_24_gram1733_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1733_run32_eq : (box27686_24_gram1733_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69671)) = box27686_24_gram1733_run32 := by decide +kernel

private theorem box27686_24_gram1733_run : box27686_24_gram1732_left.bind (run row27686Orientation.signs 37 0x63b996b8b39898b6967197318621762163219840914061a582a390a38473a273827381732173807391434031a621a9402130321084a743a7a97487a3a2732173a0737032a37143717031) = box27686_24_gram1733_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b6967197318621762163219840914061a582a390a38473a273827381732173807391434031a621a9402130321084a743a7a97487a3a2732173a0737032a37143717031 box27686_24_gram1733_run0_eq (box27686_24_gram1733_run32_eq)

def box27686_24_gram1733 : Tree 12 := .close 37 0x63b996b8b39898b6967197318621762163219840914061a582a390a38473a273827381732173807391434031a621a9402130321084a743a7a97487a3a2732173a0737032a37143717031
private theorem box27686_24_gram1733_checked : box27686_24_gram1733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1732_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1733_run (by decide +kernel)

private def box27686_24_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1732_right.bind (run row27686Orientation.signs 32 0x7165617476a375a371a36493a673a6536453a382763264a1547153718261632164902130321086b963b996b8b39898b661a575a382a3a273817321739671637153719731a6218621762198402130321084a743a787a382a380a3a273827381732173a07380739143a37143717031))).map Grid.toRows)
private def box27686_24_gram1734_run0 : Option (Grid 12) := box27686_24_gram1734_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1734_run0_eq : (box27686_24_gram1732_right.bind (run row27686Orientation.signs 32 0x7165617476a375a371a36493a673a6536453a382763264a1547153718261632164902130321086b963b996b8b39898b661a575a382a3a273817321739671637153719731a6218621762198402130321084a743a787a382a380a3a273827381732173a07380739143a37143717031)) = box27686_24_gram1734_run0 := by decide +kernel

private def box27686_24_gram1734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1734_run0.bind (run row27686Orientation.signs 23 0x7165617476a375a371a36493a673a6536453a382763264a1547153718261632164902130321086b963b996b8b398))).map Grid.toRows)
private def box27686_24_gram1734_run32 : Option (Grid 12) := box27686_24_gram1734_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1734_run32_eq : (box27686_24_gram1734_run0.bind (run row27686Orientation.signs 23 0x7165617476a375a371a36493a673a6536453a382763264a1547153718261632164902130321086b963b996b8b398)) = box27686_24_gram1734_run32 := by decide +kernel

private theorem box27686_24_gram1734_run : box27686_24_gram1732_right.bind (run row27686Orientation.signs 55 0x7165617476a375a371a36493a673a6536453a382763264a1547153718261632164902130321086b963b996b8b39898b661a575a382a3a273817321739671637153719731a6218621762198402130321084a743a787a382a380a3a273827381732173a07380739143a37143717031) = box27686_24_gram1734_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x7165617476a375a371a36493a673a6536453a382763264a1547153718261632164902130321086b963b996b8b39898b661a575a382a3a273817321739671637153719731a6218621762198402130321084a743a787a382a380a3a273827381732173a07380739143a37143717031 box27686_24_gram1734_run0_eq (box27686_24_gram1734_run32_eq)

def box27686_24_gram1734 : Tree 12 := .close 55 0x7165617476a375a371a36493a673a6536453a382763264a1547153718261632164902130321086b963b996b8b39898b661a575a382a3a273817321739671637153719731a6218621762198402130321084a743a787a382a380a3a273827381732173a07380739143a37143717031
private theorem box27686_24_gram1734_checked : box27686_24_gram1734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1732_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1734_run (by decide +kernel)

def box27686_24_gram1732 : Tree 12 := .split 15 0x87a18173914061a54031a62143a7617587a3a27387a175a182a1a471a371 3 7 (25173532746442) box27686_24_gram1733 box27686_24_gram1734
private theorem box27686_24_gram1732_checked : box27686_24_gram1732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1731_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1732_run box27686_24_gram1732_left_eq box27686_24_gram1732_right_eq box27686_24_gram1733_checked box27686_24_gram1734_checked

private def box27686_24_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1731_right.bind (run row27686Orientation.signs 8 0x64a14031a62164a5617587a175a1a471))).map Grid.toRows)
private def box27686_24_gram1735_run0 : Option (Grid 12) := box27686_24_gram1735_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1735_run0_eq : (box27686_24_gram1731_right.bind (run row27686Orientation.signs 8 0x64a14031a62164a5617587a175a1a471)) = box27686_24_gram1735_run0 := by decide +kernel

private theorem box27686_24_gram1735_run : box27686_24_gram1731_right.bind (run row27686Orientation.signs 8 0x64a14031a62164a5617587a175a1a471) = box27686_24_gram1735_run0 :=
  box27686_24_gram1735_run0_eq

private def box27686_24_gram1735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1735_run0 0 0 3 7 (25173532746442) false).map Grid.toRows)
private def box27686_24_gram1735_left : Option (Grid 12) := box27686_24_gram1735_leftRows.map Grid.ofRows
private theorem box27686_24_gram1735_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1735_run0 0 0 3 7 (25173532746442) false = box27686_24_gram1735_left := by decide +kernel

private def box27686_24_gram1735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1735_run0 0 0 3 7 (25173532746442) true).map Grid.toRows)
private def box27686_24_gram1735_right : Option (Grid 12) := box27686_24_gram1735_rightRows.map Grid.ofRows
private theorem box27686_24_gram1735_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1735_run0 0 0 3 7 (25173532746442) true = box27686_24_gram1735_right := by decide +kernel

private def box27686_24_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1735_left.bind (run row27686Orientation.signs 32 0x81628132613286b18261321086b963b996b8b39898b6b17661a5b794b193b78382732173b162a621862176216321964091402130321086b9b39898b6b29661a5647592a390a3985396719731a62186217621a02160216490a940964091402130321061a5647590a38573a27382738173217395439143607282a16471547153714031a62176216021a9402130321043a76175a97487a375a3a2732173a0737032a371537143717031))).map Grid.toRows)
private def box27686_24_gram1736_run0 : Option (Grid 12) := box27686_24_gram1736_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1736_run0_eq : (box27686_24_gram1735_left.bind (run row27686Orientation.signs 32 0x81628132613286b18261321086b963b996b8b39898b6b17661a5b794b193b78382732173b162a621862176216321964091402130321086b9b39898b6b29661a5647592a390a3985396719731a62186217621a02160216490a940964091402130321061a5647590a38573a27382738173217395439143607282a16471547153714031a62176216021a9402130321043a76175a97487a375a3a2732173a0737032a371537143717031)) = box27686_24_gram1736_run0 := by decide +kernel

private def box27686_24_gram1736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1736_run0.bind (run row27686Orientation.signs 32 0x81628132613286b18261321086b963b996b8b39898b6b17661a5b794b193b78382732173b162a621862176216321964091402130321086b9b39898b6b29661a5647592a390a3985396719731a62186217621a02160216490a940964091402130321061a5647590a3))).map Grid.toRows)
private def box27686_24_gram1736_run32 : Option (Grid 12) := box27686_24_gram1736_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1736_run32_eq : (box27686_24_gram1736_run0.bind (run row27686Orientation.signs 32 0x81628132613286b18261321086b963b996b8b39898b6b17661a5b794b193b78382732173b162a621862176216321964091402130321086b9b39898b6b29661a5647592a390a3985396719731a62186217621a02160216490a940964091402130321061a5647590a3)) = box27686_24_gram1736_run32 := by decide +kernel

private def box27686_24_gram1736_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1736_run32.bind (run row27686Orientation.signs 20 0x81628132613286b18261321086b963b996b8b39898b6b17661a5b794b193b78382732173b162a621))).map Grid.toRows)
private def box27686_24_gram1736_run64 : Option (Grid 12) := box27686_24_gram1736_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1736_run64_eq : (box27686_24_gram1736_run32.bind (run row27686Orientation.signs 20 0x81628132613286b18261321086b963b996b8b39898b6b17661a5b794b193b78382732173b162a621)) = box27686_24_gram1736_run64 := by decide +kernel

private theorem box27686_24_gram1736_run : box27686_24_gram1735_left.bind (run row27686Orientation.signs 84 0x81628132613286b18261321086b963b996b8b39898b6b17661a5b794b193b78382732173b162a621862176216321964091402130321086b9b39898b6b29661a5647592a390a3985396719731a62186217621a02160216490a940964091402130321061a5647590a38573a27382738173217395439143607282a16471547153714031a62176216021a9402130321043a76175a97487a375a3a2732173a0737032a371537143717031) = box27686_24_gram1736_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x81628132613286b18261321086b963b996b8b39898b6b17661a5b794b193b78382732173b162a621862176216321964091402130321086b9b39898b6b29661a5647592a390a3985396719731a62186217621a02160216490a940964091402130321061a5647590a38573a27382738173217395439143607282a16471547153714031a62176216021a9402130321043a76175a97487a375a3a2732173a0737032a371537143717031 box27686_24_gram1736_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x81628132613286b18261321086b963b996b8b39898b6b17661a5b794b193b78382732173b162a621862176216321964091402130321086b9b39898b6b29661a5647592a390a3985396719731a62186217621a02160216490a940964091402130321061a5647590a3 box27686_24_gram1736_run32_eq (box27686_24_gram1736_run64_eq))

def box27686_24_gram1736 : Tree 12 := .close 84 0x81628132613286b18261321086b963b996b8b39898b6b17661a5b794b193b78382732173b162a621862176216321964091402130321086b9b39898b6b29661a5647592a390a3985396719731a62186217621a02160216490a940964091402130321061a5647590a38573a27382738173217395439143607282a16471547153714031a62176216021a9402130321043a76175a97487a375a3a2732173a0737032a371537143717031
private theorem box27686_24_gram1736_checked : box27686_24_gram1736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1735_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1736_run (by decide +kernel)

private def box27686_24_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1735_right.bind (run row27686Orientation.signs 25 0x8621914090a38573b16282a1a94061a5a97475a382738173914353714031a6212130321043a787a3a2732173a073a3717031))).map Grid.toRows)
private def box27686_24_gram1737_run0 : Option (Grid 12) := box27686_24_gram1737_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1737_run0_eq : (box27686_24_gram1735_right.bind (run row27686Orientation.signs 25 0x8621914090a38573b16282a1a94061a5a97475a382738173914353714031a6212130321043a787a3a2732173a073a3717031)) = box27686_24_gram1737_run0 := by decide +kernel

private theorem box27686_24_gram1737_run : box27686_24_gram1735_right.bind (run row27686Orientation.signs 25 0x8621914090a38573b16282a1a94061a5a97475a382738173914353714031a6212130321043a787a3a2732173a073a3717031) = box27686_24_gram1737_run0 :=
  box27686_24_gram1737_run0_eq

private def box27686_24_gram1737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1737_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1737_left : Option (Grid 12) := box27686_24_gram1737_leftRows.map Grid.ofRows
private theorem box27686_24_gram1737_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1737_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1737_left := by decide +kernel

private def box27686_24_gram1737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1737_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1737_right : Option (Grid 12) := box27686_24_gram1737_rightRows.map Grid.ofRows
private theorem box27686_24_gram1737_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1737_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1737_right := by decide +kernel

private def box27686_24_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1737_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1766175b794b193817398a2b792b16287329671826197318621762192a0a940914086b9b39898b6b296617587a375a392a3a27381732173a07398539543914390439671a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_24_gram1738_run0 : Option (Grid 12) := box27686_24_gram1738_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1738_run0_eq : (box27686_24_gram1737_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1766175b794b193817398a2b792b16287329671826197318621762192a0a940914086b9b39898b6b296617587a375a392a3a27381732173a07398539543914390439671a4715471a37153714371973170317621)) = box27686_24_gram1738_run0 := by decide +kernel

private def box27686_24_gram1738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1738_run0.bind (run row27686Orientation.signs 13 0x61b8b19898b6b1766175b794b193817398a2b792b16287329671))).map Grid.toRows)
private def box27686_24_gram1738_run32 : Option (Grid 12) := box27686_24_gram1738_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1738_run32_eq : (box27686_24_gram1738_run0.bind (run row27686Orientation.signs 13 0x61b8b19898b6b1766175b794b193817398a2b792b16287329671)) = box27686_24_gram1738_run32 := by decide +kernel

private theorem box27686_24_gram1738_run : box27686_24_gram1737_left.bind (run row27686Orientation.signs 45 0x61b8b19898b6b1766175b794b193817398a2b792b16287329671826197318621762192a0a940914086b9b39898b6b296617587a375a392a3a27381732173a07398539543914390439671a4715471a37153714371973170317621) = box27686_24_gram1738_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61b8b19898b6b1766175b794b193817398a2b792b16287329671826197318621762192a0a940914086b9b39898b6b296617587a375a392a3a27381732173a07398539543914390439671a4715471a37153714371973170317621 box27686_24_gram1738_run0_eq (box27686_24_gram1738_run32_eq)

def box27686_24_gram1738 : Tree 12 := .close 45 0x61b8b19898b6b1766175b794b193817398a2b792b16287329671826197318621762192a0a940914086b9b39898b6b296617587a375a392a3a27381732173a07398539543914390439671a4715471a37153714371973170317621
private theorem box27686_24_gram1738_checked : box27686_24_gram1738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1737_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1738_run (by decide +kernel)

private def box27686_24_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1737_right.bind (run row27686Orientation.signs 20 0xb265b283b573b791b571b371b1766175b79475a3b193b7835273914387a1a3715371437197317621))).map Grid.toRows)
private def box27686_24_gram1739_run0 : Option (Grid 12) := box27686_24_gram1739_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1739_run0_eq : (box27686_24_gram1737_right.bind (run row27686Orientation.signs 20 0xb265b283b573b791b571b371b1766175b79475a3b193b7835273914387a1a3715371437197317621)) = box27686_24_gram1739_run0 := by decide +kernel

private theorem box27686_24_gram1739_run : box27686_24_gram1737_right.bind (run row27686Orientation.signs 20 0xb265b283b573b791b571b371b1766175b79475a3b193b7835273914387a1a3715371437197317621) = box27686_24_gram1739_run0 :=
  box27686_24_gram1739_run0_eq

def box27686_24_gram1739 : Tree 12 := .close 20 0xb265b283b573b791b571b371b1766175b79475a3b193b7835273914387a1a3715371437197317621
private theorem box27686_24_gram1739_checked : box27686_24_gram1739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1737_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1739_run (by decide +kernel)

def box27686_24_gram1737 : Tree 12 := .split 25 0x8621914090a38573b16282a1a94061a5a97475a382738173914353714031a6212130321043a787a3a2732173a073a3717031 1 7 (-43633568092963) box27686_24_gram1738 box27686_24_gram1739
private theorem box27686_24_gram1737_checked : box27686_24_gram1737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1735_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1737_run box27686_24_gram1737_left_eq box27686_24_gram1737_right_eq box27686_24_gram1738_checked box27686_24_gram1739_checked

def box27686_24_gram1735 : Tree 12 := .split 8 0x64a14031a62164a5617587a175a1a471 3 7 (25173532746442) box27686_24_gram1736 box27686_24_gram1737
private theorem box27686_24_gram1735_checked : box27686_24_gram1735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1731_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1735_run box27686_24_gram1735_left_eq box27686_24_gram1735_right_eq box27686_24_gram1736_checked box27686_24_gram1737_checked

def box27686_24_gram1731 : Tree 12 := .split 5 0x95745471437197317621 1 10 (128537770835581) box27686_24_gram1732 box27686_24_gram1735
private theorem box27686_24_gram1731_checked : box27686_24_gram1731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1730_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1731_run box27686_24_gram1731_left_eq box27686_24_gram1731_right_eq box27686_24_gram1732_checked box27686_24_gram1735_checked

private def box27686_24_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1730_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b19395439143b38143719540b176b1756175b794b16271325471973176215021914021303210617575a3827352732173537140312130321043a7957487a375a3b783217387a15471a3715371437197317621))).map Grid.toRows)
private def box27686_24_gram1740_run0 : Option (Grid 12) := box27686_24_gram1740_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1740_run0_eq : (box27686_24_gram1730_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b19395439143b38143719540b176b1756175b794b16271325471973176215021914021303210617575a3827352732173537140312130321043a7957487a375a3b783217387a15471a3715371437197317621)) = box27686_24_gram1740_run0 := by decide +kernel

private def box27686_24_gram1740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1740_run0.bind (run row27686Orientation.signs 15 0x21b6b265b593b193b283b371b19395439143b38143719540b176b1756175))).map Grid.toRows)
private def box27686_24_gram1740_run32 : Option (Grid 12) := box27686_24_gram1740_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1740_run32_eq : (box27686_24_gram1740_run0.bind (run row27686Orientation.signs 15 0x21b6b265b593b193b283b371b19395439143b38143719540b176b1756175)) = box27686_24_gram1740_run32 := by decide +kernel

private theorem box27686_24_gram1740_run : box27686_24_gram1730_right.bind (run row27686Orientation.signs 47 0x21b6b265b593b193b283b371b19395439143b38143719540b176b1756175b794b16271325471973176215021914021303210617575a3827352732173537140312130321043a7957487a375a3b783217387a15471a3715371437197317621) = box27686_24_gram1740_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x21b6b265b593b193b283b371b19395439143b38143719540b176b1756175b794b16271325471973176215021914021303210617575a3827352732173537140312130321043a7957487a375a3b783217387a15471a3715371437197317621 box27686_24_gram1740_run0_eq (box27686_24_gram1740_run32_eq)

def box27686_24_gram1740 : Tree 12 := .close 47 0x21b6b265b593b193b283b371b19395439143b38143719540b176b1756175b794b16271325471973176215021914021303210617575a3827352732173537140312130321043a7957487a375a3b783217387a15471a3715371437197317621
private theorem box27686_24_gram1740_checked : box27686_24_gram1740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1730_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1740_run (by decide +kernel)

def box27686_24_gram1730 : Tree 12 := .split 21 0x2130321061a521737032a6212130321061a5a27321739140213032104031a6212130321043a7a2732173 1 7 (-37951765890128) box27686_24_gram1731 box27686_24_gram1740
theorem box27686_24_gram1730_checked : box27686_24_gram1730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1729_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1730_run box27686_24_gram1730_left_eq box27686_24_gram1730_right_eq box27686_24_gram1731_checked box27686_24_gram1740_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
