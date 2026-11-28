module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1547_right.bind (run row27686Orientation.signs 26 0x61a5a65376536352527332a075a3a273537132a0213075a3a273537132a075a3a273537132a0a2732173a03143a7a072a3717031))).map Grid.toRows)
private def box27686_21_gram1559_run0 : Option (Grid 12) := box27686_21_gram1559_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1559_run0_eq : (box27686_21_gram1547_right.bind (run row27686Orientation.signs 26 0x61a5a65376536352527332a075a3a273537132a0213075a3a273537132a075a3a273537132a0a2732173a03143a7a072a3717031)) = box27686_21_gram1559_run0 := by decide +kernel

private theorem box27686_21_gram1559_run : box27686_21_gram1547_right.bind (run row27686Orientation.signs 26 0x61a5a65376536352527332a075a3a273537132a0213075a3a273537132a075a3a273537132a0a2732173a03143a7a072a3717031) = box27686_21_gram1559_run0 :=
  box27686_21_gram1559_run0_eq

private def box27686_21_gram1559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1559_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram1559_left : Option (Grid 12) := box27686_21_gram1559_leftRows.map Grid.ofRows
private theorem box27686_21_gram1559_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1559_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1559_left := by decide +kernel

private def box27686_21_gram1559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1559_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram1559_right : Option (Grid 12) := box27686_21_gram1559_rightRows.map Grid.ofRows
private theorem box27686_21_gram1559_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1559_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1559_right := by decide +kernel

private def box27686_21_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1559_left.bind (run row27686Orientation.signs 10 0x762132a0a273217332a0a273a073a072a3717031))).map Grid.toRows)
private def box27686_21_gram1560_run0 : Option (Grid 12) := box27686_21_gram1560_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1560_run0_eq : (box27686_21_gram1559_left.bind (run row27686Orientation.signs 10 0x762132a0a273217332a0a273a073a072a3717031)) = box27686_21_gram1560_run0 := by decide +kernel

private theorem box27686_21_gram1560_run : box27686_21_gram1559_left.bind (run row27686Orientation.signs 10 0x762132a0a273217332a0a273a073a072a3717031) = box27686_21_gram1560_run0 :=
  box27686_21_gram1560_run0_eq

private def box27686_21_gram1560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1560_run0 0 0 1 10 (150023677044215) false).map Grid.toRows)
private def box27686_21_gram1560_left : Option (Grid 12) := box27686_21_gram1560_leftRows.map Grid.ofRows
private theorem box27686_21_gram1560_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1560_run0 0 0 1 10 (150023677044215) false = box27686_21_gram1560_left := by decide +kernel

private def box27686_21_gram1560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1560_run0 0 0 1 10 (150023677044215) true).map Grid.toRows)
private def box27686_21_gram1560_right : Option (Grid 12) := box27686_21_gram1560_rightRows.map Grid.ofRows
private theorem box27686_21_gram1560_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1560_run0 0 0 1 10 (150023677044215) true = box27686_21_gram1560_right := by decide +kernel

private def box27686_21_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1560_left.bind (run row27686Orientation.signs 9 0x32a06175a051705150315073537187a175a1))).map Grid.toRows)
private def box27686_21_gram1561_run0 : Option (Grid 12) := box27686_21_gram1561_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1561_run0_eq : (box27686_21_gram1560_left.bind (run row27686Orientation.signs 9 0x32a06175a051705150315073537187a175a1)) = box27686_21_gram1561_run0 := by decide +kernel

private theorem box27686_21_gram1561_run : box27686_21_gram1560_left.bind (run row27686Orientation.signs 9 0x32a06175a051705150315073537187a175a1) = box27686_21_gram1561_run0 :=
  box27686_21_gram1561_run0_eq

private def box27686_21_gram1561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1561_run0 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1561_left : Option (Grid 12) := box27686_21_gram1561_leftRows.map Grid.ofRows
private theorem box27686_21_gram1561_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1561_run0 0 0 3 7 (59533549310976) false = box27686_21_gram1561_left := by decide +kernel

private def box27686_21_gram1561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1561_run0 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1561_right : Option (Grid 12) := box27686_21_gram1561_rightRows.map Grid.ofRows
private theorem box27686_21_gram1561_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1561_run0 0 0 3 7 (59533549310976) true = box27686_21_gram1561_right := by decide +kernel

private def box27686_21_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1561_left.bind (run row27686Orientation.signs 32 0x21b6b2962186b17661a5b78586756175b79497a387a396a385a375a382a3b193a983b783b2838573a273a65387a2a382b16287327632826186b963b996b8b39898b6b29661a582a382738173a3729671867163719731a621762192a032a09840914084a761a587a390a380a3a27381732173a0738073a3727051a62132a0a94087a3a2732173a0735073a3727051403132a0a273a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_21_gram1562_run0 : Option (Grid 12) := box27686_21_gram1562_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1562_run0_eq : (box27686_21_gram1561_left.bind (run row27686Orientation.signs 32 0x21b6b2962186b17661a5b78586756175b79497a387a396a385a375a382a3b193a983b783b2838573a273a65387a2a382b16287327632826186b963b996b8b39898b6b29661a582a382738173a3729671867163719731a621762192a032a09840914084a761a587a390a380a3a27381732173a0738073a3727051a62132a0a94087a3a2732173a0735073a3727051403132a0a273a07350739143a072a371537143717031)) = box27686_21_gram1562_run0 := by decide +kernel

private def box27686_21_gram1562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1562_run0.bind (run row27686Orientation.signs 32 0x21b6b2962186b17661a5b78586756175b79497a387a396a385a375a382a3b193a983b783b2838573a273a65387a2a382b16287327632826186b963b996b8b39898b6b29661a582a382738173a3729671867163719731a621762192a032a09840914084a7))).map Grid.toRows)
private def box27686_21_gram1562_run32 : Option (Grid 12) := box27686_21_gram1562_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1562_run32_eq : (box27686_21_gram1562_run0.bind (run row27686Orientation.signs 32 0x21b6b2962186b17661a5b78586756175b79497a387a396a385a375a382a3b193a983b783b2838573a273a65387a2a382b16287327632826186b963b996b8b39898b6b29661a582a382738173a3729671867163719731a621762192a032a09840914084a7)) = box27686_21_gram1562_run32 := by decide +kernel

private def box27686_21_gram1562_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1562_run32.bind (run row27686Orientation.signs 18 0x21b6b2962186b17661a5b78586756175b79497a387a396a385a375a382a3b193a983b783))).map Grid.toRows)
private def box27686_21_gram1562_run64 : Option (Grid 12) := box27686_21_gram1562_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1562_run64_eq : (box27686_21_gram1562_run32.bind (run row27686Orientation.signs 18 0x21b6b2962186b17661a5b78586756175b79497a387a396a385a375a382a3b193a983b783)) = box27686_21_gram1562_run64 := by decide +kernel

private theorem box27686_21_gram1562_run : box27686_21_gram1561_left.bind (run row27686Orientation.signs 82 0x21b6b2962186b17661a5b78586756175b79497a387a396a385a375a382a3b193a983b783b2838573a273a65387a2a382b16287327632826186b963b996b8b39898b6b29661a582a382738173a3729671867163719731a621762192a032a09840914084a761a587a390a380a3a27381732173a0738073a3727051a62132a0a94087a3a2732173a0735073a3727051403132a0a273a07350739143a072a371537143717031) = box27686_21_gram1562_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x21b6b2962186b17661a5b78586756175b79497a387a396a385a375a382a3b193a983b783b2838573a273a65387a2a382b16287327632826186b963b996b8b39898b6b29661a582a382738173a3729671867163719731a621762192a032a09840914084a761a587a390a380a3a27381732173a0738073a3727051a62132a0a94087a3a2732173a0735073a3727051403132a0a273a07350739143a072a371537143717031 box27686_21_gram1562_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x21b6b2962186b17661a5b78586756175b79497a387a396a385a375a382a3b193a983b783b2838573a273a65387a2a382b16287327632826186b963b996b8b39898b6b29661a582a382738173a3729671867163719731a621762192a032a09840914084a7 box27686_21_gram1562_run32_eq (box27686_21_gram1562_run64_eq))

def box27686_21_gram1562 : Tree 12 := .close 82 0x21b6b2962186b17661a5b78586756175b79497a387a396a385a375a382a3b193a983b783b2838573a273a65387a2a382b16287327632826186b963b996b8b39898b6b29661a582a382738173a3729671867163719731a621762192a032a09840914084a761a587a390a380a3a27381732173a0738073a3727051a62132a0a94087a3a2732173a0735073a3727051403132a0a273a07350739143a072a371537143717031
private theorem box27686_21_gram1562_checked : box27686_21_gram1562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1561_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1562_run (by decide +kernel)

private def box27686_21_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1561_right.bind (run row27686Orientation.signs 31 0x96b898b6967186217621984084a7617587a382a380a3a273827381732173a37282a197314031762132a087a3a2732173a0739143a372a072a37143717031))).map Grid.toRows)
private def box27686_21_gram1563_run0 : Option (Grid 12) := box27686_21_gram1563_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1563_run0_eq : (box27686_21_gram1561_right.bind (run row27686Orientation.signs 31 0x96b898b6967186217621984084a7617587a382a380a3a273827381732173a37282a197314031762132a087a3a2732173a0739143a372a072a37143717031)) = box27686_21_gram1563_run0 := by decide +kernel

private theorem box27686_21_gram1563_run : box27686_21_gram1561_right.bind (run row27686Orientation.signs 31 0x96b898b6967186217621984084a7617587a382a380a3a273827381732173a37282a197314031762132a087a3a2732173a0739143a372a072a37143717031) = box27686_21_gram1563_run0 :=
  box27686_21_gram1563_run0_eq

def box27686_21_gram1563 : Tree 12 := .close 31 0x96b898b6967186217621984084a7617587a382a380a3a273827381732173a37282a197314031762132a087a3a2732173a0739143a372a072a37143717031
private theorem box27686_21_gram1563_checked : box27686_21_gram1563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1561_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1563_run (by decide +kernel)

def box27686_21_gram1561 : Tree 12 := .split 9 0x32a06175a051705150315073537187a175a1 3 7 (59533549310976) box27686_21_gram1562 box27686_21_gram1563
private theorem box27686_21_gram1561_checked : box27686_21_gram1561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1560_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1561_run box27686_21_gram1561_left_eq box27686_21_gram1561_right_eq box27686_21_gram1562_checked box27686_21_gram1563_checked

private def box27686_21_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1560_right.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba86867587a385a375a38573a672a37285715371a6217621a32163212130321032a721a7617587a375a3a273a37253717621a32132a02130321032a721a76175a27387a175a1a371a031))).map Grid.toRows)
private def box27686_21_gram1564_run0 : Option (Grid 12) := box27686_21_gram1564_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1564_run0_eq : (box27686_21_gram1560_right.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba86867587a385a375a38573a672a37285715371a6217621a32163212130321032a721a7617587a375a3a273a37253717621a32132a02130321032a721a76175a27387a175a1a371a031)) = box27686_21_gram1564_run0 := by decide +kernel

private def box27686_21_gram1564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1564_run0.bind (run row27686Orientation.signs 7 0xa3b6b3a6ba86867587a385a375a3))).map Grid.toRows)
private def box27686_21_gram1564_run32 : Option (Grid 12) := box27686_21_gram1564_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1564_run32_eq : (box27686_21_gram1564_run0.bind (run row27686Orientation.signs 7 0xa3b6b3a6ba86867587a385a375a3)) = box27686_21_gram1564_run32 := by decide +kernel

private theorem box27686_21_gram1564_run : box27686_21_gram1560_right.bind (run row27686Orientation.signs 39 0xa3b6b3a6ba86867587a385a375a38573a672a37285715371a6217621a32163212130321032a721a7617587a375a3a273a37253717621a32132a02130321032a721a76175a27387a175a1a371a031) = box27686_21_gram1564_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa3b6b3a6ba86867587a385a375a38573a672a37285715371a6217621a32163212130321032a721a7617587a375a3a273a37253717621a32132a02130321032a721a76175a27387a175a1a371a031 box27686_21_gram1564_run0_eq (box27686_21_gram1564_run32_eq)

def box27686_21_gram1564 : Tree 12 := .close 39 0xa3b6b3a6ba86867587a385a375a38573a672a37285715371a6217621a32163212130321032a721a7617587a375a3a273a37253717621a32132a02130321032a721a76175a27387a175a1a371a031
private theorem box27686_21_gram1564_checked : box27686_21_gram1564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1560_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1564_run (by decide +kernel)

def box27686_21_gram1560 : Tree 12 := .split 10 0x762132a0a273217332a0a273a073a072a3717031 1 10 (150023677044215) box27686_21_gram1561 box27686_21_gram1564
private theorem box27686_21_gram1560_checked : box27686_21_gram1560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1559_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1560_run box27686_21_gram1560_left_eq box27686_21_gram1560_right_eq box27686_21_gram1561_checked box27686_21_gram1564_checked

private def box27686_21_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1559_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a28621632192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a154a182a1647153715341a0317621602132a0a940213021a76175a17487a375a3a273a372a47153716451a0314031762132a02130321043a721a76175a17475a3a273a073a0725471a371437170317621))).map Grid.toRows)
private def box27686_21_gram1565_run0 : Option (Grid 12) := box27686_21_gram1565_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1565_run0_eq : (box27686_21_gram1559_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a28621632192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a154a182a1647153715341a0317621602132a0a940213021a76175a17487a375a3a273a372a47153716451a0314031762132a02130321043a721a76175a17475a3a273a073a0725471a371437170317621)) = box27686_21_gram1565_run0 := by decide +kernel

private def box27686_21_gram1565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1565_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b698a28621632192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a154a182a1647153715341a03176216021))).map Grid.toRows)
private def box27686_21_gram1565_run32 : Option (Grid 12) := box27686_21_gram1565_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1565_run32_eq : (box27686_21_gram1565_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b698a28621632192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a154a182a1647153715341a03176216021)) = box27686_21_gram1565_run32 := by decide +kernel

private theorem box27686_21_gram1565_run : box27686_21_gram1559_right.bind (run row27686Orientation.signs 63 0x63b996b8b39898b698a28621632192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a154a182a1647153715341a0317621602132a0a940213021a76175a17487a375a3a273a372a47153716451a0314031762132a02130321043a721a76175a17475a3a273a073a0725471a371437170317621) = box27686_21_gram1565_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x63b996b8b39898b698a28621632192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a154a182a1647153715341a0317621602132a0a940213021a76175a17487a375a3a273a372a47153716451a0314031762132a02130321043a721a76175a17475a3a273a073a0725471a371437170317621 box27686_21_gram1565_run0_eq (box27686_21_gram1565_run32_eq)

def box27686_21_gram1565 : Tree 12 := .close 63 0x63b996b8b39898b698a28621632192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a154a182a1647153715341a0317621602132a0a940213021a76175a17487a375a3a273a372a47153716451a0314031762132a02130321043a721a76175a17475a3a273a073a0725471a371437170317621
private theorem box27686_21_gram1565_checked : box27686_21_gram1565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1559_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1565_run (by decide +kernel)

def box27686_21_gram1559 : Tree 12 := .split 26 0x61a5a65376536352527332a075a3a273537132a0213075a3a273537132a075a3a273537132a0a2732173a03143a7a072a3717031 1 7 (-36381919437511) box27686_21_gram1560 box27686_21_gram1565
theorem box27686_21_gram1559_checked : box27686_21_gram1559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1547_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1559_run box27686_21_gram1559_left_eq box27686_21_gram1559_right_eq box27686_21_gram1560_checked box27686_21_gram1565_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
