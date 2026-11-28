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
private def box27686_21_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1734_right.bind (run row27686Orientation.signs 3 0x327043717031))).map Grid.toRows)
private def box27686_21_gram1774_run0 : Option (Grid 12) := box27686_21_gram1774_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1774_run0_eq : (box27686_21_gram1734_right.bind (run row27686Orientation.signs 3 0x327043717031)) = box27686_21_gram1774_run0 := by decide +kernel

private theorem box27686_21_gram1774_run : box27686_21_gram1734_right.bind (run row27686Orientation.signs 3 0x327043717031) = box27686_21_gram1774_run0 :=
  box27686_21_gram1774_run0_eq

private def box27686_21_gram1774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1774_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram1774_left : Option (Grid 12) := box27686_21_gram1774_leftRows.map Grid.ofRows
private theorem box27686_21_gram1774_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1774_run0 0 0 1 10 (139263774643868) false = box27686_21_gram1774_left := by decide +kernel

private def box27686_21_gram1774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1774_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram1774_right : Option (Grid 12) := box27686_21_gram1774_rightRows.map Grid.ofRows
private theorem box27686_21_gram1774_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1774_run0 0 0 1 10 (139263774643868) true = box27686_21_gram1774_right := by decide +kernel

private def box27686_21_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1774_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_21_gram1775_run0 : Option (Grid 12) := box27686_21_gram1775_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1775_run0_eq : (box27686_21_gram1774_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_21_gram1775_run0 := by decide +kernel

private theorem box27686_21_gram1775_run : box27686_21_gram1774_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_21_gram1775_run0 :=
  box27686_21_gram1775_run0_eq

private def box27686_21_gram1775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1775_run0 0 0 3 7 (101062625376039) false).map Grid.toRows)
private def box27686_21_gram1775_left : Option (Grid 12) := box27686_21_gram1775_leftRows.map Grid.ofRows
private theorem box27686_21_gram1775_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1775_run0 0 0 3 7 (101062625376039) false = box27686_21_gram1775_left := by decide +kernel

private def box27686_21_gram1775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1775_run0 0 0 3 7 (101062625376039) true).map Grid.toRows)
private def box27686_21_gram1775_right : Option (Grid 12) := box27686_21_gram1775_rightRows.map Grid.ofRows
private theorem box27686_21_gram1775_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1775_run0 0 0 3 7 (101062625376039) true = box27686_21_gram1775_right := by decide +kernel

private def box27686_21_gram1776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1775_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_21_gram1776_run0 : Option (Grid 12) := box27686_21_gram1776_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1776_run0_eq : (box27686_21_gram1775_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_21_gram1776_run0 := by decide +kernel

private theorem box27686_21_gram1776_run : box27686_21_gram1775_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_21_gram1776_run0 :=
  box27686_21_gram1776_run0_eq

private def box27686_21_gram1776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1776_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram1776_left : Option (Grid 12) := box27686_21_gram1776_leftRows.map Grid.ofRows
private theorem box27686_21_gram1776_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1776_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1776_left := by decide +kernel

private def box27686_21_gram1776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1776_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram1776_right : Option (Grid 12) := box27686_21_gram1776_rightRows.map Grid.ofRows
private theorem box27686_21_gram1776_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1776_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1776_right := by decide +kernel

private def box27686_21_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1776_left.bind (run row27686Orientation.signs 7 0x4031327032a7a072a37143717031))).map Grid.toRows)
private def box27686_21_gram1777_run0 : Option (Grid 12) := box27686_21_gram1777_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1777_run0_eq : (box27686_21_gram1776_left.bind (run row27686Orientation.signs 7 0x4031327032a7a072a37143717031)) = box27686_21_gram1777_run0 := by decide +kernel

private theorem box27686_21_gram1777_run : box27686_21_gram1776_left.bind (run row27686Orientation.signs 7 0x4031327032a7a072a37143717031) = box27686_21_gram1777_run0 :=
  box27686_21_gram1777_run0_eq

private def box27686_21_gram1777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1777_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1777_left : Option (Grid 12) := box27686_21_gram1777_leftRows.map Grid.ofRows
private theorem box27686_21_gram1777_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1777_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1777_left := by decide +kernel

private def box27686_21_gram1777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1777_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1777_right : Option (Grid 12) := box27686_21_gram1777_rightRows.map Grid.ofRows
private theorem box27686_21_gram1777_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1777_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1777_right := by decide +kernel

private def box27686_21_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1777_left.bind (run row27686Orientation.signs 7 0x76536372547187a375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1778_run0 : Option (Grid 12) := box27686_21_gram1778_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1778_run0_eq : (box27686_21_gram1777_left.bind (run row27686Orientation.signs 7 0x76536372547187a375a1a471a371)) = box27686_21_gram1778_run0 := by decide +kernel

private theorem box27686_21_gram1778_run : box27686_21_gram1777_left.bind (run row27686Orientation.signs 7 0x76536372547187a375a1a471a371) = box27686_21_gram1778_run0 :=
  box27686_21_gram1778_run0_eq

private def box27686_21_gram1778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1778_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1778_left : Option (Grid 12) := box27686_21_gram1778_leftRows.map Grid.ofRows
private theorem box27686_21_gram1778_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1778_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1778_left := by decide +kernel

private def box27686_21_gram1778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1778_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1778_right : Option (Grid 12) := box27686_21_gram1778_rightRows.map Grid.ofRows
private theorem box27686_21_gram1778_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1778_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1778_right := by decide +kernel

private def box27686_21_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1778_left.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b8967586756175957186217621984061a5857382739753a653765363529541854184a09740213021a784938193a2735273807391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1779_run0 : Option (Grid 12) := box27686_21_gram1779_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1779_run0_eq : (box27686_21_gram1778_left.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b8967586756175957186217621984061a5857382739753a653765363529541854184a09740213021a784938193a2735273807391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270)) = box27686_21_gram1779_run0 := by decide +kernel

private def box27686_21_gram1779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1779_run0.bind (run row27686Orientation.signs 19 0x409898b696718671762186b996b8967586756175957186217621984061a5857382739753a653))).map Grid.toRows)
private def box27686_21_gram1779_run32 : Option (Grid 12) := box27686_21_gram1779_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1779_run32_eq : (box27686_21_gram1779_run0.bind (run row27686Orientation.signs 19 0x409898b696718671762186b996b8967586756175957186217621984061a5857382739753a653)) = box27686_21_gram1779_run32 := by decide +kernel

private theorem box27686_21_gram1779_run : box27686_21_gram1778_left.bind (run row27686Orientation.signs 51 0x409898b696718671762186b996b8967586756175957186217621984061a5857382739753a653765363529541854184a09740213021a784938193a2735273807391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270) = box27686_21_gram1779_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409898b696718671762186b996b8967586756175957186217621984061a5857382739753a653765363529541854184a09740213021a784938193a2735273807391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270 box27686_21_gram1779_run0_eq (box27686_21_gram1779_run32_eq)

def box27686_21_gram1779 : Tree 12 := .close 51 0x409898b696718671762186b996b8967586756175957186217621984061a5857382739753a653765363529541854184a09740213021a784938193a2735273807391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270
private theorem box27686_21_gram1779_checked : box27686_21_gram1779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1778_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1779_run (by decide +kernel)

private def box27686_21_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1778_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b8967586756175957186217621984061a59753a6537653635252a19541854184a082a02130632021a7849381938573a2735273807391434031602198a03270a940213043a732a787a3a0738073a0726072a37153717031))).map Grid.toRows)
private def box27686_21_gram1780_run0 : Option (Grid 12) := box27686_21_gram1780_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1780_run0_eq : (box27686_21_gram1778_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b8967586756175957186217621984061a59753a6537653635252a19541854184a082a02130632021a7849381938573a2735273807391434031602198a03270a940213043a732a787a3a0738073a0726072a37153717031)) = box27686_21_gram1780_run0 := by decide +kernel

private def box27686_21_gram1780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1780_run0.bind (run row27686Orientation.signs 17 0x108381a280a2826186b996b8967586756175957186217621984061a59753a6537653))).map Grid.toRows)
private def box27686_21_gram1780_run32 : Option (Grid 12) := box27686_21_gram1780_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1780_run32_eq : (box27686_21_gram1780_run0.bind (run row27686Orientation.signs 17 0x108381a280a2826186b996b8967586756175957186217621984061a59753a6537653)) = box27686_21_gram1780_run32 := by decide +kernel

private theorem box27686_21_gram1780_run : box27686_21_gram1778_right.bind (run row27686Orientation.signs 49 0x108381a280a2826186b996b8967586756175957186217621984061a59753a6537653635252a19541854184a082a02130632021a7849381938573a2735273807391434031602198a03270a940213043a732a787a3a0738073a0726072a37153717031) = box27686_21_gram1780_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x108381a280a2826186b996b8967586756175957186217621984061a59753a6537653635252a19541854184a082a02130632021a7849381938573a2735273807391434031602198a03270a940213043a732a787a3a0738073a0726072a37153717031 box27686_21_gram1780_run0_eq (box27686_21_gram1780_run32_eq)

def box27686_21_gram1780 : Tree 12 := .close 49 0x108381a280a2826186b996b8967586756175957186217621984061a59753a6537653635252a19541854184a082a02130632021a7849381938573a2735273807391434031602198a03270a940213043a732a787a3a0738073a0726072a37153717031
private theorem box27686_21_gram1780_checked : box27686_21_gram1780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1778_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1780_run (by decide +kernel)

def box27686_21_gram1778 : Tree 12 := .split 7 0x76536372547187a375a1a471a371 3 7 (95129900223887) box27686_21_gram1779 box27686_21_gram1780
private theorem box27686_21_gram1778_checked : box27686_21_gram1778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1777_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1778_run box27686_21_gram1778_left_eq box27686_21_gram1778_right_eq box27686_21_gram1779_checked box27686_21_gram1780_checked

private def box27686_21_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1777_right.bind (run row27686Orientation.signs 32 0x98b698a3a9839643a372967186716471a2717621a321632198a02130321032a721a76475617587a380a3a2736472a372a2717621a321a9402130321021a76152a27152714271a0514231503121306320321021a75073975376a25371a2719541213032a721a7a27375a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram1781_run0 : Option (Grid 12) := box27686_21_gram1781_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1781_run0_eq : (box27686_21_gram1777_right.bind (run row27686Orientation.signs 32 0x98b698a3a9839643a372967186716471a2717621a321632198a02130321032a721a76475617587a380a3a2736472a372a2717621a321a9402130321021a76152a27152714271a0514231503121306320321021a75073975376a25371a2719541213032a721a7a27375a154a1a471a371)) = box27686_21_gram1781_run0 := by decide +kernel

private def box27686_21_gram1781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1781_run0.bind (run row27686Orientation.signs 24 0x98b698a3a9839643a372967186716471a2717621a321632198a02130321032a721a76475617587a380a3a2736472a372))).map Grid.toRows)
private def box27686_21_gram1781_run32 : Option (Grid 12) := box27686_21_gram1781_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1781_run32_eq : (box27686_21_gram1781_run0.bind (run row27686Orientation.signs 24 0x98b698a3a9839643a372967186716471a2717621a321632198a02130321032a721a76475617587a380a3a2736472a372)) = box27686_21_gram1781_run32 := by decide +kernel

private theorem box27686_21_gram1781_run : box27686_21_gram1777_right.bind (run row27686Orientation.signs 56 0x98b698a3a9839643a372967186716471a2717621a321632198a02130321032a721a76475617587a380a3a2736472a372a2717621a321a9402130321021a76152a27152714271a0514231503121306320321021a75073975376a25371a2719541213032a721a7a27375a154a1a471a371) = box27686_21_gram1781_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x98b698a3a9839643a372967186716471a2717621a321632198a02130321032a721a76475617587a380a3a2736472a372a2717621a321a9402130321021a76152a27152714271a0514231503121306320321021a75073975376a25371a2719541213032a721a7a27375a154a1a471a371 box27686_21_gram1781_run0_eq (box27686_21_gram1781_run32_eq)

def box27686_21_gram1781 : Tree 12 := .close 56 0x98b698a3a9839643a372967186716471a2717621a321632198a02130321032a721a76475617587a380a3a2736472a372a2717621a321a9402130321021a76152a27152714271a0514231503121306320321021a75073975376a25371a2719541213032a721a7a27375a154a1a471a371
private theorem box27686_21_gram1781_checked : box27686_21_gram1781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1777_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1781_run (by decide +kernel)

def box27686_21_gram1777 : Tree 12 := .split 7 0x4031327032a7a072a37143717031 1 10 (127832457398717) box27686_21_gram1778 box27686_21_gram1781
private theorem box27686_21_gram1777_checked : box27686_21_gram1777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1776_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1777_run box27686_21_gram1777_left_eq box27686_21_gram1777_right_eq box27686_21_gram1778_checked box27686_21_gram1781_checked

private def box27686_21_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1776_right.bind (run row27686Orientation.signs 32 0x21a7a273a372321021a7a273a3722130321021a7a273a3722130321021a7a273a37232a02130a273a37232a0a27391435371327043a732a7a073a072607275a15471a37143717031))).map Grid.toRows)
private def box27686_21_gram1782_run0 : Option (Grid 12) := box27686_21_gram1782_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1782_run0_eq : (box27686_21_gram1776_right.bind (run row27686Orientation.signs 32 0x21a7a273a372321021a7a273a3722130321021a7a273a3722130321021a7a273a37232a02130a273a37232a0a27391435371327043a732a7a073a072607275a15471a37143717031)) = box27686_21_gram1782_run0 := by decide +kernel

private def box27686_21_gram1782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1782_run0.bind (run row27686Orientation.signs 4 0x21a7a273a3723210))).map Grid.toRows)
private def box27686_21_gram1782_run32 : Option (Grid 12) := box27686_21_gram1782_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1782_run32_eq : (box27686_21_gram1782_run0.bind (run row27686Orientation.signs 4 0x21a7a273a3723210)) = box27686_21_gram1782_run32 := by decide +kernel

private theorem box27686_21_gram1782_run : box27686_21_gram1776_right.bind (run row27686Orientation.signs 36 0x21a7a273a372321021a7a273a3722130321021a7a273a3722130321021a7a273a37232a02130a273a37232a0a27391435371327043a732a7a073a072607275a15471a37143717031) = box27686_21_gram1782_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x21a7a273a372321021a7a273a3722130321021a7a273a3722130321021a7a273a37232a02130a273a37232a0a27391435371327043a732a7a073a072607275a15471a37143717031 box27686_21_gram1782_run0_eq (box27686_21_gram1782_run32_eq)

private def box27686_21_gram1782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1782_run32 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1782_left : Option (Grid 12) := box27686_21_gram1782_leftRows.map Grid.ofRows
private theorem box27686_21_gram1782_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1782_run32 0 0 1 10 (127832457398717) false = box27686_21_gram1782_left := by decide +kernel

private def box27686_21_gram1782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1782_run32 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1782_right : Option (Grid 12) := box27686_21_gram1782_rightRows.map Grid.ofRows
private theorem box27686_21_gram1782_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1782_run32 0 0 1 10 (127832457398717) true = box27686_21_gram1782_right := by decide +kernel

private def box27686_21_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1782_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198a0a94097402130321021a7617587a38073a372a271a05170514051503176212130321021a761a550739753a653765363525371a2715271954121306320321021a787a3527387a175a154a150a1a471a371a27121303210))).map Grid.toRows)
private def box27686_21_gram1783_run0 : Option (Grid 12) := box27686_21_gram1783_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1783_run0_eq : (box27686_21_gram1782_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198a0a94097402130321021a7617587a38073a372a271a05170514051503176212130321021a761a550739753a653765363525371a2715271954121306320321021a787a3527387a175a154a150a1a471a371a27121303210)) = box27686_21_gram1783_run0 := by decide +kernel

private def box27686_21_gram1783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1783_run0.bind (run row27686Orientation.signs 18 0x86b996b898b696758671762198a0a94097402130321021a7617587a38073a372a271a051))).map Grid.toRows)
private def box27686_21_gram1783_run32 : Option (Grid 12) := box27686_21_gram1783_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1783_run32_eq : (box27686_21_gram1783_run0.bind (run row27686Orientation.signs 18 0x86b996b898b696758671762198a0a94097402130321021a7617587a38073a372a271a051)) = box27686_21_gram1783_run32 := by decide +kernel

private theorem box27686_21_gram1783_run : box27686_21_gram1782_left.bind (run row27686Orientation.signs 50 0x86b996b898b696758671762198a0a94097402130321021a7617587a38073a372a271a05170514051503176212130321021a761a550739753a653765363525371a2715271954121306320321021a787a3527387a175a154a150a1a471a371a27121303210) = box27686_21_gram1783_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86b996b898b696758671762198a0a94097402130321021a7617587a38073a372a271a05170514051503176212130321021a761a550739753a653765363525371a2715271954121306320321021a787a3527387a175a154a150a1a471a371a27121303210 box27686_21_gram1783_run0_eq (box27686_21_gram1783_run32_eq)

def box27686_21_gram1783 : Tree 12 := .close 50 0x86b996b898b696758671762198a0a94097402130321021a7617587a38073a372a271a05170514051503176212130321021a761a550739753a653765363525371a2715271954121306320321021a787a3527387a175a154a150a1a471a371a27121303210
private theorem box27686_21_gram1783_checked : box27686_21_gram1783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1782_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1783_run (by decide +kernel)

private def box27686_21_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1782_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_21_gram1784_run0 : Option (Grid 12) := box27686_21_gram1784_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1784_run0_eq : (box27686_21_gram1782_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_21_gram1784_run0 := by decide +kernel

private theorem box27686_21_gram1784_run : box27686_21_gram1782_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_21_gram1784_run0 :=
  box27686_21_gram1784_run0_eq

def box27686_21_gram1784 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_21_gram1784_checked : box27686_21_gram1784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1782_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1784_run (by decide +kernel)

def box27686_21_gram1782 : Tree 12 := .split 36 0x21a7a273a372321021a7a273a3722130321021a7a273a3722130321021a7a273a37232a02130a273a37232a0a27391435371327043a732a7a073a072607275a15471a37143717031 1 10 (127832457398717) box27686_21_gram1783 box27686_21_gram1784
private theorem box27686_21_gram1782_checked : box27686_21_gram1782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1776_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1782_run box27686_21_gram1782_left_eq box27686_21_gram1782_right_eq box27686_21_gram1783_checked box27686_21_gram1784_checked

def box27686_21_gram1776 : Tree 12 := .split 2 0x43a7a371 1 7 (-36381919437511) box27686_21_gram1777 box27686_21_gram1782
private theorem box27686_21_gram1776_checked : box27686_21_gram1776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1775_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1776_run box27686_21_gram1776_left_eq box27686_21_gram1776_right_eq box27686_21_gram1777_checked box27686_21_gram1782_checked

private def box27686_21_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1775_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_21_gram1785_run0 : Option (Grid 12) := box27686_21_gram1785_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1785_run0_eq : (box27686_21_gram1775_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_21_gram1785_run0 := by decide +kernel

private theorem box27686_21_gram1785_run : box27686_21_gram1775_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_21_gram1785_run0 :=
  box27686_21_gram1785_run0_eq

private def box27686_21_gram1785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1785_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram1785_left : Option (Grid 12) := box27686_21_gram1785_leftRows.map Grid.ofRows
private theorem box27686_21_gram1785_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1785_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1785_left := by decide +kernel

private def box27686_21_gram1785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1785_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram1785_right : Option (Grid 12) := box27686_21_gram1785_rightRows.map Grid.ofRows
private theorem box27686_21_gram1785_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1785_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1785_right := by decide +kernel

private def box27686_21_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1785_left.bind (run row27686Orientation.signs 7 0x21309143327043a732a7a3717031))).map Grid.toRows)
private def box27686_21_gram1786_run0 : Option (Grid 12) := box27686_21_gram1786_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1786_run0_eq : (box27686_21_gram1785_left.bind (run row27686Orientation.signs 7 0x21309143327043a732a7a3717031)) = box27686_21_gram1786_run0 := by decide +kernel

private theorem box27686_21_gram1786_run : box27686_21_gram1785_left.bind (run row27686Orientation.signs 7 0x21309143327043a732a7a3717031) = box27686_21_gram1786_run0 :=
  box27686_21_gram1786_run0_eq

private def box27686_21_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1786_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1786_left : Option (Grid 12) := box27686_21_gram1786_leftRows.map Grid.ofRows
private theorem box27686_21_gram1786_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1786_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1786_left := by decide +kernel

private def box27686_21_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1786_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1786_right : Option (Grid 12) := box27686_21_gram1786_rightRows.map Grid.ofRows
private theorem box27686_21_gram1786_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1786_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1786_right := by decide +kernel

private def box27686_21_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1786_left.bind (run row27686Orientation.signs 11 0x54719541602184a721a787a375a154a1a471a371a271))).map Grid.toRows)
private def box27686_21_gram1787_run0 : Option (Grid 12) := box27686_21_gram1787_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1787_run0_eq : (box27686_21_gram1786_left.bind (run row27686Orientation.signs 11 0x54719541602184a721a787a375a154a1a471a371a271)) = box27686_21_gram1787_run0 := by decide +kernel

private theorem box27686_21_gram1787_run : box27686_21_gram1786_left.bind (run row27686Orientation.signs 11 0x54719541602184a721a787a375a154a1a471a371a271) = box27686_21_gram1787_run0 :=
  box27686_21_gram1787_run0_eq

private def box27686_21_gram1787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1787_run0 0 0 3 7 (106995350528191) false).map Grid.toRows)
private def box27686_21_gram1787_left : Option (Grid 12) := box27686_21_gram1787_leftRows.map Grid.ofRows
private theorem box27686_21_gram1787_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1787_run0 0 0 3 7 (106995350528191) false = box27686_21_gram1787_left := by decide +kernel

private def box27686_21_gram1787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1787_run0 0 0 3 7 (106995350528191) true).map Grid.toRows)
private def box27686_21_gram1787_right : Option (Grid 12) := box27686_21_gram1787_rightRows.map Grid.ofRows
private theorem box27686_21_gram1787_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1787_run0 0 0 3 7 (106995350528191) true = box27686_21_gram1787_right := by decide +kernel

private def box27686_21_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1787_left.bind (run row27686Orientation.signs 32 0x81628132826182a0321086b996b821a796758675617598439571a2718621762184a098409740213021a761a585738073a65376539143635252a18571a271403184a082a032702130632043a732a787a35273a07380739753a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1788_run0 : Option (Grid 12) := box27686_21_gram1788_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1788_run0_eq : (box27686_21_gram1787_left.bind (run row27686Orientation.signs 32 0x81628132826182a0321086b996b821a796758675617598439571a2718621762184a098409740213021a761a585738073a65376539143635252a18571a271403184a082a032702130632043a732a787a35273a07380739753a0726072a3715371437170313270)) = box27686_21_gram1788_run0 := by decide +kernel

private def box27686_21_gram1788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1788_run0.bind (run row27686Orientation.signs 19 0x81628132826182a0321086b996b821a796758675617598439571a2718621762184a098409740))).map Grid.toRows)
private def box27686_21_gram1788_run32 : Option (Grid 12) := box27686_21_gram1788_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1788_run32_eq : (box27686_21_gram1788_run0.bind (run row27686Orientation.signs 19 0x81628132826182a0321086b996b821a796758675617598439571a2718621762184a098409740)) = box27686_21_gram1788_run32 := by decide +kernel

private theorem box27686_21_gram1788_run : box27686_21_gram1787_left.bind (run row27686Orientation.signs 51 0x81628132826182a0321086b996b821a796758675617598439571a2718621762184a098409740213021a761a585738073a65376539143635252a18571a271403184a082a032702130632043a732a787a35273a07380739753a0726072a3715371437170313270) = box27686_21_gram1788_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81628132826182a0321086b996b821a796758675617598439571a2718621762184a098409740213021a761a585738073a65376539143635252a18571a271403184a082a032702130632043a732a787a35273a07380739753a0726072a3715371437170313270 box27686_21_gram1788_run0_eq (box27686_21_gram1788_run32_eq)

def box27686_21_gram1788 : Tree 12 := .close 51 0x81628132826182a0321086b996b821a796758675617598439571a2718621762184a098409740213021a761a585738073a65376539143635252a18571a271403184a082a032702130632043a732a787a35273a07380739753a0726072a3715371437170313270
private theorem box27686_21_gram1788_checked : box27686_21_gram1788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1787_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1788_run (by decide +kernel)

private def box27686_21_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1787_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637598a387a385a386738573a372635252a19571a2717621a321a940984097402130321021a791436152703252a1a271527132719541403184a02130632043a732a787a3a0738073a072a3715371437197317031))).map Grid.toRows)
private def box27686_21_gram1789_run0 : Option (Grid 12) := box27686_21_gram1789_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1789_run0_eq : (box27686_21_gram1787_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637598a387a385a386738573a372635252a19571a2717621a321a940984097402130321021a791436152703252a1a271527132719541403184a02130632043a732a787a3a0738073a072a3715371437197317031)) = box27686_21_gram1789_run0 := by decide +kernel

private def box27686_21_gram1789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1789_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b696758675637598a387a385a386738573a372635252a19571))).map Grid.toRows)
private def box27686_21_gram1789_run32 : Option (Grid 12) := box27686_21_gram1789_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1789_run32_eq : (box27686_21_gram1789_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b696758675637598a387a385a386738573a372635252a19571)) = box27686_21_gram1789_run32 := by decide +kernel

private theorem box27686_21_gram1789_run : box27686_21_gram1787_right.bind (run row27686Orientation.signs 48 0x63b996b8b39898b696758675637598a387a385a386738573a372635252a19571a2717621a321a940984097402130321021a791436152703252a1a271527132719541403184a02130632043a732a787a3a0738073a072a3715371437197317031) = box27686_21_gram1789_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b696758675637598a387a385a386738573a372635252a19571a2717621a321a940984097402130321021a791436152703252a1a271527132719541403184a02130632043a732a787a3a0738073a072a3715371437197317031 box27686_21_gram1789_run0_eq (box27686_21_gram1789_run32_eq)

def box27686_21_gram1789 : Tree 12 := .close 48 0x63b996b8b39898b696758675637598a387a385a386738573a372635252a19571a2717621a321a940984097402130321021a791436152703252a1a271527132719541403184a02130632043a732a787a3a0738073a072a3715371437197317031
private theorem box27686_21_gram1789_checked : box27686_21_gram1789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1787_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1789_run (by decide +kernel)

def box27686_21_gram1787 : Tree 12 := .split 11 0x54719541602184a721a787a375a154a1a471a371a271 3 7 (106995350528191) box27686_21_gram1788 box27686_21_gram1789
private theorem box27686_21_gram1787_checked : box27686_21_gram1787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1786_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1787_run box27686_21_gram1787_left_eq box27686_21_gram1787_right_eq box27686_21_gram1788_checked box27686_21_gram1789_checked

private def box27686_21_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1786_right.bind (run row27686Orientation.signs 8 0x321021a7a271213032a721a7a371a271))).map Grid.toRows)
private def box27686_21_gram1790_run0 : Option (Grid 12) := box27686_21_gram1790_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1790_run0_eq : (box27686_21_gram1786_right.bind (run row27686Orientation.signs 8 0x321021a7a271213032a721a7a371a271)) = box27686_21_gram1790_run0 := by decide +kernel

private theorem box27686_21_gram1790_run : box27686_21_gram1786_right.bind (run row27686Orientation.signs 8 0x321021a7a271213032a721a7a371a271) = box27686_21_gram1790_run0 :=
  box27686_21_gram1790_run0_eq

def box27686_21_gram1790 : Tree 12 := .close 8 0x321021a7a271213032a721a7a371a271
private theorem box27686_21_gram1790_checked : box27686_21_gram1790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1786_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1790_run (by decide +kernel)

def box27686_21_gram1786 : Tree 12 := .split 7 0x21309143327043a732a7a3717031 1 10 (127832457398717) box27686_21_gram1787 box27686_21_gram1790
private theorem box27686_21_gram1786_checked : box27686_21_gram1786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1785_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1786_run box27686_21_gram1786_left_eq box27686_21_gram1786_right_eq box27686_21_gram1787_checked box27686_21_gram1790_checked

private def box27686_21_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1785_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_21_gram1791_run0 : Option (Grid 12) := box27686_21_gram1791_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1791_run0_eq : (box27686_21_gram1785_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271a3212130321021a7a2712130321032a721a7a371a271)) = box27686_21_gram1791_run0 := by decide +kernel

private theorem box27686_21_gram1791_run : box27686_21_gram1785_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271a3212130321021a7a2712130321032a721a7a371a271) = box27686_21_gram1791_run0 :=
  box27686_21_gram1791_run0_eq

def box27686_21_gram1791 : Tree 12 := .close 15 0x21a7a273a372a271a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_21_gram1791_checked : box27686_21_gram1791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1785_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1791_run (by decide +kernel)

def box27686_21_gram1785 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 7 (-36381919437511) box27686_21_gram1786 box27686_21_gram1791
private theorem box27686_21_gram1785_checked : box27686_21_gram1785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1775_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1785_run box27686_21_gram1785_left_eq box27686_21_gram1785_right_eq box27686_21_gram1786_checked box27686_21_gram1791_checked

def box27686_21_gram1775 : Tree 12 := .split 1 0xa471 3 7 (101062625376039) box27686_21_gram1776 box27686_21_gram1785
private theorem box27686_21_gram1775_checked : box27686_21_gram1775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1774_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1775_run box27686_21_gram1775_left_eq box27686_21_gram1775_right_eq box27686_21_gram1776_checked box27686_21_gram1785_checked

private def box27686_21_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1774_right.bind (run row27686Orientation.signs 10 0x70a2a05150312130534132a7a273504354a1a371))).map Grid.toRows)
private def box27686_21_gram1792_run0 : Option (Grid 12) := box27686_21_gram1792_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1792_run0_eq : (box27686_21_gram1774_right.bind (run row27686Orientation.signs 10 0x70a2a05150312130534132a7a273504354a1a371)) = box27686_21_gram1792_run0 := by decide +kernel

private theorem box27686_21_gram1792_run : box27686_21_gram1774_right.bind (run row27686Orientation.signs 10 0x70a2a05150312130534132a7a273504354a1a371) = box27686_21_gram1792_run0 :=
  box27686_21_gram1792_run0_eq

private def box27686_21_gram1792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1792_run0 0 0 3 7 (101062625376039) false).map Grid.toRows)
private def box27686_21_gram1792_left : Option (Grid 12) := box27686_21_gram1792_leftRows.map Grid.ofRows
private theorem box27686_21_gram1792_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1792_run0 0 0 3 7 (101062625376039) false = box27686_21_gram1792_left := by decide +kernel

private def box27686_21_gram1792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1792_run0 0 0 3 7 (101062625376039) true).map Grid.toRows)
private def box27686_21_gram1792_right : Option (Grid 12) := box27686_21_gram1792_rightRows.map Grid.ofRows
private theorem box27686_21_gram1792_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1792_run0 0 0 3 7 (101062625376039) true = box27686_21_gram1792_right := by decide +kernel

private def box27686_21_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1792_left.bind (run row27686Orientation.signs 17 0x21a7a273a372a3212130321021a7a273a37232712130321032a721a7a273a3713270))).map Grid.toRows)
private def box27686_21_gram1793_run0 : Option (Grid 12) := box27686_21_gram1793_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1793_run0_eq : (box27686_21_gram1792_left.bind (run row27686Orientation.signs 17 0x21a7a273a372a3212130321021a7a273a37232712130321032a721a7a273a3713270)) = box27686_21_gram1793_run0 := by decide +kernel

private theorem box27686_21_gram1793_run : box27686_21_gram1792_left.bind (run row27686Orientation.signs 17 0x21a7a273a372a3212130321021a7a273a37232712130321032a721a7a273a3713270) = box27686_21_gram1793_run0 :=
  box27686_21_gram1793_run0_eq

def box27686_21_gram1793 : Tree 12 := .close 17 0x21a7a273a372a3212130321021a7a273a37232712130321032a721a7a273a3713270
private theorem box27686_21_gram1793_checked : box27686_21_gram1793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1792_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1793_run (by decide +kernel)

private def box27686_21_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1792_right.bind (run row27686Orientation.signs 10 0x321021a7a273a372a2713271213032a7a3713270))).map Grid.toRows)
private def box27686_21_gram1794_run0 : Option (Grid 12) := box27686_21_gram1794_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1794_run0_eq : (box27686_21_gram1792_right.bind (run row27686Orientation.signs 10 0x321021a7a273a372a2713271213032a7a3713270)) = box27686_21_gram1794_run0 := by decide +kernel

private theorem box27686_21_gram1794_run : box27686_21_gram1792_right.bind (run row27686Orientation.signs 10 0x321021a7a273a372a2713271213032a7a3713270) = box27686_21_gram1794_run0 :=
  box27686_21_gram1794_run0_eq

def box27686_21_gram1794 : Tree 12 := .close 10 0x321021a7a273a372a2713271213032a7a3713270
private theorem box27686_21_gram1794_checked : box27686_21_gram1794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1792_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1794_run (by decide +kernel)

def box27686_21_gram1792 : Tree 12 := .split 10 0x70a2a05150312130534132a7a273504354a1a371 3 7 (101062625376039) box27686_21_gram1793 box27686_21_gram1794
private theorem box27686_21_gram1792_checked : box27686_21_gram1792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1774_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1792_run box27686_21_gram1792_left_eq box27686_21_gram1792_right_eq box27686_21_gram1793_checked box27686_21_gram1794_checked

def box27686_21_gram1774 : Tree 12 := .split 3 0x327043717031 1 10 (139263774643868) box27686_21_gram1775 box27686_21_gram1792
theorem box27686_21_gram1774_checked : box27686_21_gram1774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1734_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1774_run box27686_21_gram1774_left_eq box27686_21_gram1774_right_eq box27686_21_gram1775_checked box27686_21_gram1792_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
