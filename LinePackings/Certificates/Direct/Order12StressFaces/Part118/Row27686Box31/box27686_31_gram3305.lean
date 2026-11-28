module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram3305_run : box27686_31_gram3275_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3275_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3275_right

private def box27686_31_gram3305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3275_right 0 0 3 7 (104251351509759) false).map Grid.toRows)
private def box27686_31_gram3305_left : Option (Grid 12) := box27686_31_gram3305_leftRows.map Grid.ofRows
private theorem box27686_31_gram3305_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3275_right 0 0 3 7 (104251351509759) false = box27686_31_gram3305_left := by decide +kernel

private def box27686_31_gram3305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3275_right 0 0 3 7 (104251351509759) true).map Grid.toRows)
private def box27686_31_gram3305_right : Option (Grid 12) := box27686_31_gram3305_rightRows.map Grid.ofRows
private theorem box27686_31_gram3305_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3275_right 0 0 3 7 (104251351509759) true = box27686_31_gram3305_right := by decide +kernel

private def box27686_31_gram3306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3305_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_31_gram3306_run0 : Option (Grid 12) := box27686_31_gram3306_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3306_run0_eq : (box27686_31_gram3305_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_31_gram3306_run0 := by decide +kernel

private theorem box27686_31_gram3306_run : box27686_31_gram3305_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_31_gram3306_run0 :=
  box27686_31_gram3306_run0_eq

private def box27686_31_gram3306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3306_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram3306_left : Option (Grid 12) := box27686_31_gram3306_leftRows.map Grid.ofRows
private theorem box27686_31_gram3306_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3306_run0 0 0 1 10 (131267027983804) false = box27686_31_gram3306_left := by decide +kernel

private def box27686_31_gram3306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3306_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram3306_right : Option (Grid 12) := box27686_31_gram3306_rightRows.map Grid.ofRows
private theorem box27686_31_gram3306_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3306_run0 0 0 1 10 (131267027983804) true = box27686_31_gram3306_right := by decide +kernel

private def box27686_31_gram3307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3306_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_31_gram3307_run0 : Option (Grid 12) := box27686_31_gram3307_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3307_run0_eq : (box27686_31_gram3306_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_31_gram3307_run0 := by decide +kernel

private theorem box27686_31_gram3307_run : box27686_31_gram3306_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_31_gram3307_run0 :=
  box27686_31_gram3307_run0_eq

private def box27686_31_gram3307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3307_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram3307_left : Option (Grid 12) := box27686_31_gram3307_leftRows.map Grid.ofRows
private theorem box27686_31_gram3307_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3307_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram3307_left := by decide +kernel

private def box27686_31_gram3307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3307_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram3307_right : Option (Grid 12) := box27686_31_gram3307_rightRows.map Grid.ofRows
private theorem box27686_31_gram3307_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3307_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram3307_right := by decide +kernel

private def box27686_31_gram3308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3307_left.bind (run row27686Orientation.signs 10 0x954143a732a7914375a1a4715471a37143717651))).map Grid.toRows)
private def box27686_31_gram3308_run0 : Option (Grid 12) := box27686_31_gram3308_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3308_run0_eq : (box27686_31_gram3307_left.bind (run row27686Orientation.signs 10 0x954143a732a7914375a1a4715471a37143717651)) = box27686_31_gram3308_run0 := by decide +kernel

private theorem box27686_31_gram3308_run : box27686_31_gram3307_left.bind (run row27686Orientation.signs 10 0x954143a732a7914375a1a4715471a37143717651) = box27686_31_gram3308_run0 :=
  box27686_31_gram3308_run0_eq

private def box27686_31_gram3308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3308_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram3308_left : Option (Grid 12) := box27686_31_gram3308_leftRows.map Grid.ofRows
private theorem box27686_31_gram3308_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3308_run0 0 0 3 7 (98393156724221) false = box27686_31_gram3308_left := by decide +kernel

private def box27686_31_gram3308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3308_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram3308_right : Option (Grid 12) := box27686_31_gram3308_rightRows.map Grid.ofRows
private theorem box27686_31_gram3308_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3308_run0 0 0 3 7 (98393156724221) true = box27686_31_gram3308_right := by decide +kernel

private def box27686_31_gram3309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3308_left.bind (run row27686Orientation.signs 9 0x849363722130327032a7a072a37143717031))).map Grid.toRows)
private def box27686_31_gram3309_run0 : Option (Grid 12) := box27686_31_gram3309_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3309_run0_eq : (box27686_31_gram3308_left.bind (run row27686Orientation.signs 9 0x849363722130327032a7a072a37143717031)) = box27686_31_gram3309_run0 := by decide +kernel

private theorem box27686_31_gram3309_run : box27686_31_gram3308_left.bind (run row27686Orientation.signs 9 0x849363722130327032a7a072a37143717031) = box27686_31_gram3309_run0 :=
  box27686_31_gram3309_run0_eq

private def box27686_31_gram3309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3309_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3309_left : Option (Grid 12) := box27686_31_gram3309_leftRows.map Grid.ofRows
private theorem box27686_31_gram3309_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3309_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3309_left := by decide +kernel

private def box27686_31_gram3309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3309_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3309_right : Option (Grid 12) := box27686_31_gram3309_rightRows.map Grid.ofRows
private theorem box27686_31_gram3309_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3309_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3309_right := by decide +kernel

private def box27686_31_gram3310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3309_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b8967561758621762198406175762184a0974061a5827380739753a65376539143635253719541403143a787a35273a07375a154a152a1a471a371))).map Grid.toRows)
private def box27686_31_gram3310_run0 : Option (Grid 12) := box27686_31_gram3310_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3310_run0_eq : (box27686_31_gram3309_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b8967561758621762198406175762184a0974061a5827380739753a65376539143635253719541403143a787a35273a07375a154a152a1a471a371)) = box27686_31_gram3310_run0 := by decide +kernel

private def box27686_31_gram3310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3310_run0.bind (run row27686Orientation.signs 4 0x96b898b696718671))).map Grid.toRows)
private def box27686_31_gram3310_run32 : Option (Grid 12) := box27686_31_gram3310_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3310_run32_eq : (box27686_31_gram3310_run0.bind (run row27686Orientation.signs 4 0x96b898b696718671)) = box27686_31_gram3310_run32 := by decide +kernel

private theorem box27686_31_gram3310_run : box27686_31_gram3309_left.bind (run row27686Orientation.signs 36 0x96b898b696718671762186b996b8967561758621762198406175762184a0974061a5827380739753a65376539143635253719541403143a787a35273a07375a154a152a1a471a371) = box27686_31_gram3310_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898b696718671762186b996b8967561758621762198406175762184a0974061a5827380739753a65376539143635253719541403143a787a35273a07375a154a152a1a471a371 box27686_31_gram3310_run0_eq (box27686_31_gram3310_run32_eq)

def box27686_31_gram3310 : Tree 12 := .close 36 0x96b898b696718671762186b996b8967561758621762198406175762184a0974061a5827380739753a65376539143635253719541403143a787a35273a07375a154a152a1a471a371
private theorem box27686_31_gram3310_checked : box27686_31_gram3310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3309_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3310_run (by decide +kernel)

private def box27686_31_gram3311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3309_right.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b69675617586217621984061759571762184a0974021a761a5a273827380739753a65376539143635252a1537195414031213043a732a787a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram3311_run0 : Option (Grid 12) := box27686_31_gram3311_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3311_run0_eq : (box27686_31_gram3309_right.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b69675617586217621984061759571762184a0974021a761a5a273827380739753a65376539143635252a1537195414031213043a732a787a35273a07375a154a1a471a371)) = box27686_31_gram3311_run0 := by decide +kernel

private def box27686_31_gram3311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3311_run0.bind (run row27686Orientation.signs 9 0x108380728162826186b996b898b696756175))).map Grid.toRows)
private def box27686_31_gram3311_run32 : Option (Grid 12) := box27686_31_gram3311_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3311_run32_eq : (box27686_31_gram3311_run0.bind (run row27686Orientation.signs 9 0x108380728162826186b996b898b696756175)) = box27686_31_gram3311_run32 := by decide +kernel

private theorem box27686_31_gram3311_run : box27686_31_gram3309_right.bind (run row27686Orientation.signs 41 0x108380728162826186b996b898b69675617586217621984061759571762184a0974021a761a5a273827380739753a65376539143635252a1537195414031213043a732a787a35273a07375a154a1a471a371) = box27686_31_gram3311_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x108380728162826186b996b898b69675617586217621984061759571762184a0974021a761a5a273827380739753a65376539143635252a1537195414031213043a732a787a35273a07375a154a1a471a371 box27686_31_gram3311_run0_eq (box27686_31_gram3311_run32_eq)

def box27686_31_gram3311 : Tree 12 := .close 41 0x108380728162826186b996b898b69675617586217621984061759571762184a0974021a761a5a273827380739753a65376539143635252a1537195414031213043a732a787a35273a07375a154a1a471a371
private theorem box27686_31_gram3311_checked : box27686_31_gram3311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3309_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3311_run (by decide +kernel)

def box27686_31_gram3309 : Tree 12 := .split 9 0x849363722130327032a7a072a37143717031 1 10 (125664754436259) box27686_31_gram3310 box27686_31_gram3311
private theorem box27686_31_gram3309_checked : box27686_31_gram3309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3308_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3309_run box27686_31_gram3309_left_eq box27686_31_gram3309_right_eq box27686_31_gram3310_checked box27686_31_gram3311_checked

private def box27686_31_gram3312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3308_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b898b661a5a67196718671762196b861758621762161757621984076536352615252a184a097402130827352738073914363724031327084a743a732a787a3a073975376536372a072a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram3312_run0 : Option (Grid 12) := box27686_31_gram3312_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3312_run0_eq : (box27686_31_gram3308_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b898b661a5a67196718671762196b861758621762161757621984076536352615252a184a097402130827352738073914363724031327084a743a732a787a3a073975376536372a072a3715371437170313270)) = box27686_31_gram3312_run0 := by decide +kernel

private def box27686_31_gram3312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3312_run0.bind (run row27686Orientation.signs 17 0x86b996b898b696718671762186b996b898b661a5a67196718671762196b861758621))).map Grid.toRows)
private def box27686_31_gram3312_run32 : Option (Grid 12) := box27686_31_gram3312_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3312_run32_eq : (box27686_31_gram3312_run0.bind (run row27686Orientation.signs 17 0x86b996b898b696718671762186b996b898b661a5a67196718671762196b861758621)) = box27686_31_gram3312_run32 := by decide +kernel

private theorem box27686_31_gram3312_run : box27686_31_gram3308_right.bind (run row27686Orientation.signs 49 0x86b996b898b696718671762186b996b898b661a5a67196718671762196b861758621762161757621984076536352615252a184a097402130827352738073914363724031327084a743a732a787a3a073975376536372a072a3715371437170313270) = box27686_31_gram3312_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b696718671762186b996b898b661a5a67196718671762196b861758621762161757621984076536352615252a184a097402130827352738073914363724031327084a743a732a787a3a073975376536372a072a3715371437170313270 box27686_31_gram3312_run0_eq (box27686_31_gram3312_run32_eq)

def box27686_31_gram3312 : Tree 12 := .close 49 0x86b996b898b696718671762186b996b898b661a5a67196718671762196b861758621762161757621984076536352615252a184a097402130827352738073914363724031327084a743a732a787a3a073975376536372a072a3715371437170313270
private theorem box27686_31_gram3312_checked : box27686_31_gram3312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3308_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3312_run (by decide +kernel)

def box27686_31_gram3308 : Tree 12 := .split 10 0x954143a732a7914375a1a4715471a37143717651 3 7 (98393156724221) box27686_31_gram3309 box27686_31_gram3312
private theorem box27686_31_gram3308_checked : box27686_31_gram3308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3307_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3308_run box27686_31_gram3308_left_eq box27686_31_gram3308_right_eq box27686_31_gram3309_checked box27686_31_gram3312_checked

private def box27686_31_gram3313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3307_right.bind (run row27686Orientation.signs 8 0x327032a7507375a1a4715471a3717031))).map Grid.toRows)
private def box27686_31_gram3313_run0 : Option (Grid 12) := box27686_31_gram3313_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3313_run0_eq : (box27686_31_gram3307_right.bind (run row27686Orientation.signs 8 0x327032a7507375a1a4715471a3717031)) = box27686_31_gram3313_run0 := by decide +kernel

private theorem box27686_31_gram3313_run : box27686_31_gram3307_right.bind (run row27686Orientation.signs 8 0x327032a7507375a1a4715471a3717031) = box27686_31_gram3313_run0 :=
  box27686_31_gram3313_run0_eq

private def box27686_31_gram3313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3313_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram3313_left : Option (Grid 12) := box27686_31_gram3313_leftRows.map Grid.ofRows
private theorem box27686_31_gram3313_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3313_run0 0 0 3 7 (98393156724221) false = box27686_31_gram3313_left := by decide +kernel

private def box27686_31_gram3313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3313_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram3313_right : Option (Grid 12) := box27686_31_gram3313_rightRows.map Grid.ofRows
private theorem box27686_31_gram3313_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3313_run0 0 0 3 7 (98393156724221) true = box27686_31_gram3313_right := by decide +kernel

private def box27686_31_gram3314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3313_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a3a27382738173a3728671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051954176212130321021a761a5a273a6539143635250a1503132a021306320321043a732a721a787a3a2735273a07376536372a0726072a3715371703132702130))).map Grid.toRows)
private def box27686_31_gram3314_run0 : Option (Grid 12) := box27686_31_gram3314_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3314_run0_eq : (box27686_31_gram3313_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a3a27382738173a3728671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051954176212130321021a761a5a273a6539143635250a1503132a021306320321043a732a721a787a3a2735273a07376536372a0726072a3715371703132702130)) = box27686_31_gram3314_run0 := by decide +kernel

private def box27686_31_gram3314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3314_run0.bind (run row27686Orientation.signs 30 0x826186b996b898b69675617582a3a27382738173a3728671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051))).map Grid.toRows)
private def box27686_31_gram3314_run32 : Option (Grid 12) := box27686_31_gram3314_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3314_run32_eq : (box27686_31_gram3314_run0.bind (run row27686Orientation.signs 30 0x826186b996b898b69675617582a3a27382738173a3728671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051)) = box27686_31_gram3314_run32 := by decide +kernel

private theorem box27686_31_gram3314_run : box27686_31_gram3313_left.bind (run row27686Orientation.signs 62 0x826186b996b898b69675617582a3a27382738173a3728671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051954176212130321021a761a5a273a6539143635250a1503132a021306320321043a732a721a787a3a2735273a07376536372a0726072a3715371703132702130) = box27686_31_gram3314_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x826186b996b898b69675617582a3a27382738173a3728671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051954176212130321021a761a5a273a6539143635250a1503132a021306320321043a732a721a787a3a2735273a07376536372a0726072a3715371703132702130 box27686_31_gram3314_run0_eq (box27686_31_gram3314_run32_eq)

def box27686_31_gram3314 : Tree 12 := .close 62 0x826186b996b898b69675617582a3a27382738173a3728671762198a0a94097402130321021a7617587a3a2738173a07380739753a37287a1a2714051954176212130321021a761a5a273a6539143635250a1503132a021306320321043a732a721a787a3a2735273a07376536372a0726072a3715371703132702130
private theorem box27686_31_gram3314_checked : box27686_31_gram3314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3313_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3314_run (by decide +kernel)

private def box27686_31_gram3315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3313_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a387a385a385739753a372a27195417621a32198a0a94097402130321021a7a273a07380739143a37261527032a27152713271405185415031213084a743a732a721a787a3a273a072a3715371))).map Grid.toRows)
private def box27686_31_gram3315_run0 : Option (Grid 12) := box27686_31_gram3315_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3315_run0_eq : (box27686_31_gram3313_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a387a385a385739753a372a27195417621a32198a0a94097402130321021a7a273a07380739143a37261527032a27152713271405185415031213084a743a732a721a787a3a273a072a3715371)) = box27686_31_gram3315_run0 := by decide +kernel

private def box27686_31_gram3315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3315_run0.bind (run row27686Orientation.signs 12 0x86b996b898b69675867598a387a385a385739753a372a271))).map Grid.toRows)
private def box27686_31_gram3315_run32 : Option (Grid 12) := box27686_31_gram3315_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3315_run32_eq : (box27686_31_gram3315_run0.bind (run row27686Orientation.signs 12 0x86b996b898b69675867598a387a385a385739753a372a271)) = box27686_31_gram3315_run32 := by decide +kernel

private theorem box27686_31_gram3315_run : box27686_31_gram3313_right.bind (run row27686Orientation.signs 44 0x86b996b898b69675867598a387a385a385739753a372a27195417621a32198a0a94097402130321021a7a273a07380739143a37261527032a27152713271405185415031213084a743a732a721a787a3a273a072a3715371) = box27686_31_gram3315_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b69675867598a387a385a385739753a372a27195417621a32198a0a94097402130321021a7a273a07380739143a37261527032a27152713271405185415031213084a743a732a721a787a3a273a072a3715371 box27686_31_gram3315_run0_eq (box27686_31_gram3315_run32_eq)

def box27686_31_gram3315 : Tree 12 := .close 44 0x86b996b898b69675867598a387a385a385739753a372a27195417621a32198a0a94097402130321021a7a273a07380739143a37261527032a27152713271405185415031213084a743a732a721a787a3a273a072a3715371
private theorem box27686_31_gram3315_checked : box27686_31_gram3315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3313_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3315_run (by decide +kernel)

def box27686_31_gram3313 : Tree 12 := .split 8 0x327032a7507375a1a4715471a3717031 3 7 (98393156724221) box27686_31_gram3314 box27686_31_gram3315
private theorem box27686_31_gram3313_checked : box27686_31_gram3313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3307_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3313_run box27686_31_gram3313_left_eq box27686_31_gram3313_right_eq box27686_31_gram3314_checked box27686_31_gram3315_checked

def box27686_31_gram3307 : Tree 12 := .split 1 0x54a1 1 7 (-41300402572187) box27686_31_gram3308 box27686_31_gram3313
private theorem box27686_31_gram3307_checked : box27686_31_gram3307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3306_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3307_run box27686_31_gram3307_left_eq box27686_31_gram3307_right_eq box27686_31_gram3308_checked box27686_31_gram3313_checked

private def box27686_31_gram3316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3306_right.bind (run row27686Orientation.signs 4 0x213032a7a273a371))).map Grid.toRows)
private def box27686_31_gram3316_run0 : Option (Grid 12) := box27686_31_gram3316_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3316_run0_eq : (box27686_31_gram3306_right.bind (run row27686Orientation.signs 4 0x213032a7a273a371)) = box27686_31_gram3316_run0 := by decide +kernel

private theorem box27686_31_gram3316_run : box27686_31_gram3306_right.bind (run row27686Orientation.signs 4 0x213032a7a273a371) = box27686_31_gram3316_run0 :=
  box27686_31_gram3316_run0_eq

private def box27686_31_gram3316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3316_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram3316_left : Option (Grid 12) := box27686_31_gram3316_leftRows.map Grid.ofRows
private theorem box27686_31_gram3316_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3316_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram3316_left := by decide +kernel

private def box27686_31_gram3316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3316_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram3316_right : Option (Grid 12) := box27686_31_gram3316_rightRows.map Grid.ofRows
private theorem box27686_31_gram3316_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3316_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram3316_right := by decide +kernel

private def box27686_31_gram3317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3316_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_31_gram3317_run0 : Option (Grid 12) := box27686_31_gram3317_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3317_run0_eq : (box27686_31_gram3316_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_31_gram3317_run0 := by decide +kernel

private theorem box27686_31_gram3317_run : box27686_31_gram3316_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_31_gram3317_run0 :=
  box27686_31_gram3317_run0_eq

private def box27686_31_gram3317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3317_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram3317_left : Option (Grid 12) := box27686_31_gram3317_leftRows.map Grid.ofRows
private theorem box27686_31_gram3317_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3317_run0 0 0 3 7 (98393156724221) false = box27686_31_gram3317_left := by decide +kernel

private def box27686_31_gram3317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3317_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram3317_right : Option (Grid 12) := box27686_31_gram3317_rightRows.map Grid.ofRows
private theorem box27686_31_gram3317_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3317_run0 0 0 3 7 (98393156724221) true = box27686_31_gram3317_right := by decide +kernel

private def box27686_31_gram3318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3317_left.bind (run row27686Orientation.signs 30 0x10a3a372321032a721a7a273a372a271a3212130321021a7a273a372a27132712130321021a7a273a372a2713270213032a721a7a273a37132717031))).map Grid.toRows)
private def box27686_31_gram3318_run0 : Option (Grid 12) := box27686_31_gram3318_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3318_run0_eq : (box27686_31_gram3317_left.bind (run row27686Orientation.signs 30 0x10a3a372321032a721a7a273a372a271a3212130321021a7a273a372a27132712130321021a7a273a372a2713270213032a721a7a273a37132717031)) = box27686_31_gram3318_run0 := by decide +kernel

private theorem box27686_31_gram3318_run : box27686_31_gram3317_left.bind (run row27686Orientation.signs 30 0x10a3a372321032a721a7a273a372a271a3212130321021a7a273a372a27132712130321021a7a273a372a2713270213032a721a7a273a37132717031) = box27686_31_gram3318_run0 :=
  box27686_31_gram3318_run0_eq

def box27686_31_gram3318 : Tree 12 := .close 30 0x10a3a372321032a721a7a273a372a271a3212130321021a7a273a372a27132712130321021a7a273a372a2713270213032a721a7a273a37132717031
private theorem box27686_31_gram3318_checked : box27686_31_gram3318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3317_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3318_run (by decide +kernel)

private def box27686_31_gram3319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3317_right.bind (run row27686Orientation.signs 14 0x21a7a273a372a2712130321021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_31_gram3319_run0 : Option (Grid 12) := box27686_31_gram3319_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3319_run0_eq : (box27686_31_gram3317_right.bind (run row27686Orientation.signs 14 0x21a7a273a372a2712130321021a7a273a372a2713271213032a7a371)) = box27686_31_gram3319_run0 := by decide +kernel

private theorem box27686_31_gram3319_run : box27686_31_gram3317_right.bind (run row27686Orientation.signs 14 0x21a7a273a372a2712130321021a7a273a372a2713271213032a7a371) = box27686_31_gram3319_run0 :=
  box27686_31_gram3319_run0_eq

def box27686_31_gram3319 : Tree 12 := .close 14 0x21a7a273a372a2712130321021a7a273a372a2713271213032a7a371
private theorem box27686_31_gram3319_checked : box27686_31_gram3319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3317_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3319_run (by decide +kernel)

def box27686_31_gram3317 : Tree 12 := .split 5 0x2130327032a7a3717031 3 7 (98393156724221) box27686_31_gram3318 box27686_31_gram3319
private theorem box27686_31_gram3317_checked : box27686_31_gram3317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3316_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3317_run box27686_31_gram3317_left_eq box27686_31_gram3317_right_eq box27686_31_gram3318_checked box27686_31_gram3319_checked

private def box27686_31_gram3320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3316_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_31_gram3320_run0 : Option (Grid 12) := box27686_31_gram3320_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3320_run0_eq : (box27686_31_gram3316_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a371a271)) = box27686_31_gram3320_run0 := by decide +kernel

private theorem box27686_31_gram3320_run : box27686_31_gram3316_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a371a271) = box27686_31_gram3320_run0 :=
  box27686_31_gram3320_run0_eq

def box27686_31_gram3320 : Tree 12 := .close 11 0x321021a7a273a37232712130321032a721a7a371a271
private theorem box27686_31_gram3320_checked : box27686_31_gram3320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3316_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3320_run (by decide +kernel)

def box27686_31_gram3316 : Tree 12 := .split 4 0x213032a7a273a371 1 7 (-41300402572187) box27686_31_gram3317 box27686_31_gram3320
private theorem box27686_31_gram3316_checked : box27686_31_gram3316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3306_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3316_run box27686_31_gram3316_left_eq box27686_31_gram3316_right_eq box27686_31_gram3317_checked box27686_31_gram3320_checked

def box27686_31_gram3306 : Tree 12 := .split 2 0x32707031 1 10 (131267027983804) box27686_31_gram3307 box27686_31_gram3316
private theorem box27686_31_gram3306_checked : box27686_31_gram3306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3305_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3306_run box27686_31_gram3306_left_eq box27686_31_gram3306_right_eq box27686_31_gram3307_checked box27686_31_gram3316_checked

private def box27686_31_gram3321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3305_right.bind (run row27686Orientation.signs 10 0x213032102130321021303210213032a7a273a371))).map Grid.toRows)
private def box27686_31_gram3321_run0 : Option (Grid 12) := box27686_31_gram3321_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3321_run0_eq : (box27686_31_gram3305_right.bind (run row27686Orientation.signs 10 0x213032102130321021303210213032a7a273a371)) = box27686_31_gram3321_run0 := by decide +kernel

private theorem box27686_31_gram3321_run : box27686_31_gram3305_right.bind (run row27686Orientation.signs 10 0x213032102130321021303210213032a7a273a371) = box27686_31_gram3321_run0 :=
  box27686_31_gram3321_run0_eq

private def box27686_31_gram3321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3321_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram3321_left : Option (Grid 12) := box27686_31_gram3321_leftRows.map Grid.ofRows
private theorem box27686_31_gram3321_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3321_run0 0 0 1 10 (131267027983804) false = box27686_31_gram3321_left := by decide +kernel

private def box27686_31_gram3321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3321_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram3321_right : Option (Grid 12) := box27686_31_gram3321_rightRows.map Grid.ofRows
private theorem box27686_31_gram3321_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3321_run0 0 0 1 10 (131267027983804) true = box27686_31_gram3321_right := by decide +kernel

private theorem box27686_31_gram3322_run : box27686_31_gram3321_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3321_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3321_left

private def box27686_31_gram3322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3321_left 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram3322_left : Option (Grid 12) := box27686_31_gram3322_leftRows.map Grid.ofRows
private theorem box27686_31_gram3322_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3321_left 0 0 1 7 (-41300402572187) false = box27686_31_gram3322_left := by decide +kernel

private def box27686_31_gram3322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3321_left 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram3322_right : Option (Grid 12) := box27686_31_gram3322_rightRows.map Grid.ofRows
private theorem box27686_31_gram3322_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3321_left 0 0 1 7 (-41300402572187) true = box27686_31_gram3322_right := by decide +kernel

private def box27686_31_gram3323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3322_left.bind (run row27686Orientation.signs 14 0x6021a051327021307051327043a732a7507375a1a471a37197317031))).map Grid.toRows)
private def box27686_31_gram3323_run0 : Option (Grid 12) := box27686_31_gram3323_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3323_run0_eq : (box27686_31_gram3322_left.bind (run row27686Orientation.signs 14 0x6021a051327021307051327043a732a7507375a1a471a37197317031)) = box27686_31_gram3323_run0 := by decide +kernel

private theorem box27686_31_gram3323_run : box27686_31_gram3322_left.bind (run row27686Orientation.signs 14 0x6021a051327021307051327043a732a7507375a1a471a37197317031) = box27686_31_gram3323_run0 :=
  box27686_31_gram3323_run0_eq

private def box27686_31_gram3323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3323_run0 0 0 3 7 (110109546295297) false).map Grid.toRows)
private def box27686_31_gram3323_left : Option (Grid 12) := box27686_31_gram3323_leftRows.map Grid.ofRows
private theorem box27686_31_gram3323_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3323_run0 0 0 3 7 (110109546295297) false = box27686_31_gram3323_left := by decide +kernel

private def box27686_31_gram3323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3323_run0 0 0 3 7 (110109546295297) true).map Grid.toRows)
private def box27686_31_gram3323_right : Option (Grid 12) := box27686_31_gram3323_rightRows.map Grid.ofRows
private theorem box27686_31_gram3323_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3323_run0 0 0 3 7 (110109546295297) true = box27686_31_gram3323_right := by decide +kernel

private def box27686_31_gram3324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3323_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762196b861758621762182a098406175a271762184a09740213082738073765391436352615252a1403132702130632084a732a787a35273a073a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram3324_run0 : Option (Grid 12) := box27686_31_gram3324_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3324_run0_eq : (box27686_31_gram3323_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762196b861758621762182a098406175a271762184a09740213082738073765391436352615252a1403132702130632084a732a787a35273a073a0726072a3715371437170313270)) = box27686_31_gram3324_run0 := by decide +kernel

private def box27686_31_gram3324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3324_run0.bind (run row27686Orientation.signs 15 0x108381a280a2826186b996b898b661a5a67196718621762196b861758621))).map Grid.toRows)
private def box27686_31_gram3324_run32 : Option (Grid 12) := box27686_31_gram3324_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3324_run32_eq : (box27686_31_gram3324_run0.bind (run row27686Orientation.signs 15 0x108381a280a2826186b996b898b661a5a67196718621762196b861758621)) = box27686_31_gram3324_run32 := by decide +kernel

private theorem box27686_31_gram3324_run : box27686_31_gram3323_left.bind (run row27686Orientation.signs 47 0x108381a280a2826186b996b898b661a5a67196718621762196b861758621762182a098406175a271762184a09740213082738073765391436352615252a1403132702130632084a732a787a35273a073a0726072a3715371437170313270) = box27686_31_gram3324_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x108381a280a2826186b996b898b661a5a67196718621762196b861758621762182a098406175a271762184a09740213082738073765391436352615252a1403132702130632084a732a787a35273a073a0726072a3715371437170313270 box27686_31_gram3324_run0_eq (box27686_31_gram3324_run32_eq)

def box27686_31_gram3324 : Tree 12 := .close 47 0x108381a280a2826186b996b898b661a5a67196718621762196b861758621762182a098406175a271762184a09740213082738073765391436352615252a1403132702130632084a732a787a35273a073a0726072a3715371437170313270
private theorem box27686_31_gram3324_checked : box27686_31_gram3324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3323_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3324_run (by decide +kernel)

private def box27686_31_gram3325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3323_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a5a67196718621762182a0984061758273a271762184a02130807397537653615252a195715271403132702130632084a732a787a3a07391439043a3715371437197317031))).map Grid.toRows)
private def box27686_31_gram3325_run0 : Option (Grid 12) := box27686_31_gram3325_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3325_run0_eq : (box27686_31_gram3323_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a5a67196718621762182a0984061758273a271762184a02130807397537653615252a195715271403132702130632084a732a787a3a07391439043a3715371437197317031)) = box27686_31_gram3325_run0 := by decide +kernel

private def box27686_31_gram3325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3325_run0.bind (run row27686Orientation.signs 10 0x96b898b69671862186b996b898b661a5a6719671))).map Grid.toRows)
private def box27686_31_gram3325_run32 : Option (Grid 12) := box27686_31_gram3325_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3325_run32_eq : (box27686_31_gram3325_run0.bind (run row27686Orientation.signs 10 0x96b898b69671862186b996b898b661a5a6719671)) = box27686_31_gram3325_run32 := by decide +kernel

private theorem box27686_31_gram3325_run : box27686_31_gram3323_right.bind (run row27686Orientation.signs 42 0x96b898b69671862186b996b898b661a5a67196718621762182a0984061758273a271762184a02130807397537653615252a195715271403132702130632084a732a787a3a07391439043a3715371437197317031) = box27686_31_gram3325_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b69671862186b996b898b661a5a67196718621762182a0984061758273a271762184a02130807397537653615252a195715271403132702130632084a732a787a3a07391439043a3715371437197317031 box27686_31_gram3325_run0_eq (box27686_31_gram3325_run32_eq)

def box27686_31_gram3325 : Tree 12 := .close 42 0x96b898b69671862186b996b898b661a5a67196718621762182a0984061758273a271762184a02130807397537653615252a195715271403132702130632084a732a787a3a07391439043a3715371437197317031
private theorem box27686_31_gram3325_checked : box27686_31_gram3325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3323_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3325_run (by decide +kernel)

def box27686_31_gram3323 : Tree 12 := .split 14 0x6021a051327021307051327043a732a7507375a1a471a37197317031 3 7 (110109546295297) box27686_31_gram3324 box27686_31_gram3325
private theorem box27686_31_gram3323_checked : box27686_31_gram3323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3322_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3323_run box27686_31_gram3323_left_eq box27686_31_gram3323_right_eq box27686_31_gram3324_checked box27686_31_gram3325_checked

private def box27686_31_gram3326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3322_right.bind (run row27686Orientation.signs 15 0x321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_31_gram3326_run0 : Option (Grid 12) := box27686_31_gram3326_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3326_run0_eq : (box27686_31_gram3322_right.bind (run row27686Orientation.signs 15 0x321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271)) = box27686_31_gram3326_run0 := by decide +kernel

private theorem box27686_31_gram3326_run : box27686_31_gram3322_right.bind (run row27686Orientation.signs 15 0x321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271) = box27686_31_gram3326_run0 :=
  box27686_31_gram3326_run0_eq

def box27686_31_gram3326 : Tree 12 := .close 15 0x321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_31_gram3326_checked : box27686_31_gram3326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3322_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3326_run (by decide +kernel)

def box27686_31_gram3322 : Tree 12 := .split 0 0x0 1 7 (-41300402572187) box27686_31_gram3323 box27686_31_gram3326
private theorem box27686_31_gram3322_checked : box27686_31_gram3322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3321_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3322_run box27686_31_gram3322_left_eq box27686_31_gram3322_right_eq box27686_31_gram3323_checked box27686_31_gram3326_checked

private def box27686_31_gram3327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3321_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a371))).map Grid.toRows)
private def box27686_31_gram3327_run0 : Option (Grid 12) := box27686_31_gram3327_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3327_run0_eq : (box27686_31_gram3321_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a371)) = box27686_31_gram3327_run0 := by decide +kernel

private theorem box27686_31_gram3327_run : box27686_31_gram3321_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a371) = box27686_31_gram3327_run0 :=
  box27686_31_gram3327_run0_eq

private def box27686_31_gram3327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3327_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram3327_left : Option (Grid 12) := box27686_31_gram3327_leftRows.map Grid.ofRows
private theorem box27686_31_gram3327_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3327_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram3327_left := by decide +kernel

private def box27686_31_gram3327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3327_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram3327_right : Option (Grid 12) := box27686_31_gram3327_rightRows.map Grid.ofRows
private theorem box27686_31_gram3327_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3327_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram3327_right := by decide +kernel

private def box27686_31_gram3328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3327_left.bind (run row27686Orientation.signs 12 0x321032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_31_gram3328_run0 : Option (Grid 12) := box27686_31_gram3328_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3328_run0_eq : (box27686_31_gram3327_left.bind (run row27686Orientation.signs 12 0x321032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_31_gram3328_run0 := by decide +kernel

private theorem box27686_31_gram3328_run : box27686_31_gram3327_left.bind (run row27686Orientation.signs 12 0x321032a721a7a271a3212130321021a7a271213032a7a371) = box27686_31_gram3328_run0 :=
  box27686_31_gram3328_run0_eq

def box27686_31_gram3328 : Tree 12 := .close 12 0x321032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_31_gram3328_checked : box27686_31_gram3328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3327_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3328_run (by decide +kernel)

private def box27686_31_gram3329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3327_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271))).map Grid.toRows)
private def box27686_31_gram3329_run0 : Option (Grid 12) := box27686_31_gram3329_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3329_run0_eq : (box27686_31_gram3327_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271)) = box27686_31_gram3329_run0 := by decide +kernel

private theorem box27686_31_gram3329_run : box27686_31_gram3327_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271) = box27686_31_gram3329_run0 :=
  box27686_31_gram3329_run0_eq

def box27686_31_gram3329 : Tree 12 := .close 5 0x321032a721a7a371a271
private theorem box27686_31_gram3329_checked : box27686_31_gram3329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3327_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3329_run (by decide +kernel)

def box27686_31_gram3327 : Tree 12 := .split 5 0x21303210213032a7a371 1 7 (-41300402572187) box27686_31_gram3328 box27686_31_gram3329
private theorem box27686_31_gram3327_checked : box27686_31_gram3327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3321_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3327_run box27686_31_gram3327_left_eq box27686_31_gram3327_right_eq box27686_31_gram3328_checked box27686_31_gram3329_checked

def box27686_31_gram3321 : Tree 12 := .split 10 0x213032102130321021303210213032a7a273a371 1 10 (131267027983804) box27686_31_gram3322 box27686_31_gram3327
private theorem box27686_31_gram3321_checked : box27686_31_gram3321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3305_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3321_run box27686_31_gram3321_left_eq box27686_31_gram3321_right_eq box27686_31_gram3322_checked box27686_31_gram3327_checked

def box27686_31_gram3305 : Tree 12 := .split 0 0x0 3 7 (104251351509759) box27686_31_gram3306 box27686_31_gram3321
theorem box27686_31_gram3305_checked : box27686_31_gram3305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3275_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3305_run box27686_31_gram3305_left_eq box27686_31_gram3305_right_eq box27686_31_gram3306_checked box27686_31_gram3321_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
