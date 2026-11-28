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
private def box27686_24_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1584_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_24_gram1585_run0 : Option (Grid 12) := box27686_24_gram1585_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1585_run0_eq : (box27686_24_gram1584_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_24_gram1585_run0 := by decide +kernel

private theorem box27686_24_gram1585_run : box27686_24_gram1584_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_24_gram1585_run0 :=
  box27686_24_gram1585_run0_eq

private def box27686_24_gram1585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1585_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram1585_left : Option (Grid 12) := box27686_24_gram1585_leftRows.map Grid.ofRows
private theorem box27686_24_gram1585_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1585_run0 0 0 3 7 (54727129396237) false = box27686_24_gram1585_left := by decide +kernel

private def box27686_24_gram1585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1585_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram1585_right : Option (Grid 12) := box27686_24_gram1585_rightRows.map Grid.ofRows
private theorem box27686_24_gram1585_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1585_run0 0 0 3 7 (54727129396237) true = box27686_24_gram1585_right := by decide +kernel

private def box27686_24_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1585_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_24_gram1586_run0 : Option (Grid 12) := box27686_24_gram1586_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1586_run0_eq : (box27686_24_gram1585_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_24_gram1586_run0 := by decide +kernel

private theorem box27686_24_gram1586_run : box27686_24_gram1585_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_24_gram1586_run0 :=
  box27686_24_gram1586_run0_eq

private def box27686_24_gram1586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1586_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1586_left : Option (Grid 12) := box27686_24_gram1586_leftRows.map Grid.ofRows
private theorem box27686_24_gram1586_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1586_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1586_left := by decide +kernel

private def box27686_24_gram1586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1586_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1586_right : Option (Grid 12) := box27686_24_gram1586_rightRows.map Grid.ofRows
private theorem box27686_24_gram1586_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1586_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1586_right := by decide +kernel

private def box27686_24_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1586_left.bind (run row27686Orientation.signs 19 0x849381939873879398719740914087a32173a341403132705073914375a1a471437197317031))).map Grid.toRows)
private def box27686_24_gram1587_run0 : Option (Grid 12) := box27686_24_gram1587_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1587_run0_eq : (box27686_24_gram1586_left.bind (run row27686Orientation.signs 19 0x849381939873879398719740914087a32173a341403132705073914375a1a471437197317031)) = box27686_24_gram1587_run0 := by decide +kernel

private theorem box27686_24_gram1587_run : box27686_24_gram1586_left.bind (run row27686Orientation.signs 19 0x849381939873879398719740914087a32173a341403132705073914375a1a471437197317031) = box27686_24_gram1587_run0 :=
  box27686_24_gram1587_run0_eq

private def box27686_24_gram1587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1587_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1587_left : Option (Grid 12) := box27686_24_gram1587_leftRows.map Grid.ofRows
private theorem box27686_24_gram1587_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1587_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1587_left := by decide +kernel

private def box27686_24_gram1587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1587_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1587_right : Option (Grid 12) := box27686_24_gram1587_rightRows.map Grid.ofRows
private theorem box27686_24_gram1587_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1587_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1587_right := by decide +kernel

private def box27686_24_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1587_left.bind (run row27686Orientation.signs 10 0xa094a983a341903191749783a07387a1a471a051))).map Grid.toRows)
private def box27686_24_gram1588_run0 : Option (Grid 12) := box27686_24_gram1588_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1588_run0_eq : (box27686_24_gram1587_left.bind (run row27686Orientation.signs 10 0xa094a983a341903191749783a07387a1a471a051)) = box27686_24_gram1588_run0 := by decide +kernel

private theorem box27686_24_gram1588_run : box27686_24_gram1587_left.bind (run row27686Orientation.signs 10 0xa094a983a341903191749783a07387a1a471a051) = box27686_24_gram1588_run0 :=
  box27686_24_gram1588_run0_eq

def box27686_24_gram1588 : Tree 12 := .close 10 0xa094a983a341903191749783a07387a1a471a051
private theorem box27686_24_gram1588_checked : box27686_24_gram1588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1587_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1588_run (by decide +kernel)

private def box27686_24_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1587_right.bind (run row27686Orientation.signs 32 0x7152752121b852b6b175b265b573b2738273b79287a1874192a09740b7a8b39852b6b26598a3b2a38193b5739173ba81b7818741a940b398b198b184917498a390a3b79381939783b183a940b398917498a387a392a390a3a98397839873a2735273a07384715371a341a94087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram1589_run0 : Option (Grid 12) := box27686_24_gram1589_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1589_run0_eq : (box27686_24_gram1587_right.bind (run row27686Orientation.signs 32 0x7152752121b852b6b175b265b573b2738273b79287a1874192a09740b7a8b39852b6b26598a3b2a38193b5739173ba81b7818741a940b398b198b184917498a390a3b79381939783b183a940b398917498a387a392a390a3a98397839873a2735273a07384715371a341a94087a3a07375a1a471a051a341)) = box27686_24_gram1589_run0 := by decide +kernel

private def box27686_24_gram1589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1589_run0.bind (run row27686Orientation.signs 28 0x7152752121b852b6b175b265b573b2738273b79287a1874192a09740b7a8b39852b6b26598a3b2a38193b5739173ba81b7818741a940b398))).map Grid.toRows)
private def box27686_24_gram1589_run32 : Option (Grid 12) := box27686_24_gram1589_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1589_run32_eq : (box27686_24_gram1589_run0.bind (run row27686Orientation.signs 28 0x7152752121b852b6b175b265b573b2738273b79287a1874192a09740b7a8b39852b6b26598a3b2a38193b5739173ba81b7818741a940b398)) = box27686_24_gram1589_run32 := by decide +kernel

private theorem box27686_24_gram1589_run : box27686_24_gram1587_right.bind (run row27686Orientation.signs 60 0x7152752121b852b6b175b265b573b2738273b79287a1874192a09740b7a8b39852b6b26598a3b2a38193b5739173ba81b7818741a940b398b198b184917498a390a3b79381939783b183a940b398917498a387a392a390a3a98397839873a2735273a07384715371a341a94087a3a07375a1a471a051a341) = box27686_24_gram1589_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x7152752121b852b6b175b265b573b2738273b79287a1874192a09740b7a8b39852b6b26598a3b2a38193b5739173ba81b7818741a940b398b198b184917498a390a3b79381939783b183a940b398917498a387a392a390a3a98397839873a2735273a07384715371a341a94087a3a07375a1a471a051a341 box27686_24_gram1589_run0_eq (box27686_24_gram1589_run32_eq)

def box27686_24_gram1589 : Tree 12 := .close 60 0x7152752121b852b6b175b265b573b2738273b79287a1874192a09740b7a8b39852b6b26598a3b2a38193b5739173ba81b7818741a940b398b198b184917498a390a3b79381939783b183a940b398917498a387a392a390a3a98397839873a2735273a07384715371a341a94087a3a07375a1a471a051a341
private theorem box27686_24_gram1589_checked : box27686_24_gram1589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1587_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1589_run (by decide +kernel)

def box27686_24_gram1587 : Tree 12 := .split 19 0x849381939873879398719740914087a32173a341403132705073914375a1a471437197317031 1 10 (128860601135484) box27686_24_gram1588 box27686_24_gram1589
private theorem box27686_24_gram1587_checked : box27686_24_gram1587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1586_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1587_run box27686_24_gram1587_left_eq box27686_24_gram1587_right_eq box27686_24_gram1588_checked box27686_24_gram1589_checked

private def box27686_24_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1586_right.bind (run row27686Orientation.signs 11 0x9740914021739731403132709143a471637143717031))).map Grid.toRows)
private def box27686_24_gram1590_run0 : Option (Grid 12) := box27686_24_gram1590_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1590_run0_eq : (box27686_24_gram1586_right.bind (run row27686Orientation.signs 11 0x9740914021739731403132709143a471637143717031)) = box27686_24_gram1590_run0 := by decide +kernel

private theorem box27686_24_gram1590_run : box27686_24_gram1586_right.bind (run row27686Orientation.signs 11 0x9740914021739731403132709143a471637143717031) = box27686_24_gram1590_run0 :=
  box27686_24_gram1590_run0_eq

private def box27686_24_gram1590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1590_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1590_left : Option (Grid 12) := box27686_24_gram1590_leftRows.map Grid.ofRows
private theorem box27686_24_gram1590_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1590_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1590_left := by decide +kernel

private def box27686_24_gram1590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1590_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1590_right : Option (Grid 12) := box27686_24_gram1590_rightRows.map Grid.ofRows
private theorem box27686_24_gram1590_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1590_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1590_right := by decide +kernel

private def box27686_24_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1590_left.bind (run row27686Orientation.signs 32 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b2738273917387a1b781b5718471874197319031b398b198b785917481939783b573917387a185a1b781857187419840b398b198b794b184917498a3b193819397839173807387a184a187419031a940917498a38193978387a18471a0515031a940b39898a384938193a98398735273a07398715371a3415041a94087a3a07375a154a1a471a371a341))).map Grid.toRows)
private def box27686_24_gram1591_run0 : Option (Grid 12) := box27686_24_gram1591_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1591_run0_eq : (box27686_24_gram1590_left.bind (run row27686Orientation.signs 32 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b2738273917387a1b781b5718471874197319031b398b198b785917481939783b573917387a185a1b781857187419840b398b198b794b184917498a3b193819397839173807387a184a187419031a940917498a38193978387a18471a0515031a940b39898a384938193a98398735273a07398715371a3415041a94087a3a07375a154a1a471a371a341)) = box27686_24_gram1591_run0 := by decide +kernel

private def box27686_24_gram1591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1591_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b2738273917387a1b781b5718471874197319031b398b198b785917481939783b573917387a185a1b781857187419840b398b198b794b184917498a3b193819397839173807387a184a1))).map Grid.toRows)
private def box27686_24_gram1591_run32 : Option (Grid 12) := box27686_24_gram1591_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1591_run32_eq : (box27686_24_gram1591_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b2738273917387a1b781b5718471874197319031b398b198b785917481939783b573917387a185a1b781857187419840b398b198b794b184917498a3b193819397839173807387a184a1)) = box27686_24_gram1591_run32 := by decide +kernel

private def box27686_24_gram1591_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1591_run32.bind (run row27686Orientation.signs 20 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b2738273917387a1b781))).map Grid.toRows)
private def box27686_24_gram1591_run64 : Option (Grid 12) := box27686_24_gram1591_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1591_run64_eq : (box27686_24_gram1591_run32.bind (run row27686Orientation.signs 20 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b2738273917387a1b781)) = box27686_24_gram1591_run64 := by decide +kernel

private theorem box27686_24_gram1591_run : box27686_24_gram1590_left.bind (run row27686Orientation.signs 84 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b2738273917387a1b781b5718471874197319031b398b198b785917481939783b573917387a185a1b781857187419840b398b198b794b184917498a3b193819397839173807387a184a187419031a940917498a38193978387a18471a0515031a940b39898a384938193a98398735273a07398715371a3415041a94087a3a07375a154a1a471a371a341) = box27686_24_gram1591_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b2738273917387a1b781b5718471874197319031b398b198b785917481939783b573917387a185a1b781857187419840b398b198b794b184917498a3b193819397839173807387a184a187419031a940917498a38193978387a18471a0515031a940b39898a384938193a98398735273a07398715371a3415041a94087a3a07375a154a1a471a371a341 box27686_24_gram1591_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b2738273917387a1b781b5718471874197319031b398b198b785917481939783b573917387a185a1b781857187419840b398b198b794b184917498a3b193819397839173807387a184a1 box27686_24_gram1591_run32_eq (box27686_24_gram1591_run64_eq))

def box27686_24_gram1591 : Tree 12 := .close 84 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b2738273917387a1b781b5718471874197319031b398b198b785917481939783b573917387a185a1b781857187419840b398b198b794b184917498a3b193819397839173807387a184a187419031a940917498a38193978387a18471a0515031a940b39898a384938193a98398735273a07398715371a3415041a94087a3a07375a154a1a471a371a341
private theorem box27686_24_gram1591_checked : box27686_24_gram1591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1590_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1591_run (by decide +kernel)

private def box27686_24_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1590_right.bind (run row27686Orientation.signs 10 0x8471a34184a7a67587a380a3a07375a1a471a341))).map Grid.toRows)
private def box27686_24_gram1592_run0 : Option (Grid 12) := box27686_24_gram1592_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1592_run0_eq : (box27686_24_gram1590_right.bind (run row27686Orientation.signs 10 0x8471a34184a7a67587a380a3a07375a1a471a341)) = box27686_24_gram1592_run0 := by decide +kernel

private theorem box27686_24_gram1592_run : box27686_24_gram1590_right.bind (run row27686Orientation.signs 10 0x8471a34184a7a67587a380a3a07375a1a471a341) = box27686_24_gram1592_run0 :=
  box27686_24_gram1592_run0_eq

private def box27686_24_gram1592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1592_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1592_left : Option (Grid 12) := box27686_24_gram1592_leftRows.map Grid.ofRows
private theorem box27686_24_gram1592_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1592_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1592_left := by decide +kernel

private def box27686_24_gram1592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1592_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1592_right : Option (Grid 12) := box27686_24_gram1592_rightRows.map Grid.ofRows
private theorem box27686_24_gram1592_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1592_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1592_right := by decide +kernel

private def box27686_24_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1592_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5827396718741a6218621762186b996b861a596a3819397839873827376929672635284718741a621862192a0a9409740914061a587a392a38193a98397839873a273827352732173a073a6539043635284718741a34140313270a94087a38493527391436372a37153714371703132709840))).map Grid.toRows)
private def box27686_24_gram1593_run0 : Option (Grid 12) := box27686_24_gram1593_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1593_run0_eq : (box27686_24_gram1592_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5827396718741a6218621762186b996b861a596a3819397839873827376929672635284718741a621862192a0a9409740914061a587a392a38193a98397839873a273827352732173a073a6539043635284718741a34140313270a94087a38493527391436372a37153714371703132709840)) = box27686_24_gram1593_run0 := by decide +kernel

private def box27686_24_gram1593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1593_run0.bind (run row27686Orientation.signs 30 0x862186b996b898b661a5827396718741a6218621762186b996b861a596a3819397839873827376929672635284718741a621862192a0a94097409140))).map Grid.toRows)
private def box27686_24_gram1593_run32 : Option (Grid 12) := box27686_24_gram1593_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1593_run32_eq : (box27686_24_gram1593_run0.bind (run row27686Orientation.signs 30 0x862186b996b898b661a5827396718741a6218621762186b996b861a596a3819397839873827376929672635284718741a621862192a0a94097409140)) = box27686_24_gram1593_run32 := by decide +kernel

private theorem box27686_24_gram1593_run : box27686_24_gram1592_left.bind (run row27686Orientation.signs 62 0x862186b996b898b661a5827396718741a6218621762186b996b861a596a3819397839873827376929672635284718741a621862192a0a9409740914061a587a392a38193a98397839873a273827352732173a073a6539043635284718741a34140313270a94087a38493527391436372a37153714371703132709840) = box27686_24_gram1593_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x862186b996b898b661a5827396718741a6218621762186b996b861a596a3819397839873827376929672635284718741a621862192a0a9409740914061a587a392a38193a98397839873a273827352732173a073a6539043635284718741a34140313270a94087a38493527391436372a37153714371703132709840 box27686_24_gram1593_run0_eq (box27686_24_gram1593_run32_eq)

def box27686_24_gram1593 : Tree 12 := .close 62 0x862186b996b898b661a5827396718741a6218621762186b996b861a596a3819397839873827376929672635284718741a621862192a0a9409740914061a587a392a38193a98397839873a273827352732173a073a6539043635284718741a34140313270a94087a38493527391436372a37153714371703132709840
private theorem box27686_24_gram1593_checked : box27686_24_gram1593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1592_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1593_run (by decide +kernel)

private def box27686_24_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1592_right.bind (run row27686Orientation.signs 32 0x218661a582a3a682a3828261a621862186b996b861a5827396718741a6218621762161a581939783987382737692967284718741a62192a0a9409740914061a587a392a38193a98397839873a2732173a073a6539043769263528471a341403192a03270a9409740914087a38493a9839783a2735273a073914390436372a37153714371703132709840))).map Grid.toRows)
private def box27686_24_gram1594_run0 : Option (Grid 12) := box27686_24_gram1594_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1594_run0_eq : (box27686_24_gram1592_right.bind (run row27686Orientation.signs 32 0x218661a582a3a682a3828261a621862186b996b861a5827396718741a6218621762161a581939783987382737692967284718741a62192a0a9409740914061a587a392a38193a98397839873a2732173a073a6539043769263528471a341403192a03270a9409740914087a38493a9839783a2735273a073914390436372a37153714371703132709840)) = box27686_24_gram1594_run0 := by decide +kernel

private def box27686_24_gram1594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1594_run0.bind (run row27686Orientation.signs 32 0x218661a582a3a682a3828261a621862186b996b861a5827396718741a6218621762161a581939783987382737692967284718741a62192a0a9409740914061a587a392a38193a9839783))).map Grid.toRows)
private def box27686_24_gram1594_run32 : Option (Grid 12) := box27686_24_gram1594_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1594_run32_eq : (box27686_24_gram1594_run0.bind (run row27686Orientation.signs 32 0x218661a582a3a682a3828261a621862186b996b861a5827396718741a6218621762161a581939783987382737692967284718741a62192a0a9409740914061a587a392a38193a9839783)) = box27686_24_gram1594_run32 := by decide +kernel

private def box27686_24_gram1594_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1594_run32.bind (run row27686Orientation.signs 5 0x218661a582a3a682a382))).map Grid.toRows)
private def box27686_24_gram1594_run64 : Option (Grid 12) := box27686_24_gram1594_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1594_run64_eq : (box27686_24_gram1594_run32.bind (run row27686Orientation.signs 5 0x218661a582a3a682a382)) = box27686_24_gram1594_run64 := by decide +kernel

private theorem box27686_24_gram1594_run : box27686_24_gram1592_right.bind (run row27686Orientation.signs 69 0x218661a582a3a682a3828261a621862186b996b861a5827396718741a6218621762161a581939783987382737692967284718741a62192a0a9409740914061a587a392a38193a98397839873a2732173a073a6539043769263528471a341403192a03270a9409740914087a38493a9839783a2735273a073914390436372a37153714371703132709840) = box27686_24_gram1594_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x218661a582a3a682a3828261a621862186b996b861a5827396718741a6218621762161a581939783987382737692967284718741a62192a0a9409740914061a587a392a38193a98397839873a2732173a073a6539043769263528471a341403192a03270a9409740914087a38493a9839783a2735273a073914390436372a37153714371703132709840 box27686_24_gram1594_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x218661a582a3a682a3828261a621862186b996b861a5827396718741a6218621762161a581939783987382737692967284718741a62192a0a9409740914061a587a392a38193a9839783 box27686_24_gram1594_run32_eq (box27686_24_gram1594_run64_eq))

def box27686_24_gram1594 : Tree 12 := .close 69 0x218661a582a3a682a3828261a621862186b996b861a5827396718741a6218621762161a581939783987382737692967284718741a62192a0a9409740914061a587a392a38193a98397839873a2732173a073a6539043769263528471a341403192a03270a9409740914087a38493a9839783a2735273a073914390436372a37153714371703132709840
private theorem box27686_24_gram1594_checked : box27686_24_gram1594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1592_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1594_run (by decide +kernel)

def box27686_24_gram1592 : Tree 12 := .split 10 0x8471a34184a7a67587a380a3a07375a1a471a341 3 7 (48816410066278) box27686_24_gram1593 box27686_24_gram1594
private theorem box27686_24_gram1592_checked : box27686_24_gram1592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1590_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1592_run box27686_24_gram1592_left_eq box27686_24_gram1592_right_eq box27686_24_gram1593_checked box27686_24_gram1594_checked

def box27686_24_gram1590 : Tree 12 := .split 11 0x9740914021739731403132709143a471637143717031 1 10 (128860601135484) box27686_24_gram1591 box27686_24_gram1592
private theorem box27686_24_gram1590_checked : box27686_24_gram1590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1586_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1590_run box27686_24_gram1590_left_eq box27686_24_gram1590_right_eq box27686_24_gram1591_checked box27686_24_gram1592_checked

def box27686_24_gram1586 : Tree 12 := .split 2 0x92303270 1 7 (-83406183512807) box27686_24_gram1587 box27686_24_gram1590
private theorem box27686_24_gram1586_checked : box27686_24_gram1586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1585_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1586_run box27686_24_gram1586_left_eq box27686_24_gram1586_right_eq box27686_24_gram1587_checked box27686_24_gram1590_checked

private def box27686_24_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1585_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_24_gram1595_run0 : Option (Grid 12) := box27686_24_gram1595_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1595_run0_eq : (box27686_24_gram1585_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_24_gram1595_run0 := by decide +kernel

private theorem box27686_24_gram1595_run : box27686_24_gram1585_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_24_gram1595_run0 :=
  box27686_24_gram1595_run0_eq

private def box27686_24_gram1595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1595_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1595_left : Option (Grid 12) := box27686_24_gram1595_leftRows.map Grid.ofRows
private theorem box27686_24_gram1595_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1595_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1595_left := by decide +kernel

private def box27686_24_gram1595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1595_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1595_right : Option (Grid 12) := box27686_24_gram1595_rightRows.map Grid.ofRows
private theorem box27686_24_gram1595_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1595_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1595_right := by decide +kernel

private def box27686_24_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1595_left.bind (run row27686Orientation.signs 9 0x974040318493507375a1a471437197317031))).map Grid.toRows)
private def box27686_24_gram1596_run0 : Option (Grid 12) := box27686_24_gram1596_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1596_run0_eq : (box27686_24_gram1595_left.bind (run row27686Orientation.signs 9 0x974040318493507375a1a471437197317031)) = box27686_24_gram1596_run0 := by decide +kernel

private theorem box27686_24_gram1596_run : box27686_24_gram1595_left.bind (run row27686Orientation.signs 9 0x974040318493507375a1a471437197317031) = box27686_24_gram1596_run0 :=
  box27686_24_gram1596_run0_eq

private def box27686_24_gram1596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1596_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1596_left : Option (Grid 12) := box27686_24_gram1596_leftRows.map Grid.ofRows
private theorem box27686_24_gram1596_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1596_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1596_left := by decide +kernel

private def box27686_24_gram1596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1596_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1596_right : Option (Grid 12) := box27686_24_gram1596_rightRows.map Grid.ofRows
private theorem box27686_24_gram1596_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1596_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1596_right := by decide +kernel

private def box27686_24_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1596_left.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a341a940984084a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_24_gram1597_run0 : Option (Grid 12) := box27686_24_gram1597_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1597_run0_eq : (box27686_24_gram1596_left.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a341a940984084a787a380a3a073a471a051a341)) = box27686_24_gram1597_run0 := by decide +kernel

private theorem box27686_24_gram1597_run : box27686_24_gram1596_left.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a341a940984084a787a380a3a073a471a051a341) = box27686_24_gram1597_run0 :=
  box27686_24_gram1597_run0_eq

def box27686_24_gram1597 : Tree 12 := .close 14 0x93a898a3a9839873a341a940984084a787a380a3a073a471a051a341
private theorem box27686_24_gram1597_checked : box27686_24_gram1597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1596_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1597_run (by decide +kernel)

private def box27686_24_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1596_right.bind (run row27686Orientation.signs 32 0xb39898a3b793b18384a0a940b39898a390a3819391738073a9409174978387a390a3a9839873a0737051a341a940984084a787a380a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram1598_run0 : Option (Grid 12) := box27686_24_gram1598_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1598_run0_eq : (box27686_24_gram1596_right.bind (run row27686Orientation.signs 32 0xb39898a3b793b18384a0a940b39898a390a3819391738073a9409174978387a390a3a9839873a0737051a341a940984084a787a380a3a07375a1a471a051a341)) = box27686_24_gram1598_run0 := by decide +kernel

private theorem box27686_24_gram1598_run : box27686_24_gram1596_right.bind (run row27686Orientation.signs 32 0xb39898a3b793b18384a0a940b39898a390a3819391738073a9409174978387a390a3a9839873a0737051a341a940984084a787a380a3a07375a1a471a051a341) = box27686_24_gram1598_run0 :=
  box27686_24_gram1598_run0_eq

private def box27686_24_gram1598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1598_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1598_left : Option (Grid 12) := box27686_24_gram1598_leftRows.map Grid.ofRows
private theorem box27686_24_gram1598_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1598_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1598_left := by decide +kernel

private def box27686_24_gram1598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1598_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1598_right : Option (Grid 12) := box27686_24_gram1598_rightRows.map Grid.ofRows
private theorem box27686_24_gram1598_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1598_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1598_right := by decide +kernel

private def box27686_24_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1598_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b281b398b19852b6b265b184917498a3b2a38193a9839783b573a273827352739173217387a1ba81b78182718741a3413270b19891748493819397839143537143717031))).map Grid.toRows)
private def box27686_24_gram1599_run0 : Option (Grid 12) := box27686_24_gram1599_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1599_run0_eq : (box27686_24_gram1598_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b281b398b19852b6b265b184917498a3b2a38193a9839783b573a273827352739173217387a1ba81b78182718741a3413270b19891748493819397839143537143717031)) = box27686_24_gram1599_run0 := by decide +kernel

private def box27686_24_gram1599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1599_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b562b732b781b281b398))).map Grid.toRows)
private def box27686_24_gram1599_run32 : Option (Grid 12) := box27686_24_gram1599_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1599_run32_eq : (box27686_24_gram1599_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b562b732b781b281b398)) = box27686_24_gram1599_run32 := by decide +kernel

private theorem box27686_24_gram1599_run : box27686_24_gram1598_left.bind (run row27686Orientation.signs 41 0xb265b573b273b753b562b732b781b281b398b19852b6b265b184917498a3b2a38193a9839783b573a273827352739173217387a1ba81b78182718741a3413270b19891748493819397839143537143717031) = box27686_24_gram1599_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb265b573b273b753b562b732b781b281b398b19852b6b265b184917498a3b2a38193a9839783b573a273827352739173217387a1ba81b78182718741a3413270b19891748493819397839143537143717031 box27686_24_gram1599_run0_eq (box27686_24_gram1599_run32_eq)

def box27686_24_gram1599 : Tree 12 := .close 41 0xb265b573b273b753b562b732b781b281b398b19852b6b265b184917498a3b2a38193a9839783b573a273827352739173217387a1ba81b78182718741a3413270b19891748493819397839143537143717031
private theorem box27686_24_gram1599_checked : box27686_24_gram1599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1598_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1599_run (by decide +kernel)

private def box27686_24_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1598_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b281827187419740b398b19852b6b265b184917492a38193a98397839873b573a273827352739173217387a1b781b28182718741a3419031403184a092a082a021a03270a9409740b198b1849174849381939783a27391732173a07380739143537143713271753170313270))).map Grid.toRows)
private def box27686_24_gram1600_run0 : Option (Grid 12) := box27686_24_gram1600_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1600_run0_eq : (box27686_24_gram1598_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b281827187419740b398b19852b6b265b184917492a38193a98397839873b573a273827352739173217387a1b781b28182718741a3419031403184a092a082a021a03270a9409740b198b1849174849381939783a27391732173a07380739143537143713271753170313270)) = box27686_24_gram1600_run0 := by decide +kernel

private def box27686_24_gram1600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1600_run0.bind (run row27686Orientation.signs 28 0xb265b573b273b753b792b562b281827187419740b398b19852b6b265b184917492a38193a98397839873b573a273827352739173217387a1))).map Grid.toRows)
private def box27686_24_gram1600_run32 : Option (Grid 12) := box27686_24_gram1600_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1600_run32_eq : (box27686_24_gram1600_run0.bind (run row27686Orientation.signs 28 0xb265b573b273b753b792b562b281827187419740b398b19852b6b265b184917492a38193a98397839873b573a273827352739173217387a1)) = box27686_24_gram1600_run32 := by decide +kernel

private theorem box27686_24_gram1600_run : box27686_24_gram1598_right.bind (run row27686Orientation.signs 60 0xb265b573b273b753b792b562b281827187419740b398b19852b6b265b184917492a38193a98397839873b573a273827352739173217387a1b781b28182718741a3419031403184a092a082a021a03270a9409740b198b1849174849381939783a27391732173a07380739143537143713271753170313270) = box27686_24_gram1600_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb265b573b273b753b792b562b281827187419740b398b19852b6b265b184917492a38193a98397839873b573a273827352739173217387a1b781b28182718741a3419031403184a092a082a021a03270a9409740b198b1849174849381939783a27391732173a07380739143537143713271753170313270 box27686_24_gram1600_run0_eq (box27686_24_gram1600_run32_eq)

def box27686_24_gram1600 : Tree 12 := .close 60 0xb265b573b273b753b792b562b281827187419740b398b19852b6b265b184917492a38193a98397839873b573a273827352739173217387a1b781b28182718741a3419031403184a092a082a021a03270a9409740b198b1849174849381939783a27391732173a07380739143537143713271753170313270
private theorem box27686_24_gram1600_checked : box27686_24_gram1600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1598_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1600_run (by decide +kernel)

def box27686_24_gram1598 : Tree 12 := .split 32 0xb39898a3b793b18384a0a940b39898a390a3819391738073a9409174978387a390a3a9839873a0737051a341a940984084a787a380a3a07375a1a471a051a341 3 7 (60637848726196) box27686_24_gram1599 box27686_24_gram1600
private theorem box27686_24_gram1598_checked : box27686_24_gram1598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1596_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1598_run box27686_24_gram1598_left_eq box27686_24_gram1598_right_eq box27686_24_gram1599_checked box27686_24_gram1600_checked

def box27686_24_gram1596 : Tree 12 := .split 9 0x974040318493507375a1a471437197317031 1 10 (128860601135484) box27686_24_gram1597 box27686_24_gram1598
private theorem box27686_24_gram1596_checked : box27686_24_gram1596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1595_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1596_run box27686_24_gram1596_left_eq box27686_24_gram1596_right_eq box27686_24_gram1597_checked box27686_24_gram1598_checked

private def box27686_24_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1595_right.bind (run row27686Orientation.signs 9 0x974091402173403132709143437197317031))).map Grid.toRows)
private def box27686_24_gram1601_run0 : Option (Grid 12) := box27686_24_gram1601_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1601_run0_eq : (box27686_24_gram1595_right.bind (run row27686Orientation.signs 9 0x974091402173403132709143437197317031)) = box27686_24_gram1601_run0 := by decide +kernel

private theorem box27686_24_gram1601_run : box27686_24_gram1595_right.bind (run row27686Orientation.signs 9 0x974091402173403132709143437197317031) = box27686_24_gram1601_run0 :=
  box27686_24_gram1601_run0_eq

private def box27686_24_gram1601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1601_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1601_left : Option (Grid 12) := box27686_24_gram1601_leftRows.map Grid.ofRows
private theorem box27686_24_gram1601_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1601_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1601_left := by decide +kernel

private def box27686_24_gram1601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1601_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1601_right : Option (Grid 12) := box27686_24_gram1601_rightRows.map Grid.ofRows
private theorem box27686_24_gram1601_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1601_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1601_right := by decide +kernel

private def box27686_24_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1601_left.bind (run row27686Orientation.signs 32 0x97b5b795b785b56287a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a18091847197319174b793b1938193b7839783917387a187419031b398917481939783917387a1917498a3819397839873984087a38493a9835273807398715371a341a94084a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_24_gram1602_run0 : Option (Grid 12) := box27686_24_gram1602_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1602_run0_eq : (box27686_24_gram1601_left.bind (run row27686Orientation.signs 32 0x97b5b795b785b56287a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a18091847197319174b793b1938193b7839783917387a187419031b398917481939783917387a1917498a3819397839873984087a38493a9835273807398715371a341a94084a787a3a07375a1a471a371)) = box27686_24_gram1602_run0 := by decide +kernel

private def box27686_24_gram1602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1602_run0.bind (run row27686Orientation.signs 32 0x97b5b795b785b56287a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a18091847197319174b793b1938193b783))).map Grid.toRows)
private def box27686_24_gram1602_run32 : Option (Grid 12) := box27686_24_gram1602_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1602_run32_eq : (box27686_24_gram1602_run0.bind (run row27686Orientation.signs 32 0x97b5b795b785b56287a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a18091847197319174b793b1938193b783)) = box27686_24_gram1602_run32 := by decide +kernel

private def box27686_24_gram1602_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1602_run32.bind (run row27686Orientation.signs 2 0x97b5b795))).map Grid.toRows)
private def box27686_24_gram1602_run64 : Option (Grid 12) := box27686_24_gram1602_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1602_run64_eq : (box27686_24_gram1602_run32.bind (run row27686Orientation.signs 2 0x97b5b795)) = box27686_24_gram1602_run64 := by decide +kernel

private theorem box27686_24_gram1602_run : box27686_24_gram1601_left.bind (run row27686Orientation.signs 66 0x97b5b795b785b56287a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a18091847197319174b793b1938193b7839783917387a187419031b398917481939783917387a1917498a3819397839873984087a38493a9835273807398715371a341a94084a787a3a07375a1a471a371) = box27686_24_gram1602_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x97b5b795b785b56287a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a18091847197319174b793b1938193b7839783917387a187419031b398917481939783917387a1917498a3819397839873984087a38493a9835273807398715371a341a94084a787a3a07375a1a471a371 box27686_24_gram1602_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x97b5b795b785b56287a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a18091847197319174b793b1938193b783 box27686_24_gram1602_run32_eq (box27686_24_gram1602_run64_eq))

def box27686_24_gram1602 : Tree 12 := .close 66 0x97b5b795b785b56287a1b781b281b5719571857182718741973184909810b198b184917481939783987382739173807387a184a18091847197319174b793b1938193b7839783917387a187419031b398917481939783917387a1917498a3819397839873984087a38493a9835273807398715371a341a94084a787a3a07375a1a471a371
private theorem box27686_24_gram1602_checked : box27686_24_gram1602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1601_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1602_run (by decide +kernel)

private def box27686_24_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1601_right.bind (run row27686Orientation.signs 8 0x8073a05184a787a35073a34175a1a471))).map Grid.toRows)
private def box27686_24_gram1603_run0 : Option (Grid 12) := box27686_24_gram1603_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1603_run0_eq : (box27686_24_gram1601_right.bind (run row27686Orientation.signs 8 0x8073a05184a787a35073a34175a1a471)) = box27686_24_gram1603_run0 := by decide +kernel

private theorem box27686_24_gram1603_run : box27686_24_gram1601_right.bind (run row27686Orientation.signs 8 0x8073a05184a787a35073a34175a1a471) = box27686_24_gram1603_run0 :=
  box27686_24_gram1603_run0_eq

private def box27686_24_gram1603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1603_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1603_left : Option (Grid 12) := box27686_24_gram1603_leftRows.map Grid.ofRows
private theorem box27686_24_gram1603_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1603_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1603_left := by decide +kernel

private def box27686_24_gram1603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1603_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1603_right : Option (Grid 12) := box27686_24_gram1603_rightRows.map Grid.ofRows
private theorem box27686_24_gram1603_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1603_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1603_right := by decide +kernel

private def box27686_24_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1603_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b861a59671a6218621762161a58273807376928741a62161a598a3819397839873a65396726352847192a0a940974087a392a3a983a27352732173765390436372a051a341503140313270a9409840849391435371437170319840))).map Grid.toRows)
private def box27686_24_gram1604_run0 : Option (Grid 12) := box27686_24_gram1604_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1604_run0_eq : (box27686_24_gram1603_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b861a59671a6218621762161a58273807376928741a62161a598a3819397839873a65396726352847192a0a940974087a392a3a983a27352732173765390436372a051a341503140313270a9409840849391435371437170319840)) = box27686_24_gram1604_run0 := by decide +kernel

private def box27686_24_gram1604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1604_run0.bind (run row27686Orientation.signs 20 0x6082607276816081826186b996b861a59671a6218621762161a58273807376928741a62161a598a3))).map Grid.toRows)
private def box27686_24_gram1604_run32 : Option (Grid 12) := box27686_24_gram1604_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1604_run32_eq : (box27686_24_gram1604_run0.bind (run row27686Orientation.signs 20 0x6082607276816081826186b996b861a59671a6218621762161a58273807376928741a62161a598a3)) = box27686_24_gram1604_run32 := by decide +kernel

private theorem box27686_24_gram1604_run : box27686_24_gram1603_left.bind (run row27686Orientation.signs 52 0x6082607276816081826186b996b861a59671a6218621762161a58273807376928741a62161a598a3819397839873a65396726352847192a0a940974087a392a3a983a27352732173765390436372a051a341503140313270a9409840849391435371437170319840) = box27686_24_gram1604_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x6082607276816081826186b996b861a59671a6218621762161a58273807376928741a62161a598a3819397839873a65396726352847192a0a940974087a392a3a983a27352732173765390436372a051a341503140313270a9409840849391435371437170319840 box27686_24_gram1604_run0_eq (box27686_24_gram1604_run32_eq)

def box27686_24_gram1604 : Tree 12 := .close 52 0x6082607276816081826186b996b861a59671a6218621762161a58273807376928741a62161a598a3819397839873a65396726352847192a0a940974087a392a3a983a27352732173765390436372a051a341503140313270a9409840849391435371437170319840
private theorem box27686_24_gram1604_checked : box27686_24_gram1604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1603_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1604_run (by decide +kernel)

private def box27686_24_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1603_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a6218621762196b861a5a621862161a58273a62161a597839873a273a6537653635287a187419740819398735273217390436372a341403184a032a03270974087a38493a0738073765391436372a3715371437170319840))).map Grid.toRows)
private def box27686_24_gram1605_run0 : Option (Grid 12) := box27686_24_gram1605_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1605_run0_eq : (box27686_24_gram1603_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a6218621762196b861a5a621862161a58273a62161a597839873a273a6537653635287a187419740819398735273217390436372a341403184a032a03270974087a38493a0738073765391436372a3715371437170319840)) = box27686_24_gram1605_run0 := by decide +kernel

private def box27686_24_gram1605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1605_run0.bind (run row27686Orientation.signs 18 0x862186b996b898b661a59671a6218621762196b861a5a621862161a58273a62161a59783))).map Grid.toRows)
private def box27686_24_gram1605_run32 : Option (Grid 12) := box27686_24_gram1605_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1605_run32_eq : (box27686_24_gram1605_run0.bind (run row27686Orientation.signs 18 0x862186b996b898b661a59671a6218621762196b861a5a621862161a58273a62161a59783)) = box27686_24_gram1605_run32 := by decide +kernel

private theorem box27686_24_gram1605_run : box27686_24_gram1603_right.bind (run row27686Orientation.signs 50 0x862186b996b898b661a59671a6218621762196b861a5a621862161a58273a62161a597839873a273a6537653635287a187419740819398735273217390436372a341403184a032a03270974087a38493a0738073765391436372a3715371437170319840) = box27686_24_gram1605_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x862186b996b898b661a59671a6218621762196b861a5a621862161a58273a62161a597839873a273a6537653635287a187419740819398735273217390436372a341403184a032a03270974087a38493a0738073765391436372a3715371437170319840 box27686_24_gram1605_run0_eq (box27686_24_gram1605_run32_eq)

def box27686_24_gram1605 : Tree 12 := .close 50 0x862186b996b898b661a59671a6218621762196b861a5a621862161a58273a62161a597839873a273a6537653635287a187419740819398735273217390436372a341403184a032a03270974087a38493a0738073765391436372a3715371437170319840
private theorem box27686_24_gram1605_checked : box27686_24_gram1605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1603_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1605_run (by decide +kernel)

def box27686_24_gram1603 : Tree 12 := .split 8 0x8073a05184a787a35073a34175a1a471 3 7 (60637848726196) box27686_24_gram1604 box27686_24_gram1605
private theorem box27686_24_gram1603_checked : box27686_24_gram1603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1601_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1603_run box27686_24_gram1603_left_eq box27686_24_gram1603_right_eq box27686_24_gram1604_checked box27686_24_gram1605_checked

def box27686_24_gram1601 : Tree 12 := .split 9 0x974091402173403132709143437197317031 1 10 (128860601135484) box27686_24_gram1602 box27686_24_gram1603
private theorem box27686_24_gram1601_checked : box27686_24_gram1601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1595_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1601_run box27686_24_gram1601_left_eq box27686_24_gram1601_right_eq box27686_24_gram1602_checked box27686_24_gram1603_checked

def box27686_24_gram1595 : Tree 12 := .split 2 0x92303270 1 7 (-83406183512807) box27686_24_gram1596 box27686_24_gram1601
private theorem box27686_24_gram1595_checked : box27686_24_gram1595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1585_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1595_run box27686_24_gram1595_left_eq box27686_24_gram1595_right_eq box27686_24_gram1596_checked box27686_24_gram1601_checked

def box27686_24_gram1585 : Tree 12 := .split 1 0xa941 3 7 (54727129396237) box27686_24_gram1586 box27686_24_gram1595
theorem box27686_24_gram1585_checked : box27686_24_gram1585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1584_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1585_run box27686_24_gram1585_left_eq box27686_24_gram1585_right_eq box27686_24_gram1586_checked box27686_24_gram1595_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
