module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

/-! # Gram checks for row 27688 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram110_left.bind (run row27688Orientation.signs 7 0x954175a1b0a7a187a087a1737031))).map Grid.toRows)
private def box27688_15_gram111_run0 : Option (Grid 12) := box27688_15_gram111_run0Rows.map Grid.ofRows
private theorem box27688_15_gram111_run0_eq : (box27688_15_gram110_left.bind (run row27688Orientation.signs 7 0x954175a1b0a7a187a087a1737031)) = box27688_15_gram111_run0 := by decide +kernel

private theorem box27688_15_gram111_run : box27688_15_gram110_left.bind (run row27688Orientation.signs 7 0x954175a1b0a7a187a087a1737031) = box27688_15_gram111_run0 :=
  box27688_15_gram111_run0_eq

private def box27688_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram111_run0 0 0 3 7 (39229549071159) false).map Grid.toRows)
private def box27688_15_gram111_left : Option (Grid 12) := box27688_15_gram111_leftRows.map Grid.ofRows
private theorem box27688_15_gram111_left_eq : splitChild? row27688Orientation.signs box27688_15_gram111_run0 0 0 3 7 (39229549071159) false = box27688_15_gram111_left := by decide +kernel

private def box27688_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram111_run0 0 0 3 7 (39229549071159) true).map Grid.toRows)
private def box27688_15_gram111_right : Option (Grid 12) := box27688_15_gram111_rightRows.map Grid.ofRows
private theorem box27688_15_gram111_right_eq : splitChild? row27688Orientation.signs box27688_15_gram111_run0 0 0 3 7 (39229549071159) true = box27688_15_gram111_right := by decide +kernel

private def box27688_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram111_left.bind (run row27688Orientation.signs 7 0xb173b371b1a5a173a387b5735371))).map Grid.toRows)
private def box27688_15_gram112_run0 : Option (Grid 12) := box27688_15_gram112_run0Rows.map Grid.ofRows
private theorem box27688_15_gram112_run0_eq : (box27688_15_gram111_left.bind (run row27688Orientation.signs 7 0xb173b371b1a5a173a387b5735371)) = box27688_15_gram112_run0 := by decide +kernel

private theorem box27688_15_gram112_run : box27688_15_gram111_left.bind (run row27688Orientation.signs 7 0xb173b371b1a5a173a387b5735371) = box27688_15_gram112_run0 :=
  box27688_15_gram112_run0_eq

private def box27688_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram112_run0 0 0 1 7 (-67268521168027) false).map Grid.toRows)
private def box27688_15_gram112_left : Option (Grid 12) := box27688_15_gram112_leftRows.map Grid.ofRows
private theorem box27688_15_gram112_left_eq : splitChild? row27688Orientation.signs box27688_15_gram112_run0 0 0 1 7 (-67268521168027) false = box27688_15_gram112_left := by decide +kernel

private def box27688_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram112_run0 0 0 1 7 (-67268521168027) true).map Grid.toRows)
private def box27688_15_gram112_right : Option (Grid 12) := box27688_15_gram112_rightRows.map Grid.ofRows
private theorem box27688_15_gram112_right_eq : splitChild? row27688Orientation.signs box27688_15_gram112_run0 0 0 1 7 (-67268521168027) true = box27688_15_gram112_right := by decide +kernel

private def box27688_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram112_left.bind (run row27688Orientation.signs 32 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b3715371b4909140b1a5b193b073904375a1b571a471b3714031a187b1a5a1738173914375a1b57143717031))).map Grid.toRows)
private def box27688_15_gram113_run0 : Option (Grid 12) := box27688_15_gram113_run0Rows.map Grid.ofRows
private theorem box27688_15_gram113_run0_eq : (box27688_15_gram112_left.bind (run row27688Orientation.signs 32 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b3715371b4909140b1a5b193b073904375a1b571a471b3714031a187b1a5a1738173914375a1b57143717031)) = box27688_15_gram113_run0 := by decide +kernel

private def box27688_15_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram113_run0.bind (run row27688Orientation.signs 13 0xb394b193b073b371b490b394b193b073b371b490b394b193b073))).map Grid.toRows)
private def box27688_15_gram113_run32 : Option (Grid 12) := box27688_15_gram113_run32Rows.map Grid.ofRows
private theorem box27688_15_gram113_run32_eq : (box27688_15_gram113_run0.bind (run row27688Orientation.signs 13 0xb394b193b073b371b490b394b193b073b371b490b394b193b073)) = box27688_15_gram113_run32 := by decide +kernel

private theorem box27688_15_gram113_run : box27688_15_gram112_left.bind (run row27688Orientation.signs 45 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b3715371b4909140b1a5b193b073904375a1b571a471b3714031a187b1a5a1738173914375a1b57143717031) = box27688_15_gram113_run32 :=
  run_from_eq row27688Orientation.signs 32 13 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b3715371b4909140b1a5b193b073904375a1b571a471b3714031a187b1a5a1738173914375a1b57143717031 box27688_15_gram113_run0_eq (box27688_15_gram113_run32_eq)

private def box27688_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram113_run32 0 0 3 7 (34552960512380) false).map Grid.toRows)
private def box27688_15_gram113_left : Option (Grid 12) := box27688_15_gram113_leftRows.map Grid.ofRows
private theorem box27688_15_gram113_left_eq : splitChild? row27688Orientation.signs box27688_15_gram113_run32 0 0 3 7 (34552960512380) false = box27688_15_gram113_left := by decide +kernel

private def box27688_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram113_run32 0 0 3 7 (34552960512380) true).map Grid.toRows)
private def box27688_15_gram113_right : Option (Grid 12) := box27688_15_gram113_rightRows.map Grid.ofRows
private theorem box27688_15_gram113_right_eq : splitChild? row27688Orientation.signs box27688_15_gram113_run32 0 0 3 7 (34552960512380) true = box27688_15_gram113_right := by decide +kernel

private def box27688_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram113_left.bind (run row27688Orientation.signs 29 0xa152a25152b6b573b273527375a1b3715371a287b1a5b39475a38273a173b49082703270a3872173b07380739043b371a3715371437170313270))).map Grid.toRows)
private def box27688_15_gram114_run0 : Option (Grid 12) := box27688_15_gram114_run0Rows.map Grid.ofRows
private theorem box27688_15_gram114_run0_eq : (box27688_15_gram113_left.bind (run row27688Orientation.signs 29 0xa152a25152b6b573b273527375a1b3715371a287b1a5b39475a38273a173b49082703270a3872173b07380739043b371a3715371437170313270)) = box27688_15_gram114_run0 := by decide +kernel

private theorem box27688_15_gram114_run : box27688_15_gram113_left.bind (run row27688Orientation.signs 29 0xa152a25152b6b573b273527375a1b3715371a287b1a5b39475a38273a173b49082703270a3872173b07380739043b371a3715371437170313270) = box27688_15_gram114_run0 :=
  box27688_15_gram114_run0_eq

def box27688_15_gram114 : Tree 12 := .close 29 0xa152a25152b6b573b273527375a1b3715371a287b1a5b39475a38273a173b49082703270a3872173b07380739043b371a3715371437170313270
private theorem box27688_15_gram114_checked : box27688_15_gram114.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram113_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram114_run (by decide +kernel)

private def box27688_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram113_right.bind (run row27688Orientation.signs 32 0x7152753252b675a3b2735273b562b571b371537152b6b265b39475a3b193b27352737532b571b3715371b490914052b6b1a5b39475a352a390a3b193b273a273a1732173b073a073b571b3714031b4903270a940a387a087b1a5b394b193a173b073807391439043b37143717031b490))).map Grid.toRows)
private def box27688_15_gram115_run0 : Option (Grid 12) := box27688_15_gram115_run0Rows.map Grid.ofRows
private theorem box27688_15_gram115_run0_eq : (box27688_15_gram113_right.bind (run row27688Orientation.signs 32 0x7152753252b675a3b2735273b562b571b371537152b6b265b39475a3b193b27352737532b571b3715371b490914052b6b1a5b39475a352a390a3b193b273a273a1732173b073a073b571b3714031b4903270a940a387a087b1a5b394b193a173b073807391439043b37143717031b490)) = box27688_15_gram115_run0 := by decide +kernel

private def box27688_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram115_run0.bind (run row27688Orientation.signs 24 0x7152753252b675a3b2735273b562b571b371537152b6b265b39475a3b193b27352737532b571b3715371b490914052b6))).map Grid.toRows)
private def box27688_15_gram115_run32 : Option (Grid 12) := box27688_15_gram115_run32Rows.map Grid.ofRows
private theorem box27688_15_gram115_run32_eq : (box27688_15_gram115_run0.bind (run row27688Orientation.signs 24 0x7152753252b675a3b2735273b562b571b371537152b6b265b39475a3b193b27352737532b571b3715371b490914052b6)) = box27688_15_gram115_run32 := by decide +kernel

private theorem box27688_15_gram115_run : box27688_15_gram113_right.bind (run row27688Orientation.signs 56 0x7152753252b675a3b2735273b562b571b371537152b6b265b39475a3b193b27352737532b571b3715371b490914052b6b1a5b39475a352a390a3b193b273a273a1732173b073a073b571b3714031b4903270a940a387a087b1a5b394b193a173b073807391439043b37143717031b490) = box27688_15_gram115_run32 :=
  run_from_eq row27688Orientation.signs 32 24 0x7152753252b675a3b2735273b562b571b371537152b6b265b39475a3b193b27352737532b571b3715371b490914052b6b1a5b39475a352a390a3b193b273a273a1732173b073a073b571b3714031b4903270a940a387a087b1a5b394b193a173b073807391439043b37143717031b490 box27688_15_gram115_run0_eq (box27688_15_gram115_run32_eq)

def box27688_15_gram115 : Tree 12 := .close 56 0x7152753252b675a3b2735273b562b571b371537152b6b265b39475a3b193b27352737532b571b3715371b490914052b6b1a5b39475a352a390a3b193b273a273a1732173b073a073b571b3714031b4903270a940a387a087b1a5b394b193a173b073807391439043b37143717031b490
private theorem box27688_15_gram115_checked : box27688_15_gram115.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram113_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram115_run (by decide +kernel)

def box27688_15_gram113 : Tree 12 := .split 45 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b3715371b4909140b1a5b193b073904375a1b571a471b3714031a187b1a5a1738173914375a1b57143717031 3 7 (34552960512380) box27688_15_gram114 box27688_15_gram115
private theorem box27688_15_gram113_checked : box27688_15_gram113.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram112_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram113_run box27688_15_gram113_left_eq box27688_15_gram113_right_eq box27688_15_gram114_checked box27688_15_gram115_checked

private def box27688_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram112_right.bind (run row27688Orientation.signs 32 0x61a5b394b073a65363527632b371b49063b952b69685b193b273b0739571b371862161a597b4b394a6536352b571b49052b6b193b273b073b571b371b394b193b490b39490a39873b073b3719731b490a94098409140b394b193b073b490b39490a3b073b371b490a94090a3b193b073b371b394b19352735371b490a9409140b1a582732173b073a07390438672637275a1b571a4718471b371a371403182703270a187a087b1a5b173a17381738073914375a1b57143717031))).map Grid.toRows)
private def box27688_15_gram116_run0 : Option (Grid 12) := box27688_15_gram116_run0Rows.map Grid.ofRows
private theorem box27688_15_gram116_run0_eq : (box27688_15_gram112_right.bind (run row27688Orientation.signs 32 0x61a5b394b073a65363527632b371b49063b952b69685b193b273b0739571b371862161a597b4b394a6536352b571b49052b6b193b273b073b571b371b394b193b490b39490a39873b073b3719731b490a94098409140b394b193b073b490b39490a3b073b371b490a94090a3b193b073b371b394b19352735371b490a9409140b1a582732173b073a07390438672637275a1b571a4718471b371a371403182703270a187a087b1a5b173a17381738073914375a1b57143717031)) = box27688_15_gram116_run0 := by decide +kernel

private def box27688_15_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram116_run0.bind (run row27688Orientation.signs 32 0x61a5b394b073a65363527632b371b49063b952b69685b193b273b0739571b371862161a597b4b394a6536352b571b49052b6b193b273b073b571b371b394b193b490b39490a39873b073b3719731b490a94098409140b394b193b073b490b39490a3b073b371b490a94090a3b193b073b371b394b19352735371))).map Grid.toRows)
private def box27688_15_gram116_run32 : Option (Grid 12) := box27688_15_gram116_run32Rows.map Grid.ofRows
private theorem box27688_15_gram116_run32_eq : (box27688_15_gram116_run0.bind (run row27688Orientation.signs 32 0x61a5b394b073a65363527632b371b49063b952b69685b193b273b0739571b371862161a597b4b394a6536352b571b49052b6b193b273b073b571b371b394b193b490b39490a39873b073b3719731b490a94098409140b394b193b073b490b39490a3b073b371b490a94090a3b193b073b371b394b19352735371)) = box27688_15_gram116_run32 := by decide +kernel

private def box27688_15_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram116_run32.bind (run row27688Orientation.signs 29 0x61a5b394b073a65363527632b371b49063b952b69685b193b273b0739571b371862161a597b4b394a6536352b571b49052b6b193b273b073b571))).map Grid.toRows)
private def box27688_15_gram116_run64 : Option (Grid 12) := box27688_15_gram116_run64Rows.map Grid.ofRows
private theorem box27688_15_gram116_run64_eq : (box27688_15_gram116_run32.bind (run row27688Orientation.signs 29 0x61a5b394b073a65363527632b371b49063b952b69685b193b273b0739571b371862161a597b4b394a6536352b571b49052b6b193b273b073b571)) = box27688_15_gram116_run64 := by decide +kernel

private theorem box27688_15_gram116_run : box27688_15_gram112_right.bind (run row27688Orientation.signs 93 0x61a5b394b073a65363527632b371b49063b952b69685b193b273b0739571b371862161a597b4b394a6536352b571b49052b6b193b273b073b571b371b394b193b490b39490a39873b073b3719731b490a94098409140b394b193b073b490b39490a3b073b371b490a94090a3b193b073b371b394b19352735371b490a9409140b1a582732173b073a07390438672637275a1b571a4718471b371a371403182703270a187a087b1a5b173a17381738073914375a1b57143717031) = box27688_15_gram116_run64 :=
  run_from_eq row27688Orientation.signs 32 61 0x61a5b394b073a65363527632b371b49063b952b69685b193b273b0739571b371862161a597b4b394a6536352b571b49052b6b193b273b073b571b371b394b193b490b39490a39873b073b3719731b490a94098409140b394b193b073b490b39490a3b073b371b490a94090a3b193b073b371b394b19352735371b490a9409140b1a582732173b073a07390438672637275a1b571a4718471b371a371403182703270a187a087b1a5b173a17381738073914375a1b57143717031 box27688_15_gram116_run0_eq (run_from_eq row27688Orientation.signs 32 29 0x61a5b394b073a65363527632b371b49063b952b69685b193b273b0739571b371862161a597b4b394a6536352b571b49052b6b193b273b073b571b371b394b193b490b39490a39873b073b3719731b490a94098409140b394b193b073b490b39490a3b073b371b490a94090a3b193b073b371b394b19352735371 box27688_15_gram116_run32_eq (box27688_15_gram116_run64_eq))

private def box27688_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram116_run64 0 0 3 7 (34552960512380) false).map Grid.toRows)
private def box27688_15_gram116_left : Option (Grid 12) := box27688_15_gram116_leftRows.map Grid.ofRows
private theorem box27688_15_gram116_left_eq : splitChild? row27688Orientation.signs box27688_15_gram116_run64 0 0 3 7 (34552960512380) false = box27688_15_gram116_left := by decide +kernel

private def box27688_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram116_run64 0 0 3 7 (34552960512380) true).map Grid.toRows)
private def box27688_15_gram116_right : Option (Grid 12) := box27688_15_gram116_rightRows.map Grid.ofRows
private theorem box27688_15_gram116_right_eq : splitChild? row27688Orientation.signs box27688_15_gram116_run64 0 0 3 7 (34552960512380) true = box27688_15_gram116_right := by decide +kernel

private def box27688_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram116_left.bind (run row27688Orientation.signs 24 0x21b6b1766175b193b273763275a1327063b9a187b3947183708396738173217380739143763296714371973170313270))).map Grid.toRows)
private def box27688_15_gram117_run0 : Option (Grid 12) := box27688_15_gram117_run0Rows.map Grid.ofRows
private theorem box27688_15_gram117_run0_eq : (box27688_15_gram116_left.bind (run row27688Orientation.signs 24 0x21b6b1766175b193b273763275a1327063b9a187b3947183708396738173217380739143763296714371973170313270)) = box27688_15_gram117_run0 := by decide +kernel

private theorem box27688_15_gram117_run : box27688_15_gram116_left.bind (run row27688Orientation.signs 24 0x21b6b1766175b193b273763275a1327063b9a187b3947183708396738173217380739143763296714371973170313270) = box27688_15_gram117_run0 :=
  box27688_15_gram117_run0_eq

def box27688_15_gram117 : Tree 12 := .close 24 0x21b6b1766175b193b273763275a1327063b9a187b3947183708396738173217380739143763296714371973170313270
private theorem box27688_15_gram117_checked : box27688_15_gram117.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram116_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram117_run (by decide +kernel)

private def box27688_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram116_right.bind (run row27688Orientation.signs 32 0xb17661a5a67575a3b193a6737653763275325371914063b952b6b39496a375a390a3a673b2735273a073a65363527632753275a1b571b37153714031b4903270a94063b9a387a187a08752b6b1a5b39475a3b193b2735273a1738173b0738073914390439671b571b371a37143717031b4903270))).map Grid.toRows)
private def box27688_15_gram118_run0 : Option (Grid 12) := box27688_15_gram118_run0Rows.map Grid.ofRows
private theorem box27688_15_gram118_run0_eq : (box27688_15_gram116_right.bind (run row27688Orientation.signs 32 0xb17661a5a67575a3b193a6737653763275325371914063b952b6b39496a375a390a3a673b2735273a073a65363527632753275a1b571b37153714031b4903270a94063b9a387a187a08752b6b1a5b39475a3b193b2735273a1738173b0738073914390439671b571b371a37143717031b4903270)) = box27688_15_gram118_run0 := by decide +kernel

private def box27688_15_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram118_run0.bind (run row27688Orientation.signs 26 0xb17661a5a67575a3b193a6737653763275325371914063b952b6b39496a375a390a3a673b2735273a073a65363527632753275a1))).map Grid.toRows)
private def box27688_15_gram118_run32 : Option (Grid 12) := box27688_15_gram118_run32Rows.map Grid.ofRows
private theorem box27688_15_gram118_run32_eq : (box27688_15_gram118_run0.bind (run row27688Orientation.signs 26 0xb17661a5a67575a3b193a6737653763275325371914063b952b6b39496a375a390a3a673b2735273a073a65363527632753275a1)) = box27688_15_gram118_run32 := by decide +kernel

private theorem box27688_15_gram118_run : box27688_15_gram116_right.bind (run row27688Orientation.signs 58 0xb17661a5a67575a3b193a6737653763275325371914063b952b6b39496a375a390a3a673b2735273a073a65363527632753275a1b571b37153714031b4903270a94063b9a387a187a08752b6b1a5b39475a3b193b2735273a1738173b0738073914390439671b571b371a37143717031b4903270) = box27688_15_gram118_run32 :=
  run_from_eq row27688Orientation.signs 32 26 0xb17661a5a67575a3b193a6737653763275325371914063b952b6b39496a375a390a3a673b2735273a073a65363527632753275a1b571b37153714031b4903270a94063b9a387a187a08752b6b1a5b39475a3b193b2735273a1738173b0738073914390439671b571b371a37143717031b4903270 box27688_15_gram118_run0_eq (box27688_15_gram118_run32_eq)

def box27688_15_gram118 : Tree 12 := .close 58 0xb17661a5a67575a3b193a6737653763275325371914063b952b6b39496a375a390a3a673b2735273a073a65363527632753275a1b571b37153714031b4903270a94063b9a387a187a08752b6b1a5b39475a3b193b2735273a1738173b0738073914390439671b571b371a37143717031b4903270
private theorem box27688_15_gram118_checked : box27688_15_gram118.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram118_run (by decide +kernel)

def box27688_15_gram116 : Tree 12 := .split 93 0x61a5b394b073a65363527632b371b49063b952b69685b193b273b0739571b371862161a597b4b394a6536352b571b49052b6b193b273b073b571b371b394b193b490b39490a39873b073b3719731b490a94098409140b394b193b073b490b39490a3b073b371b490a94090a3b193b073b371b394b19352735371b490a9409140b1a582732173b073a07390438672637275a1b571a4718471b371a371403182703270a187a087b1a5b173a17381738073914375a1b57143717031 3 7 (34552960512380) box27688_15_gram117 box27688_15_gram118
private theorem box27688_15_gram116_checked : box27688_15_gram116.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram116_run box27688_15_gram116_left_eq box27688_15_gram116_right_eq box27688_15_gram117_checked box27688_15_gram118_checked

def box27688_15_gram112 : Tree 12 := .split 7 0xb173b371b1a5a173a387b5735371 1 7 (-67268521168027) box27688_15_gram113 box27688_15_gram116
private theorem box27688_15_gram112_checked : box27688_15_gram112.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram111_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram112_run box27688_15_gram112_left_eq box27688_15_gram112_right_eq box27688_15_gram113_checked box27688_15_gram116_checked

private def box27688_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram111_right.bind (run row27688Orientation.signs 16 0xb1a575a3b5735371b3a975a3a94098a3a173a073a4714031a387a17343717031))).map Grid.toRows)
private def box27688_15_gram119_run0 : Option (Grid 12) := box27688_15_gram119_run0Rows.map Grid.ofRows
private theorem box27688_15_gram119_run0_eq : (box27688_15_gram111_right.bind (run row27688Orientation.signs 16 0xb1a575a3b5735371b3a975a3a94098a3a173a073a4714031a387a17343717031)) = box27688_15_gram119_run0 := by decide +kernel

private theorem box27688_15_gram119_run : box27688_15_gram111_right.bind (run row27688Orientation.signs 16 0xb1a575a3b5735371b3a975a3a94098a3a173a073a4714031a387a17343717031) = box27688_15_gram119_run0 :=
  box27688_15_gram119_run0_eq

private def box27688_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram119_run0 0 0 1 7 (-67268521168027) false).map Grid.toRows)
private def box27688_15_gram119_left : Option (Grid 12) := box27688_15_gram119_leftRows.map Grid.ofRows
private theorem box27688_15_gram119_left_eq : splitChild? row27688Orientation.signs box27688_15_gram119_run0 0 0 1 7 (-67268521168027) false = box27688_15_gram119_left := by decide +kernel

private def box27688_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram119_run0 0 0 1 7 (-67268521168027) true).map Grid.toRows)
private def box27688_15_gram119_right : Option (Grid 12) := box27688_15_gram119_rightRows.map Grid.ofRows
private theorem box27688_15_gram119_right_eq : splitChild? row27688Orientation.signs box27688_15_gram119_run0 0 0 1 7 (-67268521168027) true = box27688_15_gram119_right := by decide +kernel

private def box27688_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram119_left.bind (run row27688Orientation.signs 32 0x6175763263b996858621618586216185b571b371862161855471862161858621b1a561858621615252b6b193b2735273b5719571b3715371b3a975a3b19398738653b37153719741a94097409140b3a9b1a575a3b19382732173904363728671a471b3715371974140313270a940a187a1738173a07391439043a47143717031))).map Grid.toRows)
private def box27688_15_gram120_run0 : Option (Grid 12) := box27688_15_gram120_run0Rows.map Grid.ofRows
private theorem box27688_15_gram120_run0_eq : (box27688_15_gram119_left.bind (run row27688Orientation.signs 32 0x6175763263b996858621618586216185b571b371862161855471862161858621b1a561858621615252b6b193b2735273b5719571b3715371b3a975a3b19398738653b37153719741a94097409140b3a9b1a575a3b19382732173904363728671a471b3715371974140313270a940a187a1738173a07391439043a47143717031)) = box27688_15_gram120_run0 := by decide +kernel

private def box27688_15_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram120_run0.bind (run row27688Orientation.signs 32 0x6175763263b996858621618586216185b571b371862161855471862161858621b1a561858621615252b6b193b2735273b5719571b3715371b3a975a3b1939873))).map Grid.toRows)
private def box27688_15_gram120_run32 : Option (Grid 12) := box27688_15_gram120_run32Rows.map Grid.ofRows
private theorem box27688_15_gram120_run32_eq : (box27688_15_gram120_run0.bind (run row27688Orientation.signs 32 0x6175763263b996858621618586216185b571b371862161855471862161858621b1a561858621615252b6b193b2735273b5719571b3715371b3a975a3b1939873)) = box27688_15_gram120_run32 := by decide +kernel

private theorem box27688_15_gram120_run : box27688_15_gram119_left.bind (run row27688Orientation.signs 64 0x6175763263b996858621618586216185b571b371862161855471862161858621b1a561858621615252b6b193b2735273b5719571b3715371b3a975a3b19398738653b37153719741a94097409140b3a9b1a575a3b19382732173904363728671a471b3715371974140313270a940a187a1738173a07391439043a47143717031) = box27688_15_gram120_run32 :=
  run_from_eq row27688Orientation.signs 32 32 0x6175763263b996858621618586216185b571b371862161855471862161858621b1a561858621615252b6b193b2735273b5719571b3715371b3a975a3b19398738653b37153719741a94097409140b3a9b1a575a3b19382732173904363728671a471b3715371974140313270a940a187a1738173a07391439043a47143717031 box27688_15_gram120_run0_eq (box27688_15_gram120_run32_eq)

private def box27688_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram120_run32 0 0 3 7 (43906137629937) false).map Grid.toRows)
private def box27688_15_gram120_left : Option (Grid 12) := box27688_15_gram120_leftRows.map Grid.ofRows
private theorem box27688_15_gram120_left_eq : splitChild? row27688Orientation.signs box27688_15_gram120_run32 0 0 3 7 (43906137629937) false = box27688_15_gram120_left := by decide +kernel

private def box27688_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram120_run32 0 0 3 7 (43906137629937) true).map Grid.toRows)
private def box27688_15_gram120_right : Option (Grid 12) := box27688_15_gram120_rightRows.map Grid.ofRows
private theorem box27688_15_gram120_right_eq : splitChild? row27688Orientation.signs box27688_15_gram120_run32 0 0 3 7 (43906137629937) true = box27688_15_gram120_right := by decide +kernel

private def box27688_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram120_left.bind (run row27688Orientation.signs 31 0x7152753252b6b57675a3b273217376327532b5715371327063b9b3a9a38752b6968575a3b1939873b273527395439143b371537143719731703186213270))).map Grid.toRows)
private def box27688_15_gram121_run0 : Option (Grid 12) := box27688_15_gram121_run0Rows.map Grid.ofRows
private theorem box27688_15_gram121_run0_eq : (box27688_15_gram120_left.bind (run row27688Orientation.signs 31 0x7152753252b6b57675a3b273217376327532b5715371327063b9b3a9a38752b6968575a3b1939873b273527395439143b371537143719731703186213270)) = box27688_15_gram121_run0 := by decide +kernel

private theorem box27688_15_gram121_run : box27688_15_gram120_left.bind (run row27688Orientation.signs 31 0x7152753252b6b57675a3b273217376327532b5715371327063b9b3a9a38752b6968575a3b1939873b273527395439143b371537143719731703186213270) = box27688_15_gram121_run0 :=
  box27688_15_gram121_run0_eq

def box27688_15_gram121 : Tree 12 := .close 31 0x7152753252b6b57675a3b273217376327532b5715371327063b9b3a9a38752b6968575a3b1939873b273527395439143b371537143719731703186213270
private theorem box27688_15_gram121_checked : box27688_15_gram121.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram120_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram121_run (by decide +kernel)

private def box27688_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram120_right.bind (run row27688Orientation.signs 15 0x52b6b5a352a3b273a273b37153713270b3a9a387b1a575a3a17353717031))).map Grid.toRows)
private def box27688_15_gram122_run0 : Option (Grid 12) := box27688_15_gram122_run0Rows.map Grid.ofRows
private theorem box27688_15_gram122_run0_eq : (box27688_15_gram120_right.bind (run row27688Orientation.signs 15 0x52b6b5a352a3b273a273b37153713270b3a9a387b1a575a3a17353717031)) = box27688_15_gram122_run0 := by decide +kernel

private theorem box27688_15_gram122_run : box27688_15_gram120_right.bind (run row27688Orientation.signs 15 0x52b6b5a352a3b273a273b37153713270b3a9a387b1a575a3a17353717031) = box27688_15_gram122_run0 :=
  box27688_15_gram122_run0_eq

def box27688_15_gram122 : Tree 12 := .close 15 0x52b6b5a352a3b273a273b37153713270b3a9a387b1a575a3a17353717031
private theorem box27688_15_gram122_checked : box27688_15_gram122.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram122_run (by decide +kernel)

def box27688_15_gram120 : Tree 12 := .split 64 0x6175763263b996858621618586216185b571b371862161855471862161858621b1a561858621615252b6b193b2735273b5719571b3715371b3a975a3b19398738653b37153719741a94097409140b3a9b1a575a3b19382732173904363728671a471b3715371974140313270a940a187a1738173a07391439043a47143717031 3 7 (43906137629937) box27688_15_gram121 box27688_15_gram122
private theorem box27688_15_gram120_checked : box27688_15_gram120.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram119_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram120_run box27688_15_gram120_left_eq box27688_15_gram120_right_eq box27688_15_gram121_checked box27688_15_gram122_checked

private def box27688_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram119_right.bind (run row27688Orientation.signs 32 0x70b6b076b07360736072763276b1b761b341b49063b7b376b1766375617575a3b193b07276327532b3715371914063b952b6b26596a390a3b193b2735273a65363526152b571b37163b9b3a952b696a375a3b193b2735273b073a6536352b571b3715371a940914063b9b3a996b752b6b1a5a67575a390a3b193b27352736372b571a471b3715371974140313270a940a187b1a575a3b193a1738173a07391439043a471b371537143717031))).map Grid.toRows)
private def box27688_15_gram123_run0 : Option (Grid 12) := box27688_15_gram123_run0Rows.map Grid.ofRows
private theorem box27688_15_gram123_run0_eq : (box27688_15_gram119_right.bind (run row27688Orientation.signs 32 0x70b6b076b07360736072763276b1b761b341b49063b7b376b1766375617575a3b193b07276327532b3715371914063b952b6b26596a390a3b193b2735273a65363526152b571b37163b9b3a952b696a375a3b193b2735273b073a6536352b571b3715371a940914063b9b3a996b752b6b1a5a67575a390a3b193b27352736372b571a471b3715371974140313270a940a187b1a575a3b193a1738173a07391439043a471b371537143717031)) = box27688_15_gram123_run0 := by decide +kernel

private def box27688_15_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram123_run0.bind (run row27688Orientation.signs 32 0x70b6b076b07360736072763276b1b761b341b49063b7b376b1766375617575a3b193b07276327532b3715371914063b952b6b26596a390a3b193b2735273a65363526152b571b37163b9b3a952b696a375a3b193b2735273b073a6536352b571b3715371a940914063b9b3a9))).map Grid.toRows)
private def box27688_15_gram123_run32 : Option (Grid 12) := box27688_15_gram123_run32Rows.map Grid.ofRows
private theorem box27688_15_gram123_run32_eq : (box27688_15_gram123_run0.bind (run row27688Orientation.signs 32 0x70b6b076b07360736072763276b1b761b341b49063b7b376b1766375617575a3b193b07276327532b3715371914063b952b6b26596a390a3b193b2735273a65363526152b571b37163b9b3a952b696a375a3b193b2735273b073a6536352b571b3715371a940914063b9b3a9)) = box27688_15_gram123_run32 := by decide +kernel

private def box27688_15_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram123_run32.bind (run row27688Orientation.signs 22 0x70b6b076b07360736072763276b1b761b341b49063b7b376b1766375617575a3b193b07276327532b3715371))).map Grid.toRows)
private def box27688_15_gram123_run64 : Option (Grid 12) := box27688_15_gram123_run64Rows.map Grid.ofRows
private theorem box27688_15_gram123_run64_eq : (box27688_15_gram123_run32.bind (run row27688Orientation.signs 22 0x70b6b076b07360736072763276b1b761b341b49063b7b376b1766375617575a3b193b07276327532b3715371)) = box27688_15_gram123_run64 := by decide +kernel

private theorem box27688_15_gram123_run : box27688_15_gram119_right.bind (run row27688Orientation.signs 86 0x70b6b076b07360736072763276b1b761b341b49063b7b376b1766375617575a3b193b07276327532b3715371914063b952b6b26596a390a3b193b2735273a65363526152b571b37163b9b3a952b696a375a3b193b2735273b073a6536352b571b3715371a940914063b9b3a996b752b6b1a5a67575a390a3b193b27352736372b571a471b3715371974140313270a940a187b1a575a3b193a1738173a07391439043a471b371537143717031) = box27688_15_gram123_run64 :=
  run_from_eq row27688Orientation.signs 32 54 0x70b6b076b07360736072763276b1b761b341b49063b7b376b1766375617575a3b193b07276327532b3715371914063b952b6b26596a390a3b193b2735273a65363526152b571b37163b9b3a952b696a375a3b193b2735273b073a6536352b571b3715371a940914063b9b3a996b752b6b1a5a67575a390a3b193b27352736372b571a471b3715371974140313270a940a187b1a575a3b193a1738173a07391439043a471b371537143717031 box27688_15_gram123_run0_eq (run_from_eq row27688Orientation.signs 32 22 0x70b6b076b07360736072763276b1b761b341b49063b7b376b1766375617575a3b193b07276327532b3715371914063b952b6b26596a390a3b193b2735273a65363526152b571b37163b9b3a952b696a375a3b193b2735273b073a6536352b571b3715371a940914063b9b3a9 box27688_15_gram123_run32_eq (box27688_15_gram123_run64_eq))

def box27688_15_gram123 : Tree 12 := .close 86 0x70b6b076b07360736072763276b1b761b341b49063b7b376b1766375617575a3b193b07276327532b3715371914063b952b6b26596a390a3b193b2735273a65363526152b571b37163b9b3a952b696a375a3b193b2735273b073a6536352b571b3715371a940914063b9b3a996b752b6b1a5a67575a390a3b193b27352736372b571a471b3715371974140313270a940a187b1a575a3b193a1738173a07391439043a471b371537143717031
private theorem box27688_15_gram123_checked : box27688_15_gram123.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram123_run (by decide +kernel)

def box27688_15_gram119 : Tree 12 := .split 16 0xb1a575a3b5735371b3a975a3a94098a3a173a073a4714031a387a17343717031 1 7 (-67268521168027) box27688_15_gram120 box27688_15_gram123
private theorem box27688_15_gram119_checked : box27688_15_gram119.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram111_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram119_run box27688_15_gram119_left_eq box27688_15_gram119_right_eq box27688_15_gram120_checked box27688_15_gram123_checked

def box27688_15_gram111 : Tree 12 := .split 7 0x954175a1b0a7a187a087a1737031 3 7 (39229549071159) box27688_15_gram112 box27688_15_gram119
theorem box27688_15_gram111_checked : box27688_15_gram111.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram110_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram111_run box27688_15_gram111_left_eq box27688_15_gram111_right_eq box27688_15_gram112_checked box27688_15_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
