module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

/-! # Gram checks for row 27919 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram24_right.bind (run row27919Orientation.signs 5 0x32102130321021303210))).map Grid.toRows)
private def box27919_5_gram114_run0 : Option (Grid 12) := box27919_5_gram114_run0Rows.map Grid.ofRows
private theorem box27919_5_gram114_run0_eq : (box27919_5_gram24_right.bind (run row27919Orientation.signs 5 0x32102130321021303210)) = box27919_5_gram114_run0 := by decide +kernel

private theorem box27919_5_gram114_run : box27919_5_gram24_right.bind (run row27919Orientation.signs 5 0x32102130321021303210) = box27919_5_gram114_run0 :=
  box27919_5_gram114_run0_eq

private def box27919_5_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram114_run0 0 0 1 7 (-65738790323292) false).map Grid.toRows)
private def box27919_5_gram114_left : Option (Grid 12) := box27919_5_gram114_leftRows.map Grid.ofRows
private theorem box27919_5_gram114_left_eq : splitChild? row27919Orientation.signs box27919_5_gram114_run0 0 0 1 7 (-65738790323292) false = box27919_5_gram114_left := by decide +kernel

private def box27919_5_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram114_run0 0 0 1 7 (-65738790323292) true).map Grid.toRows)
private def box27919_5_gram114_right : Option (Grid 12) := box27919_5_gram114_rightRows.map Grid.ofRows
private theorem box27919_5_gram114_right_eq : splitChild? row27919Orientation.signs box27919_5_gram114_run0 0 0 1 7 (-65738790323292) true = box27919_5_gram114_right := by decide +kernel

private def box27919_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram114_left.bind (run row27919Orientation.signs 16 0x21b6b175b753b253618261528132827373212130321021303210213082713271))).map Grid.toRows)
private def box27919_5_gram115_run0 : Option (Grid 12) := box27919_5_gram115_run0Rows.map Grid.ofRows
private theorem box27919_5_gram115_run0_eq : (box27919_5_gram114_left.bind (run row27919Orientation.signs 16 0x21b6b175b753b253618261528132827373212130321021303210213082713271)) = box27919_5_gram115_run0 := by decide +kernel

private theorem box27919_5_gram115_run : box27919_5_gram114_left.bind (run row27919Orientation.signs 16 0x21b6b175b753b253618261528132827373212130321021303210213082713271) = box27919_5_gram115_run0 :=
  box27919_5_gram115_run0_eq

def box27919_5_gram115 : Tree 12 := .close 16 0x21b6b175b753b253618261528132827373212130321021303210213082713271
private theorem box27919_5_gram115_checked : box27919_5_gram115.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram114_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram115_run (by decide +kernel)

private def box27919_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram114_right.bind (run row27919Orientation.signs 32 0x8063638260828062863260816371827132712130632061203210715480436182615260528132547143718271527132712130321071545043658285715471437182715271327140514350213032107154504354713271502121307154547143713271854171545471))).map Grid.toRows)
private def box27919_5_gram116_run0 : Option (Grid 12) := box27919_5_gram116_run0Rows.map Grid.ofRows
private theorem box27919_5_gram116_run0_eq : (box27919_5_gram114_right.bind (run row27919Orientation.signs 32 0x8063638260828062863260816371827132712130632061203210715480436182615260528132547143718271527132712130321071545043658285715471437182715271327140514350213032107154504354713271502121307154547143713271854171545471)) = box27919_5_gram116_run0 := by decide +kernel

private def box27919_5_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram116_run0.bind (run row27919Orientation.signs 20 0x80636382608280628632608163718271327121306320612032107154804361826152605281325471))).map Grid.toRows)
private def box27919_5_gram116_run32 : Option (Grid 12) := box27919_5_gram116_run32Rows.map Grid.ofRows
private theorem box27919_5_gram116_run32_eq : (box27919_5_gram116_run0.bind (run row27919Orientation.signs 20 0x80636382608280628632608163718271327121306320612032107154804361826152605281325471)) = box27919_5_gram116_run32 := by decide +kernel

private theorem box27919_5_gram116_run : box27919_5_gram114_right.bind (run row27919Orientation.signs 52 0x8063638260828062863260816371827132712130632061203210715480436182615260528132547143718271527132712130321071545043658285715471437182715271327140514350213032107154504354713271502121307154547143713271854171545471) = box27919_5_gram116_run32 :=
  run_from_eq row27919Orientation.signs 32 20 0x8063638260828062863260816371827132712130632061203210715480436182615260528132547143718271527132712130321071545043658285715471437182715271327140514350213032107154504354713271502121307154547143713271854171545471 box27919_5_gram116_run0_eq (box27919_5_gram116_run32_eq)

def box27919_5_gram116 : Tree 12 := .close 52 0x8063638260828062863260816371827132712130632061203210715480436182615260528132547143718271527132712130321071545043658285715471437182715271327140514350213032107154504354713271502121307154547143713271854171545471
private theorem box27919_5_gram116_checked : box27919_5_gram116.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram114_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram116_run (by decide +kernel)

def box27919_5_gram114 : Tree 12 := .split 5 0x32102130321021303210 1 7 (-65738790323292) box27919_5_gram115 box27919_5_gram116
theorem box27919_5_gram114_checked : box27919_5_gram114.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram114_run box27919_5_gram114_left_eq box27919_5_gram114_right_eq box27919_5_gram115_checked box27919_5_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
