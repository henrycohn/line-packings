module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box04.Bounds

/-! # Gram checks for row 27919 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram24_right.bind (run row27919Orientation.signs 3 0x321021303210))).map Grid.toRows)
private def box27919_4_gram114_run0 : Option (Grid 12) := box27919_4_gram114_run0Rows.map Grid.ofRows
private theorem box27919_4_gram114_run0_eq : (box27919_4_gram24_right.bind (run row27919Orientation.signs 3 0x321021303210)) = box27919_4_gram114_run0 := by decide +kernel

private theorem box27919_4_gram114_run : box27919_4_gram24_right.bind (run row27919Orientation.signs 3 0x321021303210) = box27919_4_gram114_run0 :=
  box27919_4_gram114_run0_eq

private def box27919_4_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram114_run0 0 0 1 7 (-64837470614227) false).map Grid.toRows)
private def box27919_4_gram114_left : Option (Grid 12) := box27919_4_gram114_leftRows.map Grid.ofRows
private theorem box27919_4_gram114_left_eq : splitChild? row27919Orientation.signs box27919_4_gram114_run0 0 0 1 7 (-64837470614227) false = box27919_4_gram114_left := by decide +kernel

private def box27919_4_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram114_run0 0 0 1 7 (-64837470614227) true).map Grid.toRows)
private def box27919_4_gram114_right : Option (Grid 12) := box27919_4_gram114_rightRows.map Grid.ofRows
private theorem box27919_4_gram114_right_eq : splitChild? row27919Orientation.signs box27919_4_gram114_run0 0 0 1 7 (-64837470614227) true = box27919_4_gram114_right := by decide +kernel

private def box27919_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram114_left.bind (run row27919Orientation.signs 21 0x321021b6b175b75361826152813282736582732121303210827373212130321021303210213082713271))).map Grid.toRows)
private def box27919_4_gram115_run0 : Option (Grid 12) := box27919_4_gram115_run0Rows.map Grid.ofRows
private theorem box27919_4_gram115_run0_eq : (box27919_4_gram114_left.bind (run row27919Orientation.signs 21 0x321021b6b175b75361826152813282736582732121303210827373212130321021303210213082713271)) = box27919_4_gram115_run0 := by decide +kernel

private theorem box27919_4_gram115_run : box27919_4_gram114_left.bind (run row27919Orientation.signs 21 0x321021b6b175b75361826152813282736582732121303210827373212130321021303210213082713271) = box27919_4_gram115_run0 :=
  box27919_4_gram115_run0_eq

def box27919_4_gram115 : Tree 12 := .close 21 0x321021b6b175b75361826152813282736582732121303210827373212130321021303210213082713271
private theorem box27919_4_gram115_checked : box27919_4_gram115.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram114_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram115_run (by decide +kernel)

private def box27919_4_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram114_right.bind (run row27919Orientation.signs 32 0x507470834083504380624371827173216021435021303210715461826152813254718271327121303210715450436582857154714371827132715021213032107154547132712130715454713271854171545471))).map Grid.toRows)
private def box27919_4_gram116_run0 : Option (Grid 12) := box27919_4_gram116_run0Rows.map Grid.ofRows
private theorem box27919_4_gram116_run0_eq : (box27919_4_gram114_right.bind (run row27919Orientation.signs 32 0x507470834083504380624371827173216021435021303210715461826152813254718271327121303210715450436582857154714371827132715021213032107154547132712130715454713271854171545471)) = box27919_4_gram116_run0 := by decide +kernel

private def box27919_4_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram116_run0.bind (run row27919Orientation.signs 10 0x5074708340835043806243718271732160214350))).map Grid.toRows)
private def box27919_4_gram116_run32 : Option (Grid 12) := box27919_4_gram116_run32Rows.map Grid.ofRows
private theorem box27919_4_gram116_run32_eq : (box27919_4_gram116_run0.bind (run row27919Orientation.signs 10 0x5074708340835043806243718271732160214350)) = box27919_4_gram116_run32 := by decide +kernel

private theorem box27919_4_gram116_run : box27919_4_gram114_right.bind (run row27919Orientation.signs 42 0x507470834083504380624371827173216021435021303210715461826152813254718271327121303210715450436582857154714371827132715021213032107154547132712130715454713271854171545471) = box27919_4_gram116_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0x507470834083504380624371827173216021435021303210715461826152813254718271327121303210715450436582857154714371827132715021213032107154547132712130715454713271854171545471 box27919_4_gram116_run0_eq (box27919_4_gram116_run32_eq)

def box27919_4_gram116 : Tree 12 := .close 42 0x507470834083504380624371827173216021435021303210715461826152813254718271327121303210715450436582857154714371827132715021213032107154547132712130715454713271854171545471
private theorem box27919_4_gram116_checked : box27919_4_gram116.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram114_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram116_run (by decide +kernel)

def box27919_4_gram114 : Tree 12 := .split 3 0x321021303210 1 7 (-64837470614227) box27919_4_gram115 box27919_4_gram116
theorem box27919_4_gram114_checked : box27919_4_gram114.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram114_run box27919_4_gram114_left_eq box27919_4_gram114_right_eq box27919_4_gram115_checked box27919_4_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
