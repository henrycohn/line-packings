module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.Bounds

/-! # Gram checks for row 27919 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_3_gram110_run : box27919_3_gram24_right.bind (run row27919Orientation.signs 0 0x0) = box27919_3_gram24_right :=
  run_from_zero row27919Orientation.signs 0 box27919_3_gram24_right

private def box27919_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram24_right 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27919_3_gram110_left : Option (Grid 12) := box27919_3_gram110_leftRows.map Grid.ofRows
private theorem box27919_3_gram110_left_eq : splitChild? row27919Orientation.signs box27919_3_gram24_right 0 0 1 7 (-63937605559043) false = box27919_3_gram110_left := by decide +kernel

private def box27919_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram24_right 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27919_3_gram110_right : Option (Grid 12) := box27919_3_gram110_rightRows.map Grid.ofRows
private theorem box27919_3_gram110_right_eq : splitChild? row27919Orientation.signs box27919_3_gram24_right 0 0 1 7 (-63937605559043) true = box27919_3_gram110_right := by decide +kernel

private def box27919_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram110_left.bind (run row27919Orientation.signs 32 0x207676837083638260826372806276326081637180737653618261526052813271327032658285216320612032106084827380737031732121303210502121303210213032102130321082713271))).map Grid.toRows)
private def box27919_3_gram111_run0 : Option (Grid 12) := box27919_3_gram111_run0Rows.map Grid.ofRows
private theorem box27919_3_gram111_run0_eq : (box27919_3_gram110_left.bind (run row27919Orientation.signs 32 0x207676837083638260826372806276326081637180737653618261526052813271327032658285216320612032106084827380737031732121303210502121303210213032102130321082713271)) = box27919_3_gram111_run0 := by decide +kernel

private def box27919_3_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram111_run0.bind (run row27919Orientation.signs 7 0x2076768370836382608263728062))).map Grid.toRows)
private def box27919_3_gram111_run32 : Option (Grid 12) := box27919_3_gram111_run32Rows.map Grid.ofRows
private theorem box27919_3_gram111_run32_eq : (box27919_3_gram111_run0.bind (run row27919Orientation.signs 7 0x2076768370836382608263728062)) = box27919_3_gram111_run32 := by decide +kernel

private theorem box27919_3_gram111_run : box27919_3_gram110_left.bind (run row27919Orientation.signs 39 0x207676837083638260826372806276326081637180737653618261526052813271327032658285216320612032106084827380737031732121303210502121303210213032102130321082713271) = box27919_3_gram111_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x207676837083638260826372806276326081637180737653618261526052813271327032658285216320612032106084827380737031732121303210502121303210213032102130321082713271 box27919_3_gram111_run0_eq (box27919_3_gram111_run32_eq)

def box27919_3_gram111 : Tree 12 := .close 39 0x207676837083638260826372806276326081637180737653618261526052813271327032658285216320612032106084827380737031732121303210502121303210213032102130321082713271
private theorem box27919_3_gram111_checked : box27919_3_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram110_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram111_run (by decide +kernel)

private def box27919_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram110_right.bind (run row27919Orientation.signs 32 0x407550747083408350438062437182717321602121303210715461826152547182715271327121303210715465828032857154718271327121303210715454713271213032107154547132718541215071545471))).map Grid.toRows)
private def box27919_3_gram112_run0 : Option (Grid 12) := box27919_3_gram112_run0Rows.map Grid.ofRows
private theorem box27919_3_gram112_run0_eq : (box27919_3_gram110_right.bind (run row27919Orientation.signs 32 0x407550747083408350438062437182717321602121303210715461826152547182715271327121303210715465828032857154718271327121303210715454713271213032107154547132718541215071545471)) = box27919_3_gram112_run0 := by decide +kernel

private def box27919_3_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram112_run0.bind (run row27919Orientation.signs 10 0x4075507470834083504380624371827173216021))).map Grid.toRows)
private def box27919_3_gram112_run32 : Option (Grid 12) := box27919_3_gram112_run32Rows.map Grid.ofRows
private theorem box27919_3_gram112_run32_eq : (box27919_3_gram112_run0.bind (run row27919Orientation.signs 10 0x4075507470834083504380624371827173216021)) = box27919_3_gram112_run32 := by decide +kernel

private theorem box27919_3_gram112_run : box27919_3_gram110_right.bind (run row27919Orientation.signs 42 0x407550747083408350438062437182717321602121303210715461826152547182715271327121303210715465828032857154718271327121303210715454713271213032107154547132718541215071545471) = box27919_3_gram112_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0x407550747083408350438062437182717321602121303210715461826152547182715271327121303210715465828032857154718271327121303210715454713271213032107154547132718541215071545471 box27919_3_gram112_run0_eq (box27919_3_gram112_run32_eq)

def box27919_3_gram112 : Tree 12 := .close 42 0x407550747083408350438062437182717321602121303210715461826152547182715271327121303210715465828032857154718271327121303210715454713271213032107154547132718541215071545471
private theorem box27919_3_gram112_checked : box27919_3_gram112.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram110_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram112_run (by decide +kernel)

def box27919_3_gram110 : Tree 12 := .split 0 0x0 1 7 (-63937605559043) box27919_3_gram111 box27919_3_gram112
theorem box27919_3_gram110_checked : box27919_3_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram110_run box27919_3_gram110_left_eq box27919_3_gram110_right_eq box27919_3_gram111_checked box27919_3_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
