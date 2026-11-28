module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1779_right.bind (run row27686Orientation.signs 2 0x75a17031))).map Grid.toRows)
private def box27686_28_gram1789_run0 : Option (Grid 12) := box27686_28_gram1789_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1789_run0_eq : (box27686_28_gram1779_right.bind (run row27686Orientation.signs 2 0x75a17031)) = box27686_28_gram1789_run0 := by decide +kernel

private theorem box27686_28_gram1789_run : box27686_28_gram1779_right.bind (run row27686Orientation.signs 2 0x75a17031) = box27686_28_gram1789_run0 :=
  box27686_28_gram1789_run0_eq

private def box27686_28_gram1789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1789_run0 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram1789_left : Option (Grid 12) := box27686_28_gram1789_leftRows.map Grid.ofRows
private theorem box27686_28_gram1789_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1789_run0 0 0 3 7 (109169274574467) false = box27686_28_gram1789_left := by decide +kernel

private def box27686_28_gram1789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1789_run0 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram1789_right : Option (Grid 12) := box27686_28_gram1789_rightRows.map Grid.ofRows
private theorem box27686_28_gram1789_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1789_run0 0 0 3 7 (109169274574467) true = box27686_28_gram1789_right := by decide +kernel

private def box27686_28_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1789_left.bind (run row27686Orientation.signs 10 0x2173765363723270507376536372607270313270))).map Grid.toRows)
private def box27686_28_gram1790_run0 : Option (Grid 12) := box27686_28_gram1790_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1790_run0_eq : (box27686_28_gram1789_left.bind (run row27686Orientation.signs 10 0x2173765363723270507376536372607270313270)) = box27686_28_gram1790_run0 := by decide +kernel

private theorem box27686_28_gram1790_run : box27686_28_gram1789_left.bind (run row27686Orientation.signs 10 0x2173765363723270507376536372607270313270) = box27686_28_gram1790_run0 :=
  box27686_28_gram1790_run0_eq

private def box27686_28_gram1790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1790_run0 0 0 1 10 (90779292159760) false).map Grid.toRows)
private def box27686_28_gram1790_left : Option (Grid 12) := box27686_28_gram1790_leftRows.map Grid.ofRows
private theorem box27686_28_gram1790_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1790_run0 0 0 1 10 (90779292159760) false = box27686_28_gram1790_left := by decide +kernel

private def box27686_28_gram1790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1790_run0 0 0 1 10 (90779292159760) true).map Grid.toRows)
private def box27686_28_gram1790_right : Option (Grid 12) := box27686_28_gram1790_rightRows.map Grid.ofRows
private theorem box27686_28_gram1790_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1790_run0 0 0 1 10 (90779292159760) true = box27686_28_gram1790_right := by decide +kernel

private def box27686_28_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1790_left.bind (run row27686Orientation.signs 17 0x765363706175765363707653637098307653537140518073637287a175a154a1a471))).map Grid.toRows)
private def box27686_28_gram1791_run0 : Option (Grid 12) := box27686_28_gram1791_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1791_run0_eq : (box27686_28_gram1790_left.bind (run row27686Orientation.signs 17 0x765363706175765363707653637098307653537140518073637287a175a154a1a471)) = box27686_28_gram1791_run0 := by decide +kernel

private theorem box27686_28_gram1791_run : box27686_28_gram1790_left.bind (run row27686Orientation.signs 17 0x765363706175765363707653637098307653537140518073637287a175a154a1a471) = box27686_28_gram1791_run0 :=
  box27686_28_gram1791_run0_eq

private def box27686_28_gram1791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1791_run0 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram1791_left : Option (Grid 12) := box27686_28_gram1791_leftRows.map Grid.ofRows
private theorem box27686_28_gram1791_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1791_run0 0 0 1 7 (-34332709842601) false = box27686_28_gram1791_left := by decide +kernel

private def box27686_28_gram1791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1791_run0 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram1791_right : Option (Grid 12) := box27686_28_gram1791_rightRows.map Grid.ofRows
private theorem box27686_28_gram1791_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1791_run0 0 0 1 7 (-34332709842601) true = box27686_28_gram1791_right := by decide +kernel

private def box27686_28_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1791_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759753984387a185a15371437195418541762184a021a096b843a761759783867381736173a073807391436372a072763287a175a1a4715471a37163714371a27132717031))).map Grid.toRows)
private def box27686_28_gram1792_run0 : Option (Grid 12) := box27686_28_gram1792_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1792_run0_eq : (box27686_28_gram1791_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759753984387a185a15371437195418541762184a021a096b843a761759783867381736173a073807391436372a072763287a175a1a4715471a37163714371a27132717031)) = box27686_28_gram1792_run0 := by decide +kernel

private def box27686_28_gram1792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1792_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696758675637597539843))).map Grid.toRows)
private def box27686_28_gram1792_run32 : Option (Grid 12) := box27686_28_gram1792_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1792_run32_eq : (box27686_28_gram1792_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696758675637597539843)) = box27686_28_gram1792_run32 := by decide +kernel

private theorem box27686_28_gram1792_run : box27686_28_gram1791_left.bind (run row27686Orientation.signs 41 0x63b996b8b39898b69675867563759753984387a185a15371437195418541762184a021a096b843a761759783867381736173a073807391436372a072763287a175a1a4715471a37163714371a27132717031) = box27686_28_gram1792_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b69675867563759753984387a185a15371437195418541762184a021a096b843a761759783867381736173a073807391436372a072763287a175a1a4715471a37163714371a27132717031 box27686_28_gram1792_run0_eq (box27686_28_gram1792_run32_eq)

def box27686_28_gram1792 : Tree 12 := .close 41 0x63b996b8b39898b69675867563759753984387a185a15371437195418541762184a021a096b843a761759783867381736173a073807391436372a072763287a175a1a4715471a37163714371a27132717031
private theorem box27686_28_gram1792_checked : box27686_28_gram1792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1791_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1792_run (by decide +kernel)

private def box27686_28_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1791_right.bind (run row27686Orientation.signs 32 0x98b69675978387a186719571762121a0983086b996b8967586756175978386738573817380737632957163715371a27163703270983032a76175607587a39783a07380735073765391439043a072607287a175a1a371537143717031))).map Grid.toRows)
private def box27686_28_gram1793_run0 : Option (Grid 12) := box27686_28_gram1793_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1793_run0_eq : (box27686_28_gram1791_right.bind (run row27686Orientation.signs 32 0x98b69675978387a186719571762121a0983086b996b8967586756175978386738573817380737632957163715371a27163703270983032a76175607587a39783a07380735073765391439043a072607287a175a1a371537143717031)) = box27686_28_gram1793_run0 := by decide +kernel

private def box27686_28_gram1793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1793_run0.bind (run row27686Orientation.signs 14 0x98b69675978387a186719571762121a0983086b996b8967586756175))).map Grid.toRows)
private def box27686_28_gram1793_run32 : Option (Grid 12) := box27686_28_gram1793_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1793_run32_eq : (box27686_28_gram1793_run0.bind (run row27686Orientation.signs 14 0x98b69675978387a186719571762121a0983086b996b8967586756175)) = box27686_28_gram1793_run32 := by decide +kernel

private theorem box27686_28_gram1793_run : box27686_28_gram1791_right.bind (run row27686Orientation.signs 46 0x98b69675978387a186719571762121a0983086b996b8967586756175978386738573817380737632957163715371a27163703270983032a76175607587a39783a07380735073765391439043a072607287a175a1a371537143717031) = box27686_28_gram1793_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b69675978387a186719571762121a0983086b996b8967586756175978386738573817380737632957163715371a27163703270983032a76175607587a39783a07380735073765391439043a072607287a175a1a371537143717031 box27686_28_gram1793_run0_eq (box27686_28_gram1793_run32_eq)

def box27686_28_gram1793 : Tree 12 := .close 46 0x98b69675978387a186719571762121a0983086b996b8967586756175978386738573817380737632957163715371a27163703270983032a76175607587a39783a07380735073765391439043a072607287a175a1a371537143717031
private theorem box27686_28_gram1793_checked : box27686_28_gram1793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1791_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1793_run (by decide +kernel)

def box27686_28_gram1791 : Tree 12 := .split 17 0x765363706175765363707653637098307653537140518073637287a175a154a1a471 1 7 (-34332709842601) box27686_28_gram1792 box27686_28_gram1793
private theorem box27686_28_gram1791_checked : box27686_28_gram1791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1790_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1791_run box27686_28_gram1791_left_eq box27686_28_gram1791_right_eq box27686_28_gram1792_checked box27686_28_gram1793_checked

private def box27686_28_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1790_right.bind (run row27686Orientation.signs 21 0x4051503121a043909830817380737653637254715371a2714051a0737653637287a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1794_run0 : Option (Grid 12) := box27686_28_gram1794_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1794_run0_eq : (box27686_28_gram1790_right.bind (run row27686Orientation.signs 21 0x4051503121a043909830817380737653637254715371a2714051a0737653637287a175a154a1a471a371)) = box27686_28_gram1794_run0 := by decide +kernel

private theorem box27686_28_gram1794_run : box27686_28_gram1790_right.bind (run row27686Orientation.signs 21 0x4051503121a043909830817380737653637254715371a2714051a0737653637287a175a154a1a471a371) = box27686_28_gram1794_run0 :=
  box27686_28_gram1794_run0_eq

private def box27686_28_gram1794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1794_run0 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram1794_left : Option (Grid 12) := box27686_28_gram1794_leftRows.map Grid.ofRows
private theorem box27686_28_gram1794_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1794_run0 0 0 1 7 (-34332709842601) false = box27686_28_gram1794_left := by decide +kernel

private def box27686_28_gram1794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1794_run0 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram1794_right : Option (Grid 12) := box27686_28_gram1794_rightRows.map Grid.ofRows
private theorem box27686_28_gram1794_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1794_run0 0 0 1 7 (-34332709842601) true = box27686_28_gram1794_right := by decide +kernel

private def box27686_28_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1794_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561759783867382738173975398436352763252a16371537143715271954184a032a021a06370327043a76175607587a3a0738073507376539143a072607287a175a154a1a4715471a37153714371a27170316370))).map Grid.toRows)
private def box27686_28_gram1795_run0 : Option (Grid 12) := box27686_28_gram1795_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1795_run0_eq : (box27686_28_gram1794_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561759783867382738173975398436352763252a16371537143715271954184a032a021a06370327043a76175607587a3a0738073507376539143a072607287a175a154a1a4715471a37153714371a27170316370)) = box27686_28_gram1795_run0 := by decide +kernel

private def box27686_28_gram1795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1795_run0.bind (run row27686Orientation.signs 14 0x826186b996b8967561759783867382738173975398436352763252a1))).map Grid.toRows)
private def box27686_28_gram1795_run32 : Option (Grid 12) := box27686_28_gram1795_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1795_run32_eq : (box27686_28_gram1795_run0.bind (run row27686Orientation.signs 14 0x826186b996b8967561759783867382738173975398436352763252a1)) = box27686_28_gram1795_run32 := by decide +kernel

private theorem box27686_28_gram1795_run : box27686_28_gram1794_left.bind (run row27686Orientation.signs 46 0x826186b996b8967561759783867382738173975398436352763252a16371537143715271954184a032a021a06370327043a76175607587a3a0738073507376539143a072607287a175a154a1a4715471a37153714371a27170316370) = box27686_28_gram1795_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x826186b996b8967561759783867382738173975398436352763252a16371537143715271954184a032a021a06370327043a76175607587a3a0738073507376539143a072607287a175a154a1a4715471a37153714371a27170316370 box27686_28_gram1795_run0_eq (box27686_28_gram1795_run32_eq)

def box27686_28_gram1795 : Tree 12 := .close 46 0x826186b996b8967561759783867382738173975398436352763252a16371537143715271954184a032a021a06370327043a76175607587a3a0738073507376539143a072607287a175a154a1a4715471a37153714371a27170316370
private theorem box27686_28_gram1795_checked : box27686_28_gram1795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1794_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1795_run (by decide +kernel)

private def box27686_28_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1794_right.bind (run row27686Orientation.signs 32 0x98b69675867195719741762121a0983086b996b896758675617598a3978386738573817380737632a9719571637153716370327032a76175607587a3a9839783a07391439043a072607287a175a1a37143717031))).map Grid.toRows)
private def box27686_28_gram1796_run0 : Option (Grid 12) := box27686_28_gram1796_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1796_run0_eq : (box27686_28_gram1794_right.bind (run row27686Orientation.signs 32 0x98b69675867195719741762121a0983086b996b896758675617598a3978386738573817380737632a9719571637153716370327032a76175607587a3a9839783a07391439043a072607287a175a1a37143717031)) = box27686_28_gram1796_run0 := by decide +kernel

private def box27686_28_gram1796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1796_run0.bind (run row27686Orientation.signs 10 0x98b69675867195719741762121a0983086b996b8))).map Grid.toRows)
private def box27686_28_gram1796_run32 : Option (Grid 12) := box27686_28_gram1796_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1796_run32_eq : (box27686_28_gram1796_run0.bind (run row27686Orientation.signs 10 0x98b69675867195719741762121a0983086b996b8)) = box27686_28_gram1796_run32 := by decide +kernel

private theorem box27686_28_gram1796_run : box27686_28_gram1794_right.bind (run row27686Orientation.signs 42 0x98b69675867195719741762121a0983086b996b896758675617598a3978386738573817380737632a9719571637153716370327032a76175607587a3a9839783a07391439043a072607287a175a1a37143717031) = box27686_28_gram1796_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b69675867195719741762121a0983086b996b896758675617598a3978386738573817380737632a9719571637153716370327032a76175607587a3a9839783a07391439043a072607287a175a1a37143717031 box27686_28_gram1796_run0_eq (box27686_28_gram1796_run32_eq)

def box27686_28_gram1796 : Tree 12 := .close 42 0x98b69675867195719741762121a0983086b996b896758675617598a3978386738573817380737632a9719571637153716370327032a76175607587a3a9839783a07391439043a072607287a175a1a37143717031
private theorem box27686_28_gram1796_checked : box27686_28_gram1796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1794_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1796_run (by decide +kernel)

def box27686_28_gram1794 : Tree 12 := .split 21 0x4051503121a043909830817380737653637254715371a2714051a0737653637287a175a154a1a471a371 1 7 (-34332709842601) box27686_28_gram1795 box27686_28_gram1796
private theorem box27686_28_gram1794_checked : box27686_28_gram1794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1790_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1794_run box27686_28_gram1794_left_eq box27686_28_gram1794_right_eq box27686_28_gram1795_checked box27686_28_gram1796_checked

def box27686_28_gram1790 : Tree 12 := .split 10 0x2173765363723270507376536372607270313270 1 10 (90779292159760) box27686_28_gram1791 box27686_28_gram1794
private theorem box27686_28_gram1790_checked : box27686_28_gram1790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1789_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1790_run box27686_28_gram1790_left_eq box27686_28_gram1790_right_eq box27686_28_gram1791_checked box27686_28_gram1794_checked

private def box27686_28_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1789_right.bind (run row27686Orientation.signs 8 0x3270983021738073a072607270313270))).map Grid.toRows)
private def box27686_28_gram1797_run0 : Option (Grid 12) := box27686_28_gram1797_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1797_run0_eq : (box27686_28_gram1789_right.bind (run row27686Orientation.signs 8 0x3270983021738073a072607270313270)) = box27686_28_gram1797_run0 := by decide +kernel

private theorem box27686_28_gram1797_run : box27686_28_gram1789_right.bind (run row27686Orientation.signs 8 0x3270983021738073a072607270313270) = box27686_28_gram1797_run0 :=
  box27686_28_gram1797_run0_eq

private def box27686_28_gram1797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1797_run0 0 0 1 10 (90779292159760) false).map Grid.toRows)
private def box27686_28_gram1797_left : Option (Grid 12) := box27686_28_gram1797_leftRows.map Grid.ofRows
private theorem box27686_28_gram1797_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1797_run0 0 0 1 10 (90779292159760) false = box27686_28_gram1797_left := by decide +kernel

private def box27686_28_gram1797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1797_run0 0 0 1 10 (90779292159760) true).map Grid.toRows)
private def box27686_28_gram1797_right : Option (Grid 12) := box27686_28_gram1797_rightRows.map Grid.ofRows
private theorem box27686_28_gram1797_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1797_run0 0 0 1 10 (90779292159760) true = box27686_28_gram1797_right := by decide +kernel

private def box27686_28_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1797_left.bind (run row27686Orientation.signs 32 0x617576536370765363707653637076536370765360216372615252a1527121a0439081737653904363725371a271403184a021a08490983043a76175a07380737653637287a175a1a471a371a271))).map Grid.toRows)
private def box27686_28_gram1798_run0 : Option (Grid 12) := box27686_28_gram1798_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1798_run0_eq : (box27686_28_gram1797_left.bind (run row27686Orientation.signs 32 0x617576536370765363707653637076536370765360216372615252a1527121a0439081737653904363725371a271403184a021a08490983043a76175a07380737653637287a175a1a471a371a271)) = box27686_28_gram1798_run0 := by decide +kernel

private def box27686_28_gram1798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1798_run0.bind (run row27686Orientation.signs 7 0x6175765363707653637076536370))).map Grid.toRows)
private def box27686_28_gram1798_run32 : Option (Grid 12) := box27686_28_gram1798_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1798_run32_eq : (box27686_28_gram1798_run0.bind (run row27686Orientation.signs 7 0x6175765363707653637076536370)) = box27686_28_gram1798_run32 := by decide +kernel

private theorem box27686_28_gram1798_run : box27686_28_gram1797_left.bind (run row27686Orientation.signs 39 0x617576536370765363707653637076536370765360216372615252a1527121a0439081737653904363725371a271403184a021a08490983043a76175a07380737653637287a175a1a471a371a271) = box27686_28_gram1798_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x617576536370765363707653637076536370765360216372615252a1527121a0439081737653904363725371a271403184a021a08490983043a76175a07380737653637287a175a1a471a371a271 box27686_28_gram1798_run0_eq (box27686_28_gram1798_run32_eq)

private def box27686_28_gram1798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1798_run32 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram1798_left : Option (Grid 12) := box27686_28_gram1798_leftRows.map Grid.ofRows
private theorem box27686_28_gram1798_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1798_run32 0 0 1 7 (-34332709842601) false = box27686_28_gram1798_left := by decide +kernel

private def box27686_28_gram1798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1798_run32 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram1798_right : Option (Grid 12) := box27686_28_gram1798_rightRows.map Grid.ofRows
private theorem box27686_28_gram1798_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1798_run32 0 0 1 7 (-34332709842601) true = box27686_28_gram1798_right := by decide +kernel

private def box27686_28_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1798_left.bind (run row27686Orientation.signs 32 0x98b686a5a675967597839753984385a1537195418541a621762121a096b843a761758673a073984391436352763287a175a184a154a1a4715471a371637153714371a271527132717031))).map Grid.toRows)
private def box27686_28_gram1799_run0 : Option (Grid 12) := box27686_28_gram1799_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1799_run0_eq : (box27686_28_gram1798_left.bind (run row27686Orientation.signs 32 0x98b686a5a675967597839753984385a1537195418541a621762121a096b843a761758673a073984391436352763287a175a184a154a1a4715471a371637153714371a271527132717031)) = box27686_28_gram1799_run0 := by decide +kernel

private def box27686_28_gram1799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1799_run0.bind (run row27686Orientation.signs 5 0x98b686a5a67596759783))).map Grid.toRows)
private def box27686_28_gram1799_run32 : Option (Grid 12) := box27686_28_gram1799_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1799_run32_eq : (box27686_28_gram1799_run0.bind (run row27686Orientation.signs 5 0x98b686a5a67596759783)) = box27686_28_gram1799_run32 := by decide +kernel

private theorem box27686_28_gram1799_run : box27686_28_gram1798_left.bind (run row27686Orientation.signs 37 0x98b686a5a675967597839753984385a1537195418541a621762121a096b843a761758673a073984391436352763287a175a184a154a1a4715471a371637153714371a271527132717031) = box27686_28_gram1799_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b686a5a675967597839753984385a1537195418541a621762121a096b843a761758673a073984391436352763287a175a184a154a1a4715471a371637153714371a271527132717031 box27686_28_gram1799_run0_eq (box27686_28_gram1799_run32_eq)

def box27686_28_gram1799 : Tree 12 := .close 37 0x98b686a5a675967597839753984385a1537195418541a621762121a096b843a761758673a073984391436352763287a175a184a154a1a4715471a371637153714371a271527132717031
private theorem box27686_28_gram1799_checked : box27686_28_gram1799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1798_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1799_run (by decide +kernel)

private def box27686_28_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1798_right.bind (run row27686Orientation.signs 32 0x856285a152a18671826121a086b996b8967561758673857382736352763287a152a1957163715371a27152719741973121a063703270983032a761758173a0738073765391439043a072607287a175a1a37153714371a27170316370))).map Grid.toRows)
private def box27686_28_gram1800_run0 : Option (Grid 12) := box27686_28_gram1800_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1800_run0_eq : (box27686_28_gram1798_right.bind (run row27686Orientation.signs 32 0x856285a152a18671826121a086b996b8967561758673857382736352763287a152a1957163715371a27152719741973121a063703270983032a761758173a0738073765391439043a072607287a175a1a37153714371a27170316370)) = box27686_28_gram1800_run0 := by decide +kernel

private def box27686_28_gram1800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1800_run0.bind (run row27686Orientation.signs 14 0x856285a152a18671826121a086b996b8967561758673857382736352))).map Grid.toRows)
private def box27686_28_gram1800_run32 : Option (Grid 12) := box27686_28_gram1800_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1800_run32_eq : (box27686_28_gram1800_run0.bind (run row27686Orientation.signs 14 0x856285a152a18671826121a086b996b8967561758673857382736352)) = box27686_28_gram1800_run32 := by decide +kernel

private theorem box27686_28_gram1800_run : box27686_28_gram1798_right.bind (run row27686Orientation.signs 46 0x856285a152a18671826121a086b996b8967561758673857382736352763287a152a1957163715371a27152719741973121a063703270983032a761758173a0738073765391439043a072607287a175a1a37153714371a27170316370) = box27686_28_gram1800_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x856285a152a18671826121a086b996b8967561758673857382736352763287a152a1957163715371a27152719741973121a063703270983032a761758173a0738073765391439043a072607287a175a1a37153714371a27170316370 box27686_28_gram1800_run0_eq (box27686_28_gram1800_run32_eq)

def box27686_28_gram1800 : Tree 12 := .close 46 0x856285a152a18671826121a086b996b8967561758673857382736352763287a152a1957163715371a27152719741973121a063703270983032a761758173a0738073765391439043a072607287a175a1a37153714371a27170316370
private theorem box27686_28_gram1800_checked : box27686_28_gram1800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1798_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1800_run (by decide +kernel)

def box27686_28_gram1798 : Tree 12 := .split 39 0x617576536370765363707653637076536370765360216372615252a1527121a0439081737653904363725371a271403184a021a08490983043a76175a07380737653637287a175a1a471a371a271 1 7 (-34332709842601) box27686_28_gram1799 box27686_28_gram1800
private theorem box27686_28_gram1798_checked : box27686_28_gram1798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1797_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1798_run box27686_28_gram1798_left_eq box27686_28_gram1798_right_eq box27686_28_gram1799_checked box27686_28_gram1800_checked

private def box27686_28_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1797_right.bind (run row27686Orientation.signs 32 0x7653817364539143637221a07653637287a152a16371a27121a043907653904363725371a271403121a043a732a7a9838173a0737653637287a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_28_gram1801_run0 : Option (Grid 12) := box27686_28_gram1801_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1801_run0_eq : (box27686_28_gram1797_right.bind (run row27686Orientation.signs 32 0x7653817364539143637221a07653637287a152a16371a27121a043907653904363725371a271403121a043a732a7a9838173a0737653637287a175a154a1a471a371a271)) = box27686_28_gram1801_run0 := by decide +kernel

private def box27686_28_gram1801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1801_run0.bind (run row27686Orientation.signs 2 0x76538173))).map Grid.toRows)
private def box27686_28_gram1801_run32 : Option (Grid 12) := box27686_28_gram1801_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1801_run32_eq : (box27686_28_gram1801_run0.bind (run row27686Orientation.signs 2 0x76538173)) = box27686_28_gram1801_run32 := by decide +kernel

private theorem box27686_28_gram1801_run : box27686_28_gram1797_right.bind (run row27686Orientation.signs 34 0x7653817364539143637221a07653637287a152a16371a27121a043907653904363725371a271403121a043a732a7a9838173a0737653637287a175a154a1a471a371a271) = box27686_28_gram1801_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7653817364539143637221a07653637287a152a16371a27121a043907653904363725371a271403121a043a732a7a9838173a0737653637287a175a154a1a471a371a271 box27686_28_gram1801_run0_eq (box27686_28_gram1801_run32_eq)

private def box27686_28_gram1801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1801_run32 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram1801_left : Option (Grid 12) := box27686_28_gram1801_leftRows.map Grid.ofRows
private theorem box27686_28_gram1801_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1801_run32 0 0 1 7 (-34332709842601) false = box27686_28_gram1801_left := by decide +kernel

private def box27686_28_gram1801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1801_run32 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram1801_right : Option (Grid 12) := box27686_28_gram1801_rightRows.map Grid.ofRows
private theorem box27686_28_gram1801_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1801_run32 0 0 1 7 (-34332709842601) true = box27686_28_gram1801_right := by decide +kernel

private def box27686_28_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1801_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597839753984387a185a1537195418541762184a021a0983043a761a561758173a0738073a65376539143a072635287a175a154a1a4715471a37153714371a271527132717031))).map Grid.toRows)
private def box27686_28_gram1802_run0 : Option (Grid 12) := box27686_28_gram1802_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1802_run0_eq : (box27686_28_gram1801_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597839753984387a185a1537195418541762184a021a0983043a761a561758173a0738073a65376539143a072635287a175a154a1a4715471a37153714371a271527132717031)) = box27686_28_gram1802_run0 := by decide +kernel

private def box27686_28_gram1802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1802_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675978397539843))).map Grid.toRows)
private def box27686_28_gram1802_run32 : Option (Grid 12) := box27686_28_gram1802_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1802_run32_eq : (box27686_28_gram1802_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675978397539843)) = box27686_28_gram1802_run32 := by decide +kernel

private theorem box27686_28_gram1802_run : box27686_28_gram1801_left.bind (run row27686Orientation.signs 40 0x86b996b898b69675867597839753984387a185a1537195418541762184a021a0983043a761a561758173a0738073a65376539143a072635287a175a154a1a4715471a37153714371a271527132717031) = box27686_28_gram1802_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69675867597839753984387a185a1537195418541762184a021a0983043a761a561758173a0738073a65376539143a072635287a175a154a1a4715471a37153714371a271527132717031 box27686_28_gram1802_run0_eq (box27686_28_gram1802_run32_eq)

def box27686_28_gram1802 : Tree 12 := .close 40 0x86b996b898b69675867597839753984387a185a1537195418541762184a021a0983043a761a561758173a0738073a65376539143a072635287a175a154a1a4715471a37153714371a271527132717031
private theorem box27686_28_gram1802_checked : box27686_28_gram1802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1801_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1802_run (by decide +kernel)

private def box27686_28_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1801_right.bind (run row27686Orientation.signs 32 0x85628261862182a086b996b896756175978386738573527380736352763252a1957163715371a27152719741973198a021a063703270a94032a7617587a3a0738073765391439043604364726372a072607275a142a1a971a471a371637153714371a271974197317031))).map Grid.toRows)
private def box27686_28_gram1803_run0 : Option (Grid 12) := box27686_28_gram1803_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1803_run0_eq : (box27686_28_gram1801_right.bind (run row27686Orientation.signs 32 0x85628261862182a086b996b896756175978386738573527380736352763252a1957163715371a27152719741973198a021a063703270a94032a7617587a3a0738073765391439043604364726372a072607275a142a1a971a471a371637153714371a271974197317031)) = box27686_28_gram1803_run0 := by decide +kernel

private def box27686_28_gram1803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1803_run0.bind (run row27686Orientation.signs 21 0x85628261862182a086b996b896756175978386738573527380736352763252a1957163715371a2715271))).map Grid.toRows)
private def box27686_28_gram1803_run32 : Option (Grid 12) := box27686_28_gram1803_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1803_run32_eq : (box27686_28_gram1803_run0.bind (run row27686Orientation.signs 21 0x85628261862182a086b996b896756175978386738573527380736352763252a1957163715371a2715271)) = box27686_28_gram1803_run32 := by decide +kernel

private theorem box27686_28_gram1803_run : box27686_28_gram1801_right.bind (run row27686Orientation.signs 53 0x85628261862182a086b996b896756175978386738573527380736352763252a1957163715371a27152719741973198a021a063703270a94032a7617587a3a0738073765391439043604364726372a072607275a142a1a971a471a371637153714371a271974197317031) = box27686_28_gram1803_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x85628261862182a086b996b896756175978386738573527380736352763252a1957163715371a27152719741973198a021a063703270a94032a7617587a3a0738073765391439043604364726372a072607275a142a1a971a471a371637153714371a271974197317031 box27686_28_gram1803_run0_eq (box27686_28_gram1803_run32_eq)

def box27686_28_gram1803 : Tree 12 := .close 53 0x85628261862182a086b996b896756175978386738573527380736352763252a1957163715371a27152719741973198a021a063703270a94032a7617587a3a0738073765391439043604364726372a072607275a142a1a971a471a371637153714371a271974197317031
private theorem box27686_28_gram1803_checked : box27686_28_gram1803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1801_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1803_run (by decide +kernel)

def box27686_28_gram1801 : Tree 12 := .split 34 0x7653817364539143637221a07653637287a152a16371a27121a043907653904363725371a271403121a043a732a7a9838173a0737653637287a175a154a1a471a371a271 1 7 (-34332709842601) box27686_28_gram1802 box27686_28_gram1803
private theorem box27686_28_gram1801_checked : box27686_28_gram1801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1797_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1801_run box27686_28_gram1801_left_eq box27686_28_gram1801_right_eq box27686_28_gram1802_checked box27686_28_gram1803_checked

def box27686_28_gram1797 : Tree 12 := .split 8 0x3270983021738073a072607270313270 1 10 (90779292159760) box27686_28_gram1798 box27686_28_gram1801
private theorem box27686_28_gram1797_checked : box27686_28_gram1797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1789_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1797_run box27686_28_gram1797_left_eq box27686_28_gram1797_right_eq box27686_28_gram1798_checked box27686_28_gram1801_checked

def box27686_28_gram1789 : Tree 12 := .split 2 0x75a17031 3 7 (109169274574467) box27686_28_gram1790 box27686_28_gram1797
theorem box27686_28_gram1789_checked : box27686_28_gram1789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1779_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1789_run box27686_28_gram1789_left_eq box27686_28_gram1789_right_eq box27686_28_gram1790_checked box27686_28_gram1797_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
