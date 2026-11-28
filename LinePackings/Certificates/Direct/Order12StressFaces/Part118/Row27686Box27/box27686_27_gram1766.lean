module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1728_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_27_gram1766_run0 : Option (Grid 12) := box27686_27_gram1766_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1766_run0_eq : (box27686_27_gram1728_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_27_gram1766_run0 := by decide +kernel

private theorem box27686_27_gram1766_run : box27686_27_gram1728_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_27_gram1766_run0 :=
  box27686_27_gram1766_run0_eq

private def box27686_27_gram1766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1766_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1766_left : Option (Grid 12) := box27686_27_gram1766_leftRows.map Grid.ofRows
private theorem box27686_27_gram1766_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1766_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1766_left := by decide +kernel

private def box27686_27_gram1766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1766_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1766_right : Option (Grid 12) := box27686_27_gram1766_rightRows.map Grid.ofRows
private theorem box27686_27_gram1766_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1766_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1766_right := by decide +kernel

private theorem box27686_27_gram1767_run : box27686_27_gram1766_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1766_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1766_left

private def box27686_27_gram1767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1766_left 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1767_left : Option (Grid 12) := box27686_27_gram1767_leftRows.map Grid.ofRows
private theorem box27686_27_gram1767_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1766_left 0 0 1 7 (-39416545444152) false = box27686_27_gram1767_left := by decide +kernel

private def box27686_27_gram1767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1766_left 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1767_right : Option (Grid 12) := box27686_27_gram1767_rightRows.map Grid.ofRows
private theorem box27686_27_gram1767_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1766_left 0 0 1 7 (-39416545444152) true = box27686_27_gram1767_right := by decide +kernel

private def box27686_27_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1767_left.bind (run row27686Orientation.signs 7 0x84a7a273507387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram1768_run0 : Option (Grid 12) := box27686_27_gram1768_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1768_run0_eq : (box27686_27_gram1767_left.bind (run row27686Orientation.signs 7 0x84a7a273507387a175a1a471a371)) = box27686_27_gram1768_run0 := by decide +kernel

private theorem box27686_27_gram1768_run : box27686_27_gram1767_left.bind (run row27686Orientation.signs 7 0x84a7a273507387a175a1a471a371) = box27686_27_gram1768_run0 :=
  box27686_27_gram1768_run0_eq

private def box27686_27_gram1768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1768_run0 0 0 3 7 (108856998027149) false).map Grid.toRows)
private def box27686_27_gram1768_left : Option (Grid 12) := box27686_27_gram1768_leftRows.map Grid.ofRows
private theorem box27686_27_gram1768_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1768_run0 0 0 3 7 (108856998027149) false = box27686_27_gram1768_left := by decide +kernel

private def box27686_27_gram1768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1768_run0 0 0 3 7 (108856998027149) true).map Grid.toRows)
private def box27686_27_gram1768_right : Option (Grid 12) := box27686_27_gram1768_rightRows.map Grid.ofRows
private theorem box27686_27_gram1768_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1768_run0 0 0 3 7 (108856998027149) true = box27686_27_gram1768_right := by decide +kernel

private def box27686_27_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1768_left.bind (run row27686Orientation.signs 15 0x21a0a27184a021a0a271403121a03270213043a7a0738073a072a3717031))).map Grid.toRows)
private def box27686_27_gram1769_run0 : Option (Grid 12) := box27686_27_gram1769_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1769_run0_eq : (box27686_27_gram1768_left.bind (run row27686Orientation.signs 15 0x21a0a27184a021a0a271403121a03270213043a7a0738073a072a3717031)) = box27686_27_gram1769_run0 := by decide +kernel

private theorem box27686_27_gram1769_run : box27686_27_gram1768_left.bind (run row27686Orientation.signs 15 0x21a0a27184a021a0a271403121a03270213043a7a0738073a072a3717031) = box27686_27_gram1769_run0 :=
  box27686_27_gram1769_run0_eq

private def box27686_27_gram1769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1769_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1769_left : Option (Grid 12) := box27686_27_gram1769_leftRows.map Grid.ofRows
private theorem box27686_27_gram1769_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1769_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1769_left := by decide +kernel

private def box27686_27_gram1769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1769_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1769_right : Option (Grid 12) := box27686_27_gram1769_rightRows.map Grid.ofRows
private theorem box27686_27_gram1769_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1769_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1769_right := by decide +kernel

private def box27686_27_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1769_left.bind (run row27686Orientation.signs 14 0x52a121a098406372765363725371a27180737653637287a175a121a0))).map Grid.toRows)
private def box27686_27_gram1770_run0 : Option (Grid 12) := box27686_27_gram1770_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1770_run0_eq : (box27686_27_gram1769_left.bind (run row27686Orientation.signs 14 0x52a121a098406372765363725371a27180737653637287a175a121a0)) = box27686_27_gram1770_run0 := by decide +kernel

private theorem box27686_27_gram1770_run : box27686_27_gram1769_left.bind (run row27686Orientation.signs 14 0x52a121a098406372765363725371a27180737653637287a175a121a0) = box27686_27_gram1770_run0 :=
  box27686_27_gram1770_run0_eq

private def box27686_27_gram1770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1770_run0 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram1770_left : Option (Grid 12) := box27686_27_gram1770_leftRows.map Grid.ofRows
private theorem box27686_27_gram1770_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1770_run0 0 0 1 7 (-45009775797126) false = box27686_27_gram1770_left := by decide +kernel

private def box27686_27_gram1770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1770_run0 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram1770_right : Option (Grid 12) := box27686_27_gram1770_rightRows.map Grid.ofRows
private theorem box27686_27_gram1770_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1770_run0 0 0 1 7 (-45009775797126) true = box27686_27_gram1770_right := by decide +kernel

private def box27686_27_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1770_left.bind (run row27686Orientation.signs 32 0x409898b6967586758493978386738573807397539843904387a185a195418541762184a021a061a58193a0738073a6539143635287a175a154a1a471a371637153714371a271527132717031))).map Grid.toRows)
private def box27686_27_gram1771_run0 : Option (Grid 12) := box27686_27_gram1771_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1771_run0_eq : (box27686_27_gram1770_left.bind (run row27686Orientation.signs 32 0x409898b6967586758493978386738573807397539843904387a185a195418541762184a021a061a58193a0738073a6539143635287a175a154a1a471a371637153714371a271527132717031)) = box27686_27_gram1771_run0 := by decide +kernel

private def box27686_27_gram1771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1771_run0.bind (run row27686Orientation.signs 6 0x409898b69675867584939783))).map Grid.toRows)
private def box27686_27_gram1771_run32 : Option (Grid 12) := box27686_27_gram1771_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1771_run32_eq : (box27686_27_gram1771_run0.bind (run row27686Orientation.signs 6 0x409898b69675867584939783)) = box27686_27_gram1771_run32 := by decide +kernel

private theorem box27686_27_gram1771_run : box27686_27_gram1770_left.bind (run row27686Orientation.signs 38 0x409898b6967586758493978386738573807397539843904387a185a195418541762184a021a061a58193a0738073a6539143635287a175a154a1a471a371637153714371a271527132717031) = box27686_27_gram1771_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b6967586758493978386738573807397539843904387a185a195418541762184a021a061a58193a0738073a6539143635287a175a154a1a471a371637153714371a271527132717031 box27686_27_gram1771_run0_eq (box27686_27_gram1771_run32_eq)

def box27686_27_gram1771 : Tree 12 := .close 38 0x409898b6967586758493978386738573807397539843904387a185a195418541762184a021a061a58193a0738073a6539143635287a175a154a1a471a371637153714371a271527132717031
private theorem box27686_27_gram1771_checked : box27686_27_gram1771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1770_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1771_run (by decide +kernel)

private def box27686_27_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1770_right.bind (run row27686Orientation.signs 32 0x768086b960a996b896758675978386738573807397539843637153719541762184a021a0a94043a761a5a67587a3a983a07376539143a0726072615275a1a4715471a3714371a27152717031))).map Grid.toRows)
private def box27686_27_gram1772_run0 : Option (Grid 12) := box27686_27_gram1772_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1772_run0_eq : (box27686_27_gram1770_right.bind (run row27686Orientation.signs 32 0x768086b960a996b896758675978386738573807397539843637153719541762184a021a0a94043a761a5a67587a3a983a07376539143a0726072615275a1a4715471a3714371a27152717031)) = box27686_27_gram1772_run0 := by decide +kernel

private def box27686_27_gram1772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1772_run0.bind (run row27686Orientation.signs 6 0x768086b960a996b896758675))).map Grid.toRows)
private def box27686_27_gram1772_run32 : Option (Grid 12) := box27686_27_gram1772_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1772_run32_eq : (box27686_27_gram1772_run0.bind (run row27686Orientation.signs 6 0x768086b960a996b896758675)) = box27686_27_gram1772_run32 := by decide +kernel

private theorem box27686_27_gram1772_run : box27686_27_gram1770_right.bind (run row27686Orientation.signs 38 0x768086b960a996b896758675978386738573807397539843637153719541762184a021a0a94043a761a5a67587a3a983a07376539143a0726072615275a1a4715471a3714371a27152717031) = box27686_27_gram1772_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x768086b960a996b896758675978386738573807397539843637153719541762184a021a0a94043a761a5a67587a3a983a07376539143a0726072615275a1a4715471a3714371a27152717031 box27686_27_gram1772_run0_eq (box27686_27_gram1772_run32_eq)

def box27686_27_gram1772 : Tree 12 := .close 38 0x768086b960a996b896758675978386738573807397539843637153719541762184a021a0a94043a761a5a67587a3a983a07376539143a0726072615275a1a4715471a3714371a27152717031
private theorem box27686_27_gram1772_checked : box27686_27_gram1772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1770_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1772_run (by decide +kernel)

def box27686_27_gram1770 : Tree 12 := .split 14 0x52a121a098406372765363725371a27180737653637287a175a121a0 1 7 (-45009775797126) box27686_27_gram1771 box27686_27_gram1772
private theorem box27686_27_gram1770_checked : box27686_27_gram1770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1769_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1770_run box27686_27_gram1770_left_eq box27686_27_gram1770_right_eq box27686_27_gram1771_checked box27686_27_gram1772_checked

private def box27686_27_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1769_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675867561758621762161a576536372a62161a5a62161a5a271a62121a0615252a19571a271954121a09840849397838573827352739843914390435371a271403184a021a08490984043a732a787a3a073807387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_27_gram1773_run0 : Option (Grid 12) := box27686_27_gram1773_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1773_run0_eq : (box27686_27_gram1769_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675867561758621762161a576536372a62161a5a62161a5a271a62121a0615252a19571a271954121a09840849397838573827352739843914390435371a271403184a021a08490984043a732a787a3a073807387a175a154a1a471a371a271)) = box27686_27_gram1773_run0 := by decide +kernel

private def box27686_27_gram1773_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1773_run0.bind (run row27686Orientation.signs 21 0x81628132826186b996b89675867561758621762161a576536372a62161a5a62161a5a271a62121a06152))).map Grid.toRows)
private def box27686_27_gram1773_run32 : Option (Grid 12) := box27686_27_gram1773_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1773_run32_eq : (box27686_27_gram1773_run0.bind (run row27686Orientation.signs 21 0x81628132826186b996b89675867561758621762161a576536372a62161a5a62161a5a271a62121a06152)) = box27686_27_gram1773_run32 := by decide +kernel

private theorem box27686_27_gram1773_run : box27686_27_gram1769_right.bind (run row27686Orientation.signs 53 0x81628132826186b996b89675867561758621762161a576536372a62161a5a62161a5a271a62121a0615252a19571a271954121a09840849397838573827352739843914390435371a271403184a021a08490984043a732a787a3a073807387a175a154a1a471a371a271) = box27686_27_gram1773_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x81628132826186b996b89675867561758621762161a576536372a62161a5a62161a5a271a62121a0615252a19571a271954121a09840849397838573827352739843914390435371a271403184a021a08490984043a732a787a3a073807387a175a154a1a471a371a271 box27686_27_gram1773_run0_eq (box27686_27_gram1773_run32_eq)

def box27686_27_gram1773 : Tree 12 := .close 53 0x81628132826186b996b89675867561758621762161a576536372a62161a5a62161a5a271a62121a0615252a19571a271954121a09840849397838573827352739843914390435371a271403184a021a08490984043a732a787a3a073807387a175a154a1a471a371a271
private theorem box27686_27_gram1773_checked : box27686_27_gram1773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1769_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1773_run (by decide +kernel)

def box27686_27_gram1769 : Tree 12 := .split 15 0x21a0a27184a021a0a271403121a03270213043a7a0738073a072a3717031 1 10 (101651607059009) box27686_27_gram1770 box27686_27_gram1773
private theorem box27686_27_gram1769_checked : box27686_27_gram1769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1768_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1769_run box27686_27_gram1769_left_eq box27686_27_gram1769_right_eq box27686_27_gram1770_checked box27686_27_gram1773_checked

private def box27686_27_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1768_right.bind (run row27686Orientation.signs 14 0xa271403121a032702173a073765391436372a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram1774_run0 : Option (Grid 12) := box27686_27_gram1774_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1774_run0_eq : (box27686_27_gram1768_right.bind (run row27686Orientation.signs 14 0xa271403121a032702173a073765391436372a072a371537143717031)) = box27686_27_gram1774_run0 := by decide +kernel

private theorem box27686_27_gram1774_run : box27686_27_gram1768_right.bind (run row27686Orientation.signs 14 0xa271403121a032702173a073765391436372a072a371537143717031) = box27686_27_gram1774_run0 :=
  box27686_27_gram1774_run0_eq

private def box27686_27_gram1774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1774_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1774_left : Option (Grid 12) := box27686_27_gram1774_leftRows.map Grid.ofRows
private theorem box27686_27_gram1774_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1774_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1774_left := by decide +kernel

private def box27686_27_gram1774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1774_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1774_right : Option (Grid 12) := box27686_27_gram1774_rightRows.map Grid.ofRows
private theorem box27686_27_gram1774_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1774_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1774_right := by decide +kernel

private def box27686_27_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1774_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561759783827385a1957185418621762182a021a0849098408173807397537653914390436372615287a152a15371a27152719541403184a021a08490984043a78173a07380737653637287a175a154a1a471a371a271a05121a0))).map Grid.toRows)
private def box27686_27_gram1775_run0 : Option (Grid 12) := box27686_27_gram1775_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1775_run0_eq : (box27686_27_gram1774_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561759783827385a1957185418621762182a021a0849098408173807397537653914390436372615287a152a15371a27152719541403184a021a08490984043a78173a07380737653637287a175a154a1a471a371a271a05121a0)) = box27686_27_gram1775_run0 := by decide +kernel

private def box27686_27_gram1775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1775_run0.bind (run row27686Orientation.signs 18 0x826186b996b89675867561759783827385a1957185418621762182a021a0849098408173))).map Grid.toRows)
private def box27686_27_gram1775_run32 : Option (Grid 12) := box27686_27_gram1775_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1775_run32_eq : (box27686_27_gram1775_run0.bind (run row27686Orientation.signs 18 0x826186b996b89675867561759783827385a1957185418621762182a021a0849098408173)) = box27686_27_gram1775_run32 := by decide +kernel

private theorem box27686_27_gram1775_run : box27686_27_gram1774_left.bind (run row27686Orientation.signs 50 0x826186b996b89675867561759783827385a1957185418621762182a021a0849098408173807397537653914390436372615287a152a15371a27152719541403184a021a08490984043a78173a07380737653637287a175a154a1a471a371a271a05121a0) = box27686_27_gram1775_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x826186b996b89675867561759783827385a1957185418621762182a021a0849098408173807397537653914390436372615287a152a15371a27152719541403184a021a08490984043a78173a07380737653637287a175a154a1a471a371a271a05121a0 box27686_27_gram1775_run0_eq (box27686_27_gram1775_run32_eq)

def box27686_27_gram1775 : Tree 12 := .close 50 0x826186b996b89675867561759783827385a1957185418621762182a021a0849098408173807397537653914390436372615287a152a15371a27152719541403184a021a08490984043a78173a07380737653637287a175a154a1a471a371a271a05121a0
private theorem box27686_27_gram1775_checked : box27686_27_gram1775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1774_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1775_run (by decide +kernel)

private def box27686_27_gram1776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1774_right.bind (run row27686Orientation.signs 32 0x862186b996b8967586756175978395718621762182a0984061a585738273a62184a021a091439043615287a185a152a15371a271527195418541403184a021a0849043a732a78173a07380737653637287a175a154a1a471a371a271a05121a0))).map Grid.toRows)
private def box27686_27_gram1776_run0 : Option (Grid 12) := box27686_27_gram1776_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1776_run0_eq : (box27686_27_gram1774_right.bind (run row27686Orientation.signs 32 0x862186b996b8967586756175978395718621762182a0984061a585738273a62184a021a091439043615287a185a152a15371a271527195418541403184a021a0849043a732a78173a07380737653637287a175a154a1a471a371a271a05121a0)) = box27686_27_gram1776_run0 := by decide +kernel

private def box27686_27_gram1776_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1776_run0.bind (run row27686Orientation.signs 16 0x862186b996b8967586756175978395718621762182a0984061a585738273a621))).map Grid.toRows)
private def box27686_27_gram1776_run32 : Option (Grid 12) := box27686_27_gram1776_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1776_run32_eq : (box27686_27_gram1776_run0.bind (run row27686Orientation.signs 16 0x862186b996b8967586756175978395718621762182a0984061a585738273a621)) = box27686_27_gram1776_run32 := by decide +kernel

private theorem box27686_27_gram1776_run : box27686_27_gram1774_right.bind (run row27686Orientation.signs 48 0x862186b996b8967586756175978395718621762182a0984061a585738273a62184a021a091439043615287a185a152a15371a271527195418541403184a021a0849043a732a78173a07380737653637287a175a154a1a471a371a271a05121a0) = box27686_27_gram1776_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x862186b996b8967586756175978395718621762182a0984061a585738273a62184a021a091439043615287a185a152a15371a271527195418541403184a021a0849043a732a78173a07380737653637287a175a154a1a471a371a271a05121a0 box27686_27_gram1776_run0_eq (box27686_27_gram1776_run32_eq)

def box27686_27_gram1776 : Tree 12 := .close 48 0x862186b996b8967586756175978395718621762182a0984061a585738273a62184a021a091439043615287a185a152a15371a271527195418541403184a021a0849043a732a78173a07380737653637287a175a154a1a471a371a271a05121a0
private theorem box27686_27_gram1776_checked : box27686_27_gram1776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1774_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1776_run (by decide +kernel)

def box27686_27_gram1774 : Tree 12 := .split 14 0xa271403121a032702173a073765391436372a072a371537143717031 1 10 (101651607059009) box27686_27_gram1775 box27686_27_gram1776
private theorem box27686_27_gram1774_checked : box27686_27_gram1774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1768_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1774_run box27686_27_gram1774_left_eq box27686_27_gram1774_right_eq box27686_27_gram1775_checked box27686_27_gram1776_checked

def box27686_27_gram1768 : Tree 12 := .split 7 0x84a7a273507387a175a1a471a371 3 7 (108856998027149) box27686_27_gram1769 box27686_27_gram1774
private theorem box27686_27_gram1768_checked : box27686_27_gram1768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1767_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1768_run box27686_27_gram1768_left_eq box27686_27_gram1768_right_eq box27686_27_gram1769_checked box27686_27_gram1774_checked

private def box27686_27_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1767_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_27_gram1777_run0 : Option (Grid 12) := box27686_27_gram1777_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1777_run0_eq : (box27686_27_gram1767_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_27_gram1777_run0 := by decide +kernel

private theorem box27686_27_gram1777_run : box27686_27_gram1767_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_27_gram1777_run0 :=
  box27686_27_gram1777_run0_eq

private def box27686_27_gram1777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1777_run0 0 0 3 7 (108856998027149) false).map Grid.toRows)
private def box27686_27_gram1777_left : Option (Grid 12) := box27686_27_gram1777_leftRows.map Grid.ofRows
private theorem box27686_27_gram1777_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1777_run0 0 0 3 7 (108856998027149) false = box27686_27_gram1777_left := by decide +kernel

private def box27686_27_gram1777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1777_run0 0 0 3 7 (108856998027149) true).map Grid.toRows)
private def box27686_27_gram1777_right : Option (Grid 12) := box27686_27_gram1777_rightRows.map Grid.ofRows
private theorem box27686_27_gram1777_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1777_run0 0 0 3 7 (108856998027149) true = box27686_27_gram1777_right := by decide +kernel

private def box27686_27_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1777_left.bind (run row27686Orientation.signs 7 0x3270213032a7a273a37153717031))).map Grid.toRows)
private def box27686_27_gram1778_run0 : Option (Grid 12) := box27686_27_gram1778_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1778_run0_eq : (box27686_27_gram1777_left.bind (run row27686Orientation.signs 7 0x3270213032a7a273a37153717031)) = box27686_27_gram1778_run0 := by decide +kernel

private theorem box27686_27_gram1778_run : box27686_27_gram1777_left.bind (run row27686Orientation.signs 7 0x3270213032a7a273a37153717031) = box27686_27_gram1778_run0 :=
  box27686_27_gram1778_run0_eq

private def box27686_27_gram1778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1778_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1778_left : Option (Grid 12) := box27686_27_gram1778_leftRows.map Grid.ofRows
private theorem box27686_27_gram1778_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1778_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1778_left := by decide +kernel

private def box27686_27_gram1778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1778_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1778_right : Option (Grid 12) := box27686_27_gram1778_rightRows.map Grid.ofRows
private theorem box27686_27_gram1778_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1778_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1778_right := by decide +kernel

private def box27686_27_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1778_left.bind (run row27686Orientation.signs 13 0x637221a0765363725273765363725371a0737653637275a154a1))).map Grid.toRows)
private def box27686_27_gram1779_run0 : Option (Grid 12) := box27686_27_gram1779_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1779_run0_eq : (box27686_27_gram1778_left.bind (run row27686Orientation.signs 13 0x637221a0765363725273765363725371a0737653637275a154a1)) = box27686_27_gram1779_run0 := by decide +kernel

private theorem box27686_27_gram1779_run : box27686_27_gram1778_left.bind (run row27686Orientation.signs 13 0x637221a0765363725273765363725371a0737653637275a154a1) = box27686_27_gram1779_run0 :=
  box27686_27_gram1779_run0_eq

private def box27686_27_gram1779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1779_run0 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram1779_left : Option (Grid 12) := box27686_27_gram1779_leftRows.map Grid.ofRows
private theorem box27686_27_gram1779_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1779_run0 0 0 1 7 (-33823315091178) false = box27686_27_gram1779_left := by decide +kernel

private def box27686_27_gram1779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1779_run0 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram1779_right : Option (Grid 12) := box27686_27_gram1779_rightRows.map Grid.ofRows
private theorem box27686_27_gram1779_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1779_run0 0 0 1 7 (-33823315091178) true = box27686_27_gram1779_right := by decide +kernel

private def box27686_27_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1779_left.bind (run row27686Orientation.signs 31 0x86b996b898b69675867597838573867153719541762198a021a0a94061a587a3a0738073a6539143a072635287a175a1a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_27_gram1780_run0 : Option (Grid 12) := box27686_27_gram1780_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1780_run0_eq : (box27686_27_gram1779_left.bind (run row27686Orientation.signs 31 0x86b996b898b69675867597838573867153719541762198a021a0a94061a587a3a0738073a6539143a072635287a175a1a4715471a37153714371a2717031)) = box27686_27_gram1780_run0 := by decide +kernel

private theorem box27686_27_gram1780_run : box27686_27_gram1779_left.bind (run row27686Orientation.signs 31 0x86b996b898b69675867597838573867153719541762198a021a0a94061a587a3a0738073a6539143a072635287a175a1a4715471a37153714371a2717031) = box27686_27_gram1780_run0 :=
  box27686_27_gram1780_run0_eq

def box27686_27_gram1780 : Tree 12 := .close 31 0x86b996b898b69675867597838573867153719541762198a021a0a94061a587a3a0738073a6539143a072635287a175a1a4715471a37153714371a2717031
private theorem box27686_27_gram1780_checked : box27686_27_gram1780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1779_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1780_run (by decide +kernel)

private def box27686_27_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1779_right.bind (run row27686Orientation.signs 32 0x826186b996b821a798b696758675617598a38573827381739753a97186715371a27197419541762198a021a03270a94061a5617587a3a983a0738073a65391439043a072635275a1a4715471a37153714371a27197317031))).map Grid.toRows)
private def box27686_27_gram1781_run0 : Option (Grid 12) := box27686_27_gram1781_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1781_run0_eq : (box27686_27_gram1779_right.bind (run row27686Orientation.signs 32 0x826186b996b821a798b696758675617598a38573827381739753a97186715371a27197419541762198a021a03270a94061a5617587a3a983a0738073a65391439043a072635275a1a4715471a37153714371a27197317031)) = box27686_27_gram1781_run0 := by decide +kernel

private def box27686_27_gram1781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1781_run0.bind (run row27686Orientation.signs 12 0x826186b996b821a798b696758675617598a3857382738173))).map Grid.toRows)
private def box27686_27_gram1781_run32 : Option (Grid 12) := box27686_27_gram1781_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1781_run32_eq : (box27686_27_gram1781_run0.bind (run row27686Orientation.signs 12 0x826186b996b821a798b696758675617598a3857382738173)) = box27686_27_gram1781_run32 := by decide +kernel

private theorem box27686_27_gram1781_run : box27686_27_gram1779_right.bind (run row27686Orientation.signs 44 0x826186b996b821a798b696758675617598a38573827381739753a97186715371a27197419541762198a021a03270a94061a5617587a3a983a0738073a65391439043a072635275a1a4715471a37153714371a27197317031) = box27686_27_gram1781_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b821a798b696758675617598a38573827381739753a97186715371a27197419541762198a021a03270a94061a5617587a3a983a0738073a65391439043a072635275a1a4715471a37153714371a27197317031 box27686_27_gram1781_run0_eq (box27686_27_gram1781_run32_eq)

def box27686_27_gram1781 : Tree 12 := .close 44 0x826186b996b821a798b696758675617598a38573827381739753a97186715371a27197419541762198a021a03270a94061a5617587a3a983a0738073a65391439043a072635275a1a4715471a37153714371a27197317031
private theorem box27686_27_gram1781_checked : box27686_27_gram1781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1779_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1781_run (by decide +kernel)

def box27686_27_gram1779 : Tree 12 := .split 13 0x637221a0765363725273765363725371a0737653637275a154a1 1 7 (-33823315091178) box27686_27_gram1780 box27686_27_gram1781
private theorem box27686_27_gram1779_checked : box27686_27_gram1779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1778_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1779_run box27686_27_gram1779_left_eq box27686_27_gram1779_right_eq box27686_27_gram1780_checked box27686_27_gram1781_checked

private def box27686_27_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1778_right.bind (run row27686Orientation.signs 31 0x86b996b898b69675867176216175762161a59753a6537653635295419830527380739143637252a15371213043a732a787a37653637275a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1782_run0 : Option (Grid 12) := box27686_27_gram1782_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1782_run0_eq : (box27686_27_gram1778_right.bind (run row27686Orientation.signs 31 0x86b996b898b69675867176216175762161a59753a6537653635295419830527380739143637252a15371213043a732a787a37653637275a154a1a471a371)) = box27686_27_gram1782_run0 := by decide +kernel

private theorem box27686_27_gram1782_run : box27686_27_gram1778_right.bind (run row27686Orientation.signs 31 0x86b996b898b69675867176216175762161a59753a6537653635295419830527380739143637252a15371213043a732a787a37653637275a154a1a471a371) = box27686_27_gram1782_run0 :=
  box27686_27_gram1782_run0_eq

def box27686_27_gram1782 : Tree 12 := .close 31 0x86b996b898b69675867176216175762161a59753a6537653635295419830527380739143637252a15371213043a732a787a37653637275a154a1a471a371
private theorem box27686_27_gram1782_checked : box27686_27_gram1782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1778_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1782_run (by decide +kernel)

def box27686_27_gram1778 : Tree 12 := .split 7 0x3270213032a7a273a37153717031 1 10 (101651607059009) box27686_27_gram1779 box27686_27_gram1782
private theorem box27686_27_gram1778_checked : box27686_27_gram1778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1777_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1778_run box27686_27_gram1778_left_eq box27686_27_gram1778_right_eq box27686_27_gram1779_checked box27686_27_gram1782_checked

private def box27686_27_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1777_right.bind (run row27686Orientation.signs 12 0x9830213063727651327032a785738073a072a37153717031))).map Grid.toRows)
private def box27686_27_gram1783_run0 : Option (Grid 12) := box27686_27_gram1783_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1783_run0_eq : (box27686_27_gram1777_right.bind (run row27686Orientation.signs 12 0x9830213063727651327032a785738073a072a37153717031)) = box27686_27_gram1783_run0 := by decide +kernel

private theorem box27686_27_gram1783_run : box27686_27_gram1777_right.bind (run row27686Orientation.signs 12 0x9830213063727651327032a785738073a072a37153717031) = box27686_27_gram1783_run0 :=
  box27686_27_gram1783_run0_eq

private def box27686_27_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1783_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1783_left : Option (Grid 12) := box27686_27_gram1783_leftRows.map Grid.ofRows
private theorem box27686_27_gram1783_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1783_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1783_left := by decide +kernel

private def box27686_27_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1783_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1783_right : Option (Grid 12) := box27686_27_gram1783_rightRows.map Grid.ofRows
private theorem box27686_27_gram1783_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1783_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1783_right := by decide +kernel

private def box27686_27_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1783_left.bind (run row27686Orientation.signs 27 0x86b996b898b696758671957176216175978376219830807376539143635287a163726152527376536372537143a7765375a152a1a471))).map Grid.toRows)
private def box27686_27_gram1784_run0 : Option (Grid 12) := box27686_27_gram1784_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1784_run0_eq : (box27686_27_gram1783_left.bind (run row27686Orientation.signs 27 0x86b996b898b696758671957176216175978376219830807376539143635287a163726152527376536372537143a7765375a152a1a471)) = box27686_27_gram1784_run0 := by decide +kernel

private theorem box27686_27_gram1784_run : box27686_27_gram1783_left.bind (run row27686Orientation.signs 27 0x86b996b898b696758671957176216175978376219830807376539143635287a163726152527376536372537143a7765375a152a1a471) = box27686_27_gram1784_run0 :=
  box27686_27_gram1784_run0_eq

def box27686_27_gram1784 : Tree 12 := .close 27 0x86b996b898b696758671957176216175978376219830807376539143635287a163726152527376536372537143a7765375a152a1a471
private theorem box27686_27_gram1784_checked : box27686_27_gram1784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1783_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1784_run (by decide +kernel)

private def box27686_27_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1783_right.bind (run row27686Orientation.signs 32 0xa09898b69675a9718671762186b996b896758675617597539741954186217621983021a7857391439043615252a15371a271527182a0213043a732a787a3a983a073807387a185a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_27_gram1785_run0 : Option (Grid 12) := box27686_27_gram1785_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1785_run0_eq : (box27686_27_gram1783_right.bind (run row27686Orientation.signs 32 0xa09898b69675a9718671762186b996b896758675617597539741954186217621983021a7857391439043615252a15371a271527182a0213043a732a787a3a983a073807387a185a175a154a1a471a371a271)) = box27686_27_gram1785_run0 := by decide +kernel

private def box27686_27_gram1785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1785_run0.bind (run row27686Orientation.signs 9 0xa09898b69675a9718671762186b996b89675))).map Grid.toRows)
private def box27686_27_gram1785_run32 : Option (Grid 12) := box27686_27_gram1785_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1785_run32_eq : (box27686_27_gram1785_run0.bind (run row27686Orientation.signs 9 0xa09898b69675a9718671762186b996b89675)) = box27686_27_gram1785_run32 := by decide +kernel

private theorem box27686_27_gram1785_run : box27686_27_gram1783_right.bind (run row27686Orientation.signs 41 0xa09898b69675a9718671762186b996b896758675617597539741954186217621983021a7857391439043615252a15371a271527182a0213043a732a787a3a983a073807387a185a175a154a1a471a371a271) = box27686_27_gram1785_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa09898b69675a9718671762186b996b896758675617597539741954186217621983021a7857391439043615252a15371a271527182a0213043a732a787a3a983a073807387a185a175a154a1a471a371a271 box27686_27_gram1785_run0_eq (box27686_27_gram1785_run32_eq)

def box27686_27_gram1785 : Tree 12 := .close 41 0xa09898b69675a9718671762186b996b896758675617597539741954186217621983021a7857391439043615252a15371a271527182a0213043a732a787a3a983a073807387a185a175a154a1a471a371a271
private theorem box27686_27_gram1785_checked : box27686_27_gram1785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1783_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1785_run (by decide +kernel)

def box27686_27_gram1783 : Tree 12 := .split 12 0x9830213063727651327032a785738073a072a37153717031 1 10 (101651607059009) box27686_27_gram1784 box27686_27_gram1785
private theorem box27686_27_gram1783_checked : box27686_27_gram1783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1777_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1783_run box27686_27_gram1783_left_eq box27686_27_gram1783_right_eq box27686_27_gram1784_checked box27686_27_gram1785_checked

def box27686_27_gram1777 : Tree 12 := .split 2 0x87a175a1 3 7 (108856998027149) box27686_27_gram1778 box27686_27_gram1783
private theorem box27686_27_gram1777_checked : box27686_27_gram1777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1767_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1777_run box27686_27_gram1777_left_eq box27686_27_gram1777_right_eq box27686_27_gram1778_checked box27686_27_gram1783_checked

def box27686_27_gram1767 : Tree 12 := .split 0 0x0 1 7 (-39416545444152) box27686_27_gram1768 box27686_27_gram1777
private theorem box27686_27_gram1767_checked : box27686_27_gram1767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1766_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1767_run box27686_27_gram1767_left_eq box27686_27_gram1767_right_eq box27686_27_gram1768_checked box27686_27_gram1777_checked

private def box27686_27_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1766_right.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_27_gram1786_run0 : Option (Grid 12) := box27686_27_gram1786_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1786_run0_eq : (box27686_27_gram1766_right.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_27_gram1786_run0 := by decide +kernel

private theorem box27686_27_gram1786_run : box27686_27_gram1766_right.bind (run row27686Orientation.signs 1 0x54a1) = box27686_27_gram1786_run0 :=
  box27686_27_gram1786_run0_eq

private def box27686_27_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1786_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1786_left : Option (Grid 12) := box27686_27_gram1786_leftRows.map Grid.ofRows
private theorem box27686_27_gram1786_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1786_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1786_left := by decide +kernel

private def box27686_27_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1786_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1786_right : Option (Grid 12) := box27686_27_gram1786_rightRows.map Grid.ofRows
private theorem box27686_27_gram1786_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1786_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1786_right := by decide +kernel

private def box27686_27_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1786_left.bind (run row27686Orientation.signs 8 0x84a743a787a3a27375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1787_run0 : Option (Grid 12) := box27686_27_gram1787_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1787_run0_eq : (box27686_27_gram1786_left.bind (run row27686Orientation.signs 8 0x84a743a787a3a27375a154a1a471a371)) = box27686_27_gram1787_run0 := by decide +kernel

private theorem box27686_27_gram1787_run : box27686_27_gram1786_left.bind (run row27686Orientation.signs 8 0x84a743a787a3a27375a154a1a471a371) = box27686_27_gram1787_run0 :=
  box27686_27_gram1787_run0_eq

private def box27686_27_gram1787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1787_run0 0 0 3 7 (108856998027149) false).map Grid.toRows)
private def box27686_27_gram1787_left : Option (Grid 12) := box27686_27_gram1787_leftRows.map Grid.ofRows
private theorem box27686_27_gram1787_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1787_run0 0 0 3 7 (108856998027149) false = box27686_27_gram1787_left := by decide +kernel

private def box27686_27_gram1787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1787_run0 0 0 3 7 (108856998027149) true).map Grid.toRows)
private def box27686_27_gram1787_right : Option (Grid 12) := box27686_27_gram1787_rightRows.map Grid.ofRows
private theorem box27686_27_gram1787_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1787_run0 0 0 3 7 (108856998027149) true = box27686_27_gram1787_right := by decide +kernel

private def box27686_27_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1787_left.bind (run row27686Orientation.signs 19 0x7653637298408073a271403184a03270213032a787a3a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram1788_run0 : Option (Grid 12) := box27686_27_gram1788_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1788_run0_eq : (box27686_27_gram1787_left.bind (run row27686Orientation.signs 19 0x7653637298408073a271403184a03270213032a787a3a07380739143a072a371537143717031)) = box27686_27_gram1788_run0 := by decide +kernel

private theorem box27686_27_gram1788_run : box27686_27_gram1787_left.bind (run row27686Orientation.signs 19 0x7653637298408073a271403184a03270213032a787a3a07380739143a072a371537143717031) = box27686_27_gram1788_run0 :=
  box27686_27_gram1788_run0_eq

private def box27686_27_gram1788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1788_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1788_left : Option (Grid 12) := box27686_27_gram1788_leftRows.map Grid.ofRows
private theorem box27686_27_gram1788_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1788_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1788_left := by decide +kernel

private def box27686_27_gram1788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1788_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1788_right : Option (Grid 12) := box27686_27_gram1788_rightRows.map Grid.ofRows
private theorem box27686_27_gram1788_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1788_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1788_right := by decide +kernel

private def box27686_27_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1788_left.bind (run row27686Orientation.signs 32 0x98b6967597838671762186b996b896758675617586217621984061a576539571a62184a082a021a0849397838573914390436372615252a15371a271954121a043a787a35273a07380737653637287a175a154a1a471a371a27121a0))).map Grid.toRows)
private def box27686_27_gram1789_run0 : Option (Grid 12) := box27686_27_gram1789_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1789_run0_eq : (box27686_27_gram1788_left.bind (run row27686Orientation.signs 32 0x98b6967597838671762186b996b896758675617586217621984061a576539571a62184a082a021a0849397838573914390436372615252a15371a271954121a043a787a35273a07380737653637287a175a154a1a471a371a27121a0)) = box27686_27_gram1789_run0 := by decide +kernel

private def box27686_27_gram1789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1789_run0.bind (run row27686Orientation.signs 14 0x98b6967597838671762186b996b896758675617586217621984061a5))).map Grid.toRows)
private def box27686_27_gram1789_run32 : Option (Grid 12) := box27686_27_gram1789_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1789_run32_eq : (box27686_27_gram1789_run0.bind (run row27686Orientation.signs 14 0x98b6967597838671762186b996b896758675617586217621984061a5)) = box27686_27_gram1789_run32 := by decide +kernel

private theorem box27686_27_gram1789_run : box27686_27_gram1788_left.bind (run row27686Orientation.signs 46 0x98b6967597838671762186b996b896758675617586217621984061a576539571a62184a082a021a0849397838573914390436372615252a15371a271954121a043a787a35273a07380737653637287a175a154a1a471a371a27121a0) = box27686_27_gram1789_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b6967597838671762186b996b896758675617586217621984061a576539571a62184a082a021a0849397838573914390436372615252a15371a271954121a043a787a35273a07380737653637287a175a154a1a471a371a27121a0 box27686_27_gram1789_run0_eq (box27686_27_gram1789_run32_eq)

def box27686_27_gram1789 : Tree 12 := .close 46 0x98b6967597838671762186b996b896758675617586217621984061a576539571a62184a082a021a0849397838573914390436372615252a15371a271954121a043a787a35273a07380737653637287a175a154a1a471a371a27121a0
private theorem box27686_27_gram1789_checked : box27686_27_gram1789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1788_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1789_run (by decide +kernel)

private def box27686_27_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1788_right.bind (run row27686Orientation.signs 32 0x738686a5637587a385a3a382a6718261762186b996b89675867561759571862176219840974061a584938573827380739753a653765391439043635252a15371a2719541403184a0213043a732a787a35273a073637275a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1790_run0 : Option (Grid 12) := box27686_27_gram1790_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1790_run0_eq : (box27686_27_gram1788_right.bind (run row27686Orientation.signs 32 0x738686a5637587a385a3a382a6718261762186b996b89675867561759571862176219840974061a584938573827380739753a653765391439043635252a15371a2719541403184a0213043a732a787a35273a073637275a154a1a471a371)) = box27686_27_gram1790_run0 := by decide +kernel

private def box27686_27_gram1790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1790_run0.bind (run row27686Orientation.signs 15 0x738686a5637587a385a3a382a6718261762186b996b89675867561759571))).map Grid.toRows)
private def box27686_27_gram1790_run32 : Option (Grid 12) := box27686_27_gram1790_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1790_run32_eq : (box27686_27_gram1790_run0.bind (run row27686Orientation.signs 15 0x738686a5637587a385a3a382a6718261762186b996b89675867561759571)) = box27686_27_gram1790_run32 := by decide +kernel

private theorem box27686_27_gram1790_run : box27686_27_gram1788_right.bind (run row27686Orientation.signs 47 0x738686a5637587a385a3a382a6718261762186b996b89675867561759571862176219840974061a584938573827380739753a653765391439043635252a15371a2719541403184a0213043a732a787a35273a073637275a154a1a471a371) = box27686_27_gram1790_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x738686a5637587a385a3a382a6718261762186b996b89675867561759571862176219840974061a584938573827380739753a653765391439043635252a15371a2719541403184a0213043a732a787a35273a073637275a154a1a471a371 box27686_27_gram1790_run0_eq (box27686_27_gram1790_run32_eq)

def box27686_27_gram1790 : Tree 12 := .close 47 0x738686a5637587a385a3a382a6718261762186b996b89675867561759571862176219840974061a584938573827380739753a653765391439043635252a15371a2719541403184a0213043a732a787a35273a073637275a154a1a471a371
private theorem box27686_27_gram1790_checked : box27686_27_gram1790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1788_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1790_run (by decide +kernel)

def box27686_27_gram1788 : Tree 12 := .split 19 0x7653637298408073a271403184a03270213032a787a3a07380739143a072a371537143717031 1 10 (112947225877595) box27686_27_gram1789 box27686_27_gram1790
private theorem box27686_27_gram1788_checked : box27686_27_gram1788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1787_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1788_run box27686_27_gram1788_left_eq box27686_27_gram1788_right_eq box27686_27_gram1789_checked box27686_27_gram1790_checked

private def box27686_27_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1787_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762186b996756175762161a576a2a6219840615252a19571a271954184a0213052738073914354314031327043a732a787a3a073a072a371537197317031))).map Grid.toRows)
private def box27686_27_gram1791_run0 : Option (Grid 12) := box27686_27_gram1791_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1791_run0_eq : (box27686_27_gram1787_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762186b996756175762161a576a2a6219840615252a19571a271954184a0213052738073914354314031327043a732a787a3a073a072a371537197317031)) = box27686_27_gram1791_run0 := by decide +kernel

private def box27686_27_gram1791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1791_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_27_gram1791_run32 : Option (Grid 12) := box27686_27_gram1791_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1791_run32_eq : (box27686_27_gram1791_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_27_gram1791_run32 := by decide +kernel

private theorem box27686_27_gram1791_run : box27686_27_gram1787_right.bind (run row27686Orientation.signs 36 0x86b996b898b696758671762186b996756175762161a576a2a6219840615252a19571a271954184a0213052738073914354314031327043a732a787a3a073a072a371537197317031) = box27686_27_gram1791_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696758671762186b996756175762161a576a2a6219840615252a19571a271954184a0213052738073914354314031327043a732a787a3a073a072a371537197317031 box27686_27_gram1791_run0_eq (box27686_27_gram1791_run32_eq)

def box27686_27_gram1791 : Tree 12 := .close 36 0x86b996b898b696758671762186b996756175762161a576a2a6219840615252a19571a271954184a0213052738073914354314031327043a732a787a3a073a072a371537197317031
private theorem box27686_27_gram1791_checked : box27686_27_gram1791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1787_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1791_run (by decide +kernel)

def box27686_27_gram1787 : Tree 12 := .split 8 0x84a743a787a3a27375a154a1a471a371 3 7 (108856998027149) box27686_27_gram1788 box27686_27_gram1791
private theorem box27686_27_gram1787_checked : box27686_27_gram1787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1786_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1787_run box27686_27_gram1787_left_eq box27686_27_gram1787_right_eq box27686_27_gram1788_checked box27686_27_gram1791_checked

private def box27686_27_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1786_right.bind (run row27686Orientation.signs 9 0xa273507375a1a47184715471765197317031))).map Grid.toRows)
private def box27686_27_gram1792_run0 : Option (Grid 12) := box27686_27_gram1792_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1792_run0_eq : (box27686_27_gram1786_right.bind (run row27686Orientation.signs 9 0xa273507375a1a47184715471765197317031)) = box27686_27_gram1792_run0 := by decide +kernel

private theorem box27686_27_gram1792_run : box27686_27_gram1786_right.bind (run row27686Orientation.signs 9 0xa273507375a1a47184715471765197317031) = box27686_27_gram1792_run0 :=
  box27686_27_gram1792_run0_eq

private def box27686_27_gram1792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1792_run0 0 0 3 7 (108856998027149) false).map Grid.toRows)
private def box27686_27_gram1792_left : Option (Grid 12) := box27686_27_gram1792_leftRows.map Grid.ofRows
private theorem box27686_27_gram1792_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1792_run0 0 0 3 7 (108856998027149) false = box27686_27_gram1792_left := by decide +kernel

private def box27686_27_gram1792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1792_run0 0 0 3 7 (108856998027149) true).map Grid.toRows)
private def box27686_27_gram1792_right : Option (Grid 12) := box27686_27_gram1792_rightRows.map Grid.ofRows
private theorem box27686_27_gram1792_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1792_run0 0 0 3 7 (108856998027149) true = box27686_27_gram1792_right := by decide +kernel

private def box27686_27_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1792_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175867176216175762182a09840974021a77692615252a1a27140519541923184a092a0a940213021a752738073914350a1a27140513270213043a732a787a3a073a072a371537170313270))).map Grid.toRows)
private def box27686_27_gram1793_run0 : Option (Grid 12) := box27686_27_gram1793_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1793_run0_eq : (box27686_27_gram1792_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175867176216175762182a09840974021a77692615252a1a27140519541923184a092a0a940213021a752738073914350a1a27140513270213043a732a787a3a073a072a371537170313270)) = box27686_27_gram1793_run0 := by decide +kernel

private def box27686_27_gram1793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1793_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b696756175867176216175762182a0))).map Grid.toRows)
private def box27686_27_gram1793_run32 : Option (Grid 12) := box27686_27_gram1793_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1793_run32_eq : (box27686_27_gram1793_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b696756175867176216175762182a0)) = box27686_27_gram1793_run32 := by decide +kernel

private theorem box27686_27_gram1793_run : box27686_27_gram1792_left.bind (run row27686Orientation.signs 43 0x826186b996b898b696756175867176216175762182a09840974021a77692615252a1a27140519541923184a092a0a940213021a752738073914350a1a27140513270213043a732a787a3a073a072a371537170313270) = box27686_27_gram1793_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826186b996b898b696756175867176216175762182a09840974021a77692615252a1a27140519541923184a092a0a940213021a752738073914350a1a27140513270213043a732a787a3a073a072a371537170313270 box27686_27_gram1793_run0_eq (box27686_27_gram1793_run32_eq)

def box27686_27_gram1793 : Tree 12 := .close 43 0x826186b996b898b696756175867176216175762182a09840974021a77692615252a1a27140519541923184a092a0a940213021a752738073914350a1a27140513270213043a732a787a3a073a072a371537170313270
private theorem box27686_27_gram1793_checked : box27686_27_gram1793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1792_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1793_run (by decide +kernel)

private def box27686_27_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1792_right.bind (run row27686Orientation.signs 26 0x86b996b898b69671867176216175762198302130321021a780739143615252a1a27152719731213043a732a787a3a37170313270))).map Grid.toRows)
private def box27686_27_gram1794_run0 : Option (Grid 12) := box27686_27_gram1794_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1794_run0_eq : (box27686_27_gram1792_right.bind (run row27686Orientation.signs 26 0x86b996b898b69671867176216175762198302130321021a780739143615252a1a27152719731213043a732a787a3a37170313270)) = box27686_27_gram1794_run0 := by decide +kernel

private theorem box27686_27_gram1794_run : box27686_27_gram1792_right.bind (run row27686Orientation.signs 26 0x86b996b898b69671867176216175762198302130321021a780739143615252a1a27152719731213043a732a787a3a37170313270) = box27686_27_gram1794_run0 :=
  box27686_27_gram1794_run0_eq

def box27686_27_gram1794 : Tree 12 := .close 26 0x86b996b898b69671867176216175762198302130321021a780739143615252a1a27152719731213043a732a787a3a37170313270
private theorem box27686_27_gram1794_checked : box27686_27_gram1794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1792_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1794_run (by decide +kernel)

def box27686_27_gram1792 : Tree 12 := .split 9 0xa273507375a1a47184715471765197317031 3 7 (108856998027149) box27686_27_gram1793 box27686_27_gram1794
private theorem box27686_27_gram1792_checked : box27686_27_gram1792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1786_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1792_run box27686_27_gram1792_left_eq box27686_27_gram1792_right_eq box27686_27_gram1793_checked box27686_27_gram1794_checked

def box27686_27_gram1786 : Tree 12 := .split 1 0x54a1 1 7 (-39416545444152) box27686_27_gram1787 box27686_27_gram1792
private theorem box27686_27_gram1786_checked : box27686_27_gram1786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1766_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1786_run box27686_27_gram1786_left_eq box27686_27_gram1786_right_eq box27686_27_gram1787_checked box27686_27_gram1792_checked

def box27686_27_gram1766 : Tree 12 := .split 3 0x923032707031 1 10 (107299416468302) box27686_27_gram1767 box27686_27_gram1786
theorem box27686_27_gram1766_checked : box27686_27_gram1766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1728_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1766_run box27686_27_gram1766_left_eq box27686_27_gram1766_right_eq box27686_27_gram1767_checked box27686_27_gram1786_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
