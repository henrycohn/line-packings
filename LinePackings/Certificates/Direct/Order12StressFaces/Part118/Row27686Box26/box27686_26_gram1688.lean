module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1650_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_26_gram1688_run0 : Option (Grid 12) := box27686_26_gram1688_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1688_run0_eq : (box27686_26_gram1650_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_26_gram1688_run0 := by decide +kernel

private theorem box27686_26_gram1688_run : box27686_26_gram1650_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_26_gram1688_run0 :=
  box27686_26_gram1688_run0_eq

private def box27686_26_gram1688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1688_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram1688_left : Option (Grid 12) := box27686_26_gram1688_leftRows.map Grid.ofRows
private theorem box27686_26_gram1688_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1688_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1688_left := by decide +kernel

private def box27686_26_gram1688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1688_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram1688_right : Option (Grid 12) := box27686_26_gram1688_rightRows.map Grid.ofRows
private theorem box27686_26_gram1688_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1688_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1688_right := by decide +kernel

private theorem box27686_26_gram1689_run : box27686_26_gram1688_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1688_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1688_left

private def box27686_26_gram1689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1688_left 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1689_left : Option (Grid 12) := box27686_26_gram1689_leftRows.map Grid.ofRows
private theorem box27686_26_gram1689_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1688_left 0 0 1 7 (-38946335238856) false = box27686_26_gram1689_left := by decide +kernel

private def box27686_26_gram1689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1688_left 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1689_right : Option (Grid 12) := box27686_26_gram1689_rightRows.map Grid.ofRows
private theorem box27686_26_gram1689_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1688_left 0 0 1 7 (-38946335238856) true = box27686_26_gram1689_right := by decide +kernel

private def box27686_26_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1689_left.bind (run row27686Orientation.signs 6 0xa2732173507375a1a471a371))).map Grid.toRows)
private def box27686_26_gram1690_run0 : Option (Grid 12) := box27686_26_gram1690_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1690_run0_eq : (box27686_26_gram1689_left.bind (run row27686Orientation.signs 6 0xa2732173507375a1a471a371)) = box27686_26_gram1690_run0 := by decide +kernel

private theorem box27686_26_gram1690_run : box27686_26_gram1689_left.bind (run row27686Orientation.signs 6 0xa2732173507375a1a471a371) = box27686_26_gram1690_run0 :=
  box27686_26_gram1690_run0_eq

private def box27686_26_gram1690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1690_run0 0 0 3 7 (108545294314623) false).map Grid.toRows)
private def box27686_26_gram1690_left : Option (Grid 12) := box27686_26_gram1690_leftRows.map Grid.ofRows
private theorem box27686_26_gram1690_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1690_run0 0 0 3 7 (108545294314623) false = box27686_26_gram1690_left := by decide +kernel

private def box27686_26_gram1690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1690_run0 0 0 3 7 (108545294314623) true).map Grid.toRows)
private def box27686_26_gram1690_right : Option (Grid 12) := box27686_26_gram1690_rightRows.map Grid.ofRows
private theorem box27686_26_gram1690_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1690_run0 0 0 3 7 (108545294314623) true = box27686_26_gram1690_right := by decide +kernel

private def box27686_26_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1690_left.bind (run row27686Orientation.signs 15 0x21a0a27184a021a0a271403121a0327043a7a0739143a072a37143717031))).map Grid.toRows)
private def box27686_26_gram1691_run0 : Option (Grid 12) := box27686_26_gram1691_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1691_run0_eq : (box27686_26_gram1690_left.bind (run row27686Orientation.signs 15 0x21a0a27184a021a0a271403121a0327043a7a0739143a072a37143717031)) = box27686_26_gram1691_run0 := by decide +kernel

private theorem box27686_26_gram1691_run : box27686_26_gram1690_left.bind (run row27686Orientation.signs 15 0x21a0a27184a021a0a271403121a0327043a7a0739143a072a37143717031) = box27686_26_gram1691_run0 :=
  box27686_26_gram1691_run0_eq

private def box27686_26_gram1691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1691_run0 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1691_left : Option (Grid 12) := box27686_26_gram1691_leftRows.map Grid.ofRows
private theorem box27686_26_gram1691_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1691_run0 0 0 1 10 (101251313512862) false = box27686_26_gram1691_left := by decide +kernel

private def box27686_26_gram1691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1691_run0 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1691_right : Option (Grid 12) := box27686_26_gram1691_rightRows.map Grid.ofRows
private theorem box27686_26_gram1691_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1691_run0 0 0 1 10 (101251313512862) true = box27686_26_gram1691_right := by decide +kernel

private def box27686_26_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1691_left.bind (run row27686Orientation.signs 19 0x637252a121a0984076536372537184a08173a07380737653637287a175a1a471a371a27121a0))).map Grid.toRows)
private def box27686_26_gram1692_run0 : Option (Grid 12) := box27686_26_gram1692_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1692_run0_eq : (box27686_26_gram1691_left.bind (run row27686Orientation.signs 19 0x637252a121a0984076536372537184a08173a07380737653637287a175a1a471a371a27121a0)) = box27686_26_gram1692_run0 := by decide +kernel

private theorem box27686_26_gram1692_run : box27686_26_gram1691_left.bind (run row27686Orientation.signs 19 0x637252a121a0984076536372537184a08173a07380737653637287a175a1a471a371a27121a0) = box27686_26_gram1692_run0 :=
  box27686_26_gram1692_run0_eq

private def box27686_26_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1692_run0 0 0 1 7 (-44578356807120) false).map Grid.toRows)
private def box27686_26_gram1692_left : Option (Grid 12) := box27686_26_gram1692_leftRows.map Grid.ofRows
private theorem box27686_26_gram1692_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1692_run0 0 0 1 7 (-44578356807120) false = box27686_26_gram1692_left := by decide +kernel

private def box27686_26_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1692_run0 0 0 1 7 (-44578356807120) true).map Grid.toRows)
private def box27686_26_gram1692_right : Option (Grid 12) := box27686_26_gram1692_rightRows.map Grid.ofRows
private theorem box27686_26_gram1692_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1692_run0 0 0 1 7 (-44578356807120) true = box27686_26_gram1692_right := by decide +kernel

private def box27686_26_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1692_left.bind (run row27686Orientation.signs 32 0x98b69675867597838673984387a185a195418541762184a021a061a584938193a07380739753a65395439143635287a175a154a19571a471a371637153714371a2715271327197317031))).map Grid.toRows)
private def box27686_26_gram1693_run0 : Option (Grid 12) := box27686_26_gram1693_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1693_run0_eq : (box27686_26_gram1692_left.bind (run row27686Orientation.signs 32 0x98b69675867597838673984387a185a195418541762184a021a061a584938193a07380739753a65395439143635287a175a154a19571a471a371637153714371a2715271327197317031)) = box27686_26_gram1693_run0 := by decide +kernel

private def box27686_26_gram1693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1693_run0.bind (run row27686Orientation.signs 5 0x98b69675867597838673))).map Grid.toRows)
private def box27686_26_gram1693_run32 : Option (Grid 12) := box27686_26_gram1693_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1693_run32_eq : (box27686_26_gram1693_run0.bind (run row27686Orientation.signs 5 0x98b69675867597838673)) = box27686_26_gram1693_run32 := by decide +kernel

private theorem box27686_26_gram1693_run : box27686_26_gram1692_left.bind (run row27686Orientation.signs 37 0x98b69675867597838673984387a185a195418541762184a021a061a584938193a07380739753a65395439143635287a175a154a19571a471a371637153714371a2715271327197317031) = box27686_26_gram1693_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b69675867597838673984387a185a195418541762184a021a061a584938193a07380739753a65395439143635287a175a154a19571a471a371637153714371a2715271327197317031 box27686_26_gram1693_run0_eq (box27686_26_gram1693_run32_eq)

def box27686_26_gram1693 : Tree 12 := .close 37 0x98b69675867597838673984387a185a195418541762184a021a061a584938193a07380739753a65395439143635287a175a154a19571a471a371637153714371a2715271327197317031
private theorem box27686_26_gram1693_checked : box27686_26_gram1693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1692_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1693_run (by decide +kernel)

private def box27686_26_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1692_right.bind (run row27686Orientation.signs 32 0x86b996b8967586759783867385739753984387a153719541762184a021a043a787a381938173a073807376539143a072615287a175a154a1a471a37163714371a27152717031))).map Grid.toRows)
private def box27686_26_gram1694_run0 : Option (Grid 12) := box27686_26_gram1694_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1694_run0_eq : (box27686_26_gram1692_right.bind (run row27686Orientation.signs 32 0x86b996b8967586759783867385739753984387a153719541762184a021a043a787a381938173a073807376539143a072615287a175a154a1a471a37163714371a27152717031)) = box27686_26_gram1694_run0 := by decide +kernel

private def box27686_26_gram1694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1694_run0.bind (run row27686Orientation.signs 3 0x86b996b89675))).map Grid.toRows)
private def box27686_26_gram1694_run32 : Option (Grid 12) := box27686_26_gram1694_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1694_run32_eq : (box27686_26_gram1694_run0.bind (run row27686Orientation.signs 3 0x86b996b89675)) = box27686_26_gram1694_run32 := by decide +kernel

private theorem box27686_26_gram1694_run : box27686_26_gram1692_right.bind (run row27686Orientation.signs 35 0x86b996b8967586759783867385739753984387a153719541762184a021a043a787a381938173a073807376539143a072615287a175a154a1a471a37163714371a27152717031) = box27686_26_gram1694_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b8967586759783867385739753984387a153719541762184a021a043a787a381938173a073807376539143a072615287a175a154a1a471a37163714371a27152717031 box27686_26_gram1694_run0_eq (box27686_26_gram1694_run32_eq)

def box27686_26_gram1694 : Tree 12 := .close 35 0x86b996b8967586759783867385739753984387a153719541762184a021a043a787a381938173a073807376539143a072615287a175a154a1a471a37163714371a27152717031
private theorem box27686_26_gram1694_checked : box27686_26_gram1694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1692_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1694_run (by decide +kernel)

def box27686_26_gram1692 : Tree 12 := .split 19 0x637252a121a0984076536372537184a08173a07380737653637287a175a1a471a371a27121a0 1 7 (-44578356807120) box27686_26_gram1693 box27686_26_gram1694
private theorem box27686_26_gram1692_checked : box27686_26_gram1692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1691_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1692_run box27686_26_gram1692_left_eq box27686_26_gram1692_right_eq box27686_26_gram1693_checked box27686_26_gram1694_checked

private def box27686_26_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1691_right.bind (run row27686Orientation.signs 32 0x856252a186718261762186b996b896758675617586217621984061a597838573827380737653637287a185a19571a62184a021a061a597838573a271a62121a076536372615252a1a27121a0984052738173975376539143904363725371a2719541403184a021a0849043a732a7a073807387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_26_gram1695_run0 : Option (Grid 12) := box27686_26_gram1695_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1695_run0_eq : (box27686_26_gram1691_right.bind (run row27686Orientation.signs 32 0x856252a186718261762186b996b896758675617586217621984061a597838573827380737653637287a185a19571a62184a021a061a597838573a271a62121a076536372615252a1a27121a0984052738173975376539143904363725371a2719541403184a021a0849043a732a7a073807387a175a154a1a471a371a271)) = box27686_26_gram1695_run0 := by decide +kernel

private def box27686_26_gram1695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1695_run0.bind (run row27686Orientation.signs 31 0x856252a186718261762186b996b896758675617586217621984061a597838573827380737653637287a185a19571a62184a021a061a597838573a271a621))).map Grid.toRows)
private def box27686_26_gram1695_run32 : Option (Grid 12) := box27686_26_gram1695_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1695_run32_eq : (box27686_26_gram1695_run0.bind (run row27686Orientation.signs 31 0x856252a186718261762186b996b896758675617586217621984061a597838573827380737653637287a185a19571a62184a021a061a597838573a271a621)) = box27686_26_gram1695_run32 := by decide +kernel

private theorem box27686_26_gram1695_run : box27686_26_gram1691_right.bind (run row27686Orientation.signs 63 0x856252a186718261762186b996b896758675617586217621984061a597838573827380737653637287a185a19571a62184a021a061a597838573a271a62121a076536372615252a1a27121a0984052738173975376539143904363725371a2719541403184a021a0849043a732a7a073807387a175a154a1a471a371a271) = box27686_26_gram1695_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x856252a186718261762186b996b896758675617586217621984061a597838573827380737653637287a185a19571a62184a021a061a597838573a271a62121a076536372615252a1a27121a0984052738173975376539143904363725371a2719541403184a021a0849043a732a7a073807387a175a154a1a471a371a271 box27686_26_gram1695_run0_eq (box27686_26_gram1695_run32_eq)

def box27686_26_gram1695 : Tree 12 := .close 63 0x856252a186718261762186b996b896758675617586217621984061a597838573827380737653637287a185a19571a62184a021a061a597838573a271a62121a076536372615252a1a27121a0984052738173975376539143904363725371a2719541403184a021a0849043a732a7a073807387a175a154a1a471a371a271
private theorem box27686_26_gram1695_checked : box27686_26_gram1695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1691_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1695_run (by decide +kernel)

def box27686_26_gram1691 : Tree 12 := .split 15 0x21a0a27184a021a0a271403121a0327043a7a0739143a072a37143717031 1 10 (101251313512862) box27686_26_gram1692 box27686_26_gram1695
private theorem box27686_26_gram1691_checked : box27686_26_gram1691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1690_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1691_run box27686_26_gram1691_left_eq box27686_26_gram1691_right_eq box27686_26_gram1692_checked box27686_26_gram1695_checked

private def box27686_26_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1690_right.bind (run row27686Orientation.signs 24 0xa27121a09840a27184a021a0849081738073904387a1a27140313270213043a7a0739143a0726072a371437132717031))).map Grid.toRows)
private def box27686_26_gram1696_run0 : Option (Grid 12) := box27686_26_gram1696_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1696_run0_eq : (box27686_26_gram1690_right.bind (run row27686Orientation.signs 24 0xa27121a09840a27184a021a0849081738073904387a1a27140313270213043a7a0739143a0726072a371437132717031)) = box27686_26_gram1696_run0 := by decide +kernel

private theorem box27686_26_gram1696_run : box27686_26_gram1690_right.bind (run row27686Orientation.signs 24 0xa27121a09840a27184a021a0849081738073904387a1a27140313270213043a7a0739143a0726072a371437132717031) = box27686_26_gram1696_run0 :=
  box27686_26_gram1696_run0_eq

private def box27686_26_gram1696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1696_run0 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1696_left : Option (Grid 12) := box27686_26_gram1696_leftRows.map Grid.ofRows
private theorem box27686_26_gram1696_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1696_run0 0 0 1 10 (101251313512862) false = box27686_26_gram1696_left := by decide +kernel

private def box27686_26_gram1696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1696_run0 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1696_right : Option (Grid 12) := box27686_26_gram1696_rightRows.map Grid.ofRows
private theorem box27686_26_gram1696_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1696_run0 0 0 1 10 (101251313512862) true = box27686_26_gram1696_right := by decide +kernel

private def box27686_26_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1696_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b896758675617585a1957185418621762121a08490a940984061a59783827381738073975391439043769287a15371a27195414031a62184a092a021a08490a94043a7a675a98397838173a0738073615287a175a154a152a1a471a371a2715271a05121a0))).map Grid.toRows)
private def box27686_26_gram1697_run0 : Option (Grid 12) := box27686_26_gram1697_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1697_run0_eq : (box27686_26_gram1696_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b896758675617585a1957185418621762121a08490a940984061a59783827381738073975391439043769287a15371a27195414031a62184a092a021a08490a94043a7a675a98397838173a0738073615287a175a154a152a1a471a371a2715271a05121a0)) = box27686_26_gram1697_run0 := by decide +kernel

private def box27686_26_gram1697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1697_run0.bind (run row27686Orientation.signs 23 0x8621618086b960a996b896758675617585a1957185418621762121a08490a940984061a597838273817380739753))).map Grid.toRows)
private def box27686_26_gram1697_run32 : Option (Grid 12) := box27686_26_gram1697_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1697_run32_eq : (box27686_26_gram1697_run0.bind (run row27686Orientation.signs 23 0x8621618086b960a996b896758675617585a1957185418621762121a08490a940984061a597838273817380739753)) = box27686_26_gram1697_run32 := by decide +kernel

private theorem box27686_26_gram1697_run : box27686_26_gram1696_left.bind (run row27686Orientation.signs 55 0x8621618086b960a996b896758675617585a1957185418621762121a08490a940984061a59783827381738073975391439043769287a15371a27195414031a62184a092a021a08490a94043a7a675a98397838173a0738073615287a175a154a152a1a471a371a2715271a05121a0) = box27686_26_gram1697_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x8621618086b960a996b896758675617585a1957185418621762121a08490a940984061a59783827381738073975391439043769287a15371a27195414031a62184a092a021a08490a94043a7a675a98397838173a0738073615287a175a154a152a1a471a371a2715271a05121a0 box27686_26_gram1697_run0_eq (box27686_26_gram1697_run32_eq)

def box27686_26_gram1697 : Tree 12 := .close 55 0x8621618086b960a996b896758675617585a1957185418621762121a08490a940984061a59783827381738073975391439043769287a15371a27195414031a62184a092a021a08490a94043a7a675a98397838173a0738073615287a175a154a152a1a471a371a2715271a05121a0
private theorem box27686_26_gram1697_checked : box27686_26_gram1697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1696_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1697_run (by decide +kernel)

private def box27686_26_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1696_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675857395717621984096b861a59783a621862184a082a021a0849098408273807397537653914390436372615287a185a152a15371a271527195418541403184a021a043a732a7a07375a154a1a471a371a271a05121a0))).map Grid.toRows)
private def box27686_26_gram1698_run0 : Option (Grid 12) := box27686_26_gram1698_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1698_run0_eq : (box27686_26_gram1696_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675857395717621984096b861a59783a621862184a082a021a0849098408273807397537653914390436372615287a185a152a15371a271527195418541403184a021a043a732a7a07375a154a1a471a371a271a05121a0)) = box27686_26_gram1698_run0 := by decide +kernel

private def box27686_26_gram1698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1698_run0.bind (run row27686Orientation.signs 16 0x86b996b898b696758675857395717621984096b861a59783a621862184a082a0))).map Grid.toRows)
private def box27686_26_gram1698_run32 : Option (Grid 12) := box27686_26_gram1698_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1698_run32_eq : (box27686_26_gram1698_run0.bind (run row27686Orientation.signs 16 0x86b996b898b696758675857395717621984096b861a59783a621862184a082a0)) = box27686_26_gram1698_run32 := by decide +kernel

private theorem box27686_26_gram1698_run : box27686_26_gram1696_right.bind (run row27686Orientation.signs 48 0x86b996b898b696758675857395717621984096b861a59783a621862184a082a021a0849098408273807397537653914390436372615287a185a152a15371a271527195418541403184a021a043a732a7a07375a154a1a471a371a271a05121a0) = box27686_26_gram1698_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b696758675857395717621984096b861a59783a621862184a082a021a0849098408273807397537653914390436372615287a185a152a15371a271527195418541403184a021a043a732a7a07375a154a1a471a371a271a05121a0 box27686_26_gram1698_run0_eq (box27686_26_gram1698_run32_eq)

def box27686_26_gram1698 : Tree 12 := .close 48 0x86b996b898b696758675857395717621984096b861a59783a621862184a082a021a0849098408273807397537653914390436372615287a185a152a15371a271527195418541403184a021a043a732a7a07375a154a1a471a371a271a05121a0
private theorem box27686_26_gram1698_checked : box27686_26_gram1698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1696_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1698_run (by decide +kernel)

def box27686_26_gram1696 : Tree 12 := .split 24 0xa27121a09840a27184a021a0849081738073904387a1a27140313270213043a7a0739143a0726072a371437132717031 1 10 (101251313512862) box27686_26_gram1697 box27686_26_gram1698
private theorem box27686_26_gram1696_checked : box27686_26_gram1696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1690_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1696_run box27686_26_gram1696_left_eq box27686_26_gram1696_right_eq box27686_26_gram1697_checked box27686_26_gram1698_checked

def box27686_26_gram1690 : Tree 12 := .split 6 0xa2732173507375a1a471a371 3 7 (108545294314623) box27686_26_gram1691 box27686_26_gram1696
private theorem box27686_26_gram1690_checked : box27686_26_gram1690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1689_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1690_run box27686_26_gram1690_left_eq box27686_26_gram1690_right_eq box27686_26_gram1691_checked box27686_26_gram1696_checked

private def box27686_26_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1689_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_26_gram1699_run0 : Option (Grid 12) := box27686_26_gram1699_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1699_run0_eq : (box27686_26_gram1689_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_26_gram1699_run0 := by decide +kernel

private theorem box27686_26_gram1699_run : box27686_26_gram1689_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_26_gram1699_run0 :=
  box27686_26_gram1699_run0_eq

private def box27686_26_gram1699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1699_run0 0 0 3 7 (108545294314623) false).map Grid.toRows)
private def box27686_26_gram1699_left : Option (Grid 12) := box27686_26_gram1699_leftRows.map Grid.ofRows
private theorem box27686_26_gram1699_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1699_run0 0 0 3 7 (108545294314623) false = box27686_26_gram1699_left := by decide +kernel

private def box27686_26_gram1699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1699_run0 0 0 3 7 (108545294314623) true).map Grid.toRows)
private def box27686_26_gram1699_right : Option (Grid 12) := box27686_26_gram1699_rightRows.map Grid.ofRows
private theorem box27686_26_gram1699_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1699_run0 0 0 3 7 (108545294314623) true = box27686_26_gram1699_right := by decide +kernel

private def box27686_26_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1699_left.bind (run row27686Orientation.signs 10 0x765363723270213032a7a273a072a37153717031))).map Grid.toRows)
private def box27686_26_gram1700_run0 : Option (Grid 12) := box27686_26_gram1700_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1700_run0_eq : (box27686_26_gram1699_left.bind (run row27686Orientation.signs 10 0x765363723270213032a7a273a072a37153717031)) = box27686_26_gram1700_run0 := by decide +kernel

private theorem box27686_26_gram1700_run : box27686_26_gram1699_left.bind (run row27686Orientation.signs 10 0x765363723270213032a7a273a072a37153717031) = box27686_26_gram1700_run0 :=
  box27686_26_gram1700_run0_eq

private def box27686_26_gram1700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1700_run0 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1700_left : Option (Grid 12) := box27686_26_gram1700_leftRows.map Grid.ofRows
private theorem box27686_26_gram1700_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1700_run0 0 0 1 10 (101251313512862) false = box27686_26_gram1700_left := by decide +kernel

private def box27686_26_gram1700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1700_run0 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1700_right : Option (Grid 12) := box27686_26_gram1700_rightRows.map Grid.ofRows
private theorem box27686_26_gram1700_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1700_run0 0 0 1 10 (101251313512862) true = box27686_26_gram1700_right := by decide +kernel

private def box27686_26_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1700_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b696756175867176216175762121a061a59783a65376536352a2716372954121a07653914363725273765363725371983043a78273a07380737653637287a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1701_run0 : Option (Grid 12) := box27686_26_gram1701_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1701_run0_eq : (box27686_26_gram1700_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b696756175867176216175762121a061a59783a65376536352a2716372954121a07653914363725273765363725371983043a78273a07380737653637287a175a154a1a471a371)) = box27686_26_gram1701_run0 := by decide +kernel

private def box27686_26_gram1701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1701_run0.bind (run row27686Orientation.signs 12 0x60828072607276816081826186b996b898b6967561758671))).map Grid.toRows)
private def box27686_26_gram1701_run32 : Option (Grid 12) := box27686_26_gram1701_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1701_run32_eq : (box27686_26_gram1701_run0.bind (run row27686Orientation.signs 12 0x60828072607276816081826186b996b898b6967561758671)) = box27686_26_gram1701_run32 := by decide +kernel

private theorem box27686_26_gram1701_run : box27686_26_gram1700_left.bind (run row27686Orientation.signs 44 0x60828072607276816081826186b996b898b696756175867176216175762121a061a59783a65376536352a2716372954121a07653914363725273765363725371983043a78273a07380737653637287a175a154a1a471a371) = box27686_26_gram1701_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x60828072607276816081826186b996b898b696756175867176216175762121a061a59783a65376536352a2716372954121a07653914363725273765363725371983043a78273a07380737653637287a175a154a1a471a371 box27686_26_gram1701_run0_eq (box27686_26_gram1701_run32_eq)

def box27686_26_gram1701 : Tree 12 := .close 44 0x60828072607276816081826186b996b898b696756175867176216175762121a061a59783a65376536352a2716372954121a07653914363725273765363725371983043a78273a07380737653637287a175a154a1a471a371
private theorem box27686_26_gram1701_checked : box27686_26_gram1701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1700_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1701_run (by decide +kernel)

private def box27686_26_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1700_right.bind (run row27686Orientation.signs 29 0x86b996b898b69675867176216175762161a59753a6537653635295419830527380739143637252a15371213043a732a787a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1702_run0 : Option (Grid 12) := box27686_26_gram1702_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1702_run0_eq : (box27686_26_gram1700_right.bind (run row27686Orientation.signs 29 0x86b996b898b69675867176216175762161a59753a6537653635295419830527380739143637252a15371213043a732a787a175a154a1a471a371)) = box27686_26_gram1702_run0 := by decide +kernel

private theorem box27686_26_gram1702_run : box27686_26_gram1700_right.bind (run row27686Orientation.signs 29 0x86b996b898b69675867176216175762161a59753a6537653635295419830527380739143637252a15371213043a732a787a175a154a1a471a371) = box27686_26_gram1702_run0 :=
  box27686_26_gram1702_run0_eq

def box27686_26_gram1702 : Tree 12 := .close 29 0x86b996b898b69675867176216175762161a59753a6537653635295419830527380739143637252a15371213043a732a787a175a154a1a471a371
private theorem box27686_26_gram1702_checked : box27686_26_gram1702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1700_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1702_run (by decide +kernel)

def box27686_26_gram1700 : Tree 12 := .split 10 0x765363723270213032a7a273a072a37153717031 1 10 (101251313512862) box27686_26_gram1701 box27686_26_gram1702
private theorem box27686_26_gram1700_checked : box27686_26_gram1700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1699_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1700_run box27686_26_gram1700_left_eq box27686_26_gram1700_right_eq box27686_26_gram1701_checked box27686_26_gram1702_checked

private def box27686_26_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1699_right.bind (run row27686Orientation.signs 8 0x2130327032a75073a0726072a3717031))).map Grid.toRows)
private def box27686_26_gram1703_run0 : Option (Grid 12) := box27686_26_gram1703_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1703_run0_eq : (box27686_26_gram1699_right.bind (run row27686Orientation.signs 8 0x2130327032a75073a0726072a3717031)) = box27686_26_gram1703_run0 := by decide +kernel

private theorem box27686_26_gram1703_run : box27686_26_gram1699_right.bind (run row27686Orientation.signs 8 0x2130327032a75073a0726072a3717031) = box27686_26_gram1703_run0 :=
  box27686_26_gram1703_run0_eq

private def box27686_26_gram1703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1703_run0 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1703_left : Option (Grid 12) := box27686_26_gram1703_leftRows.map Grid.ofRows
private theorem box27686_26_gram1703_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1703_run0 0 0 1 10 (101251313512862) false = box27686_26_gram1703_left := by decide +kernel

private def box27686_26_gram1703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1703_run0 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1703_right : Option (Grid 12) := box27686_26_gram1703_rightRows.map Grid.ofRows
private theorem box27686_26_gram1703_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1703_run0 0 0 1 10 (101251313512862) true = box27686_26_gram1703_right := by decide +kernel

private def box27686_26_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1703_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586719571762196b886756175978386217621983061a5807376539143904387a185a1a6216320857382736152602152736152537143a75273817387a175a152a1a471a271))).map Grid.toRows)
private def box27686_26_gram1704_run0 : Option (Grid 12) := box27686_26_gram1704_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1704_run0_eq : (box27686_26_gram1703_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586719571762196b886756175978386217621983061a5807376539143904387a185a1a6216320857382736152602152736152537143a75273817387a175a152a1a471a271)) = box27686_26_gram1704_run0 := by decide +kernel

private def box27686_26_gram1704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1704_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675637586719571))).map Grid.toRows)
private def box27686_26_gram1704_run32 : Option (Grid 12) := box27686_26_gram1704_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1704_run32_eq : (box27686_26_gram1704_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675637586719571)) = box27686_26_gram1704_run32 := by decide +kernel

private theorem box27686_26_gram1704_run : box27686_26_gram1703_left.bind (run row27686Orientation.signs 40 0x63b996b8b39898b69675637586719571762196b886756175978386217621983061a5807376539143904387a185a1a6216320857382736152602152736152537143a75273817387a175a152a1a471a271) = box27686_26_gram1704_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b69675637586719571762196b886756175978386217621983061a5807376539143904387a185a1a6216320857382736152602152736152537143a75273817387a175a152a1a471a271 box27686_26_gram1704_run0_eq (box27686_26_gram1704_run32_eq)

def box27686_26_gram1704 : Tree 12 := .close 40 0x63b996b8b39898b69675637586719571762196b886756175978386217621983061a5807376539143904387a185a1a6216320857382736152602152736152537143a75273817387a175a152a1a471a271
private theorem box27686_26_gram1704_checked : box27686_26_gram1704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1703_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1704_run (by decide +kernel)

private def box27686_26_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1703_right.bind (run row27686Orientation.signs 32 0x409898b69675904386719741762186b996b8967586756175975395418621762184a021a78573827376539143615252a15371a27152714051849098302130632043a732a787a3a073807387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_26_gram1705_run0 : Option (Grid 12) := box27686_26_gram1705_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1705_run0_eq : (box27686_26_gram1703_right.bind (run row27686Orientation.signs 32 0x409898b69675904386719741762186b996b8967586756175975395418621762184a021a78573827376539143615252a15371a27152714051849098302130632043a732a787a3a073807387a175a154a150a1a471a371)) = box27686_26_gram1705_run0 := by decide +kernel

private def box27686_26_gram1705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1705_run0.bind (run row27686Orientation.signs 11 0x409898b69675904386719741762186b996b896758675))).map Grid.toRows)
private def box27686_26_gram1705_run32 : Option (Grid 12) := box27686_26_gram1705_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1705_run32_eq : (box27686_26_gram1705_run0.bind (run row27686Orientation.signs 11 0x409898b69675904386719741762186b996b896758675)) = box27686_26_gram1705_run32 := by decide +kernel

private theorem box27686_26_gram1705_run : box27686_26_gram1703_right.bind (run row27686Orientation.signs 43 0x409898b69675904386719741762186b996b8967586756175975395418621762184a021a78573827376539143615252a15371a27152714051849098302130632043a732a787a3a073807387a175a154a150a1a471a371) = box27686_26_gram1705_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409898b69675904386719741762186b996b8967586756175975395418621762184a021a78573827376539143615252a15371a27152714051849098302130632043a732a787a3a073807387a175a154a150a1a471a371 box27686_26_gram1705_run0_eq (box27686_26_gram1705_run32_eq)

def box27686_26_gram1705 : Tree 12 := .close 43 0x409898b69675904386719741762186b996b8967586756175975395418621762184a021a78573827376539143615252a15371a27152714051849098302130632043a732a787a3a073807387a175a154a150a1a471a371
private theorem box27686_26_gram1705_checked : box27686_26_gram1705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1703_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1705_run (by decide +kernel)

def box27686_26_gram1703 : Tree 12 := .split 8 0x2130327032a75073a0726072a3717031 1 10 (101251313512862) box27686_26_gram1704 box27686_26_gram1705
private theorem box27686_26_gram1703_checked : box27686_26_gram1703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1699_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1703_run box27686_26_gram1703_left_eq box27686_26_gram1703_right_eq box27686_26_gram1704_checked box27686_26_gram1705_checked

def box27686_26_gram1699 : Tree 12 := .split 1 0x75a1 3 7 (108545294314623) box27686_26_gram1700 box27686_26_gram1703
private theorem box27686_26_gram1699_checked : box27686_26_gram1699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1689_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1699_run box27686_26_gram1699_left_eq box27686_26_gram1699_right_eq box27686_26_gram1700_checked box27686_26_gram1703_checked

def box27686_26_gram1689 : Tree 12 := .split 0 0x0 1 7 (-38946335238856) box27686_26_gram1690 box27686_26_gram1699
private theorem box27686_26_gram1689_checked : box27686_26_gram1689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1688_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1689_run box27686_26_gram1689_left_eq box27686_26_gram1689_right_eq box27686_26_gram1690_checked box27686_26_gram1699_checked

private def box27686_26_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1688_right.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_26_gram1706_run0 : Option (Grid 12) := box27686_26_gram1706_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1706_run0_eq : (box27686_26_gram1688_right.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_26_gram1706_run0 := by decide +kernel

private theorem box27686_26_gram1706_run : box27686_26_gram1688_right.bind (run row27686Orientation.signs 1 0x54a1) = box27686_26_gram1706_run0 :=
  box27686_26_gram1706_run0_eq

private def box27686_26_gram1706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1706_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1706_left : Option (Grid 12) := box27686_26_gram1706_leftRows.map Grid.ofRows
private theorem box27686_26_gram1706_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1706_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram1706_left := by decide +kernel

private def box27686_26_gram1706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1706_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1706_right : Option (Grid 12) := box27686_26_gram1706_rightRows.map Grid.ofRows
private theorem box27686_26_gram1706_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1706_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram1706_right := by decide +kernel

private def box27686_26_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1706_left.bind (run row27686Orientation.signs 8 0x9871547187a3a27375a1a471a3719731))).map Grid.toRows)
private def box27686_26_gram1707_run0 : Option (Grid 12) := box27686_26_gram1707_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1707_run0_eq : (box27686_26_gram1706_left.bind (run row27686Orientation.signs 8 0x9871547187a3a27375a1a471a3719731)) = box27686_26_gram1707_run0 := by decide +kernel

private theorem box27686_26_gram1707_run : box27686_26_gram1706_left.bind (run row27686Orientation.signs 8 0x9871547187a3a27375a1a471a3719731) = box27686_26_gram1707_run0 :=
  box27686_26_gram1707_run0_eq

private def box27686_26_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1707_run0 0 0 3 7 (108545294314623) false).map Grid.toRows)
private def box27686_26_gram1707_left : Option (Grid 12) := box27686_26_gram1707_leftRows.map Grid.ofRows
private theorem box27686_26_gram1707_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1707_run0 0 0 3 7 (108545294314623) false = box27686_26_gram1707_left := by decide +kernel

private def box27686_26_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1707_run0 0 0 3 7 (108545294314623) true).map Grid.toRows)
private def box27686_26_gram1707_right : Option (Grid 12) := box27686_26_gram1707_rightRows.map Grid.ofRows
private theorem box27686_26_gram1707_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1707_run0 0 0 3 7 (108545294314623) true = box27686_26_gram1707_right := by decide +kernel

private def box27686_26_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1707_left.bind (run row27686Orientation.signs 20 0x765398406372a27184a02130849380734031327043a732a787a3a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram1708_run0 : Option (Grid 12) := box27686_26_gram1708_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1708_run0_eq : (box27686_26_gram1707_left.bind (run row27686Orientation.signs 20 0x765398406372a27184a02130849380734031327043a732a787a3a0739143a072a371537143717031)) = box27686_26_gram1708_run0 := by decide +kernel

private theorem box27686_26_gram1708_run : box27686_26_gram1707_left.bind (run row27686Orientation.signs 20 0x765398406372a27184a02130849380734031327043a732a787a3a0739143a072a371537143717031) = box27686_26_gram1708_run0 :=
  box27686_26_gram1708_run0_eq

private def box27686_26_gram1708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1708_run0 0 0 1 10 (112569624499098) false).map Grid.toRows)
private def box27686_26_gram1708_left : Option (Grid 12) := box27686_26_gram1708_leftRows.map Grid.ofRows
private theorem box27686_26_gram1708_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1708_run0 0 0 1 10 (112569624499098) false = box27686_26_gram1708_left := by decide +kernel

private def box27686_26_gram1708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1708_run0 0 0 1 10 (112569624499098) true).map Grid.toRows)
private def box27686_26_gram1708_right : Option (Grid 12) := box27686_26_gram1708_rightRows.map Grid.ofRows
private theorem box27686_26_gram1708_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1708_run0 0 0 1 10 (112569624499098) true = box27686_26_gram1708_right := by decide +kernel

private def box27686_26_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1708_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896758675617586217621984061a59571a62184a021a08493978385738273807376539843914390436372615252a15371a2719541403184a021a043a787a35273a073765375a154a1a471a371a27121a0))).map Grid.toRows)
private def box27686_26_gram1709_run0 : Option (Grid 12) := box27686_26_gram1709_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1709_run0_eq : (box27686_26_gram1708_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896758675617586217621984061a59571a62184a021a08493978385738273807376539843914390436372615252a15371a2719541403184a021a043a787a35273a073765375a154a1a471a371a27121a0)) = box27686_26_gram1709_run0 := by decide +kernel

private def box27686_26_gram1709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1709_run0.bind (run row27686Orientation.signs 15 0x6082607276816081826186b996b896758675617586217621984061a59571))).map Grid.toRows)
private def box27686_26_gram1709_run32 : Option (Grid 12) := box27686_26_gram1709_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1709_run32_eq : (box27686_26_gram1709_run0.bind (run row27686Orientation.signs 15 0x6082607276816081826186b996b896758675617586217621984061a59571)) = box27686_26_gram1709_run32 := by decide +kernel

private theorem box27686_26_gram1709_run : box27686_26_gram1708_left.bind (run row27686Orientation.signs 47 0x6082607276816081826186b996b896758675617586217621984061a59571a62184a021a08493978385738273807376539843914390436372615252a15371a2719541403184a021a043a787a35273a073765375a154a1a471a371a27121a0) = box27686_26_gram1709_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x6082607276816081826186b996b896758675617586217621984061a59571a62184a021a08493978385738273807376539843914390436372615252a15371a2719541403184a021a043a787a35273a073765375a154a1a471a371a27121a0 box27686_26_gram1709_run0_eq (box27686_26_gram1709_run32_eq)

def box27686_26_gram1709 : Tree 12 := .close 47 0x6082607276816081826186b996b896758675617586217621984061a59571a62184a021a08493978385738273807376539843914390436372615252a15371a2719541403184a021a043a787a35273a073765375a154a1a471a371a27121a0
private theorem box27686_26_gram1709_checked : box27686_26_gram1709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1708_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1709_run (by decide +kernel)

private def box27686_26_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1708_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b8967586756175957186217621984061a5849397838573827380739753a653765391439043635252a153719541403184a0213043a732a787a35273a073637275a154a1a371))).map Grid.toRows)
private def box27686_26_gram1710_run0 : Option (Grid 12) := box27686_26_gram1710_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1710_run0_eq : (box27686_26_gram1708_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b8967586756175957186217621984061a5849397838573827380739753a653765391439043635252a153719541403184a0213043a732a787a35273a073637275a154a1a371)) = box27686_26_gram1710_run0 := by decide +kernel

private def box27686_26_gram1710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1710_run0.bind (run row27686Orientation.signs 7 0x81628132826186b996b896758675))).map Grid.toRows)
private def box27686_26_gram1710_run32 : Option (Grid 12) := box27686_26_gram1710_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1710_run32_eq : (box27686_26_gram1710_run0.bind (run row27686Orientation.signs 7 0x81628132826186b996b896758675)) = box27686_26_gram1710_run32 := by decide +kernel

private theorem box27686_26_gram1710_run : box27686_26_gram1708_right.bind (run row27686Orientation.signs 39 0x81628132826186b996b8967586756175957186217621984061a5849397838573827380739753a653765391439043635252a153719541403184a0213043a732a787a35273a073637275a154a1a371) = box27686_26_gram1710_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x81628132826186b996b8967586756175957186217621984061a5849397838573827380739753a653765391439043635252a153719541403184a0213043a732a787a35273a073637275a154a1a371 box27686_26_gram1710_run0_eq (box27686_26_gram1710_run32_eq)

def box27686_26_gram1710 : Tree 12 := .close 39 0x81628132826186b996b8967586756175957186217621984061a5849397838573827380739753a653765391439043635252a153719541403184a0213043a732a787a35273a073637275a154a1a371
private theorem box27686_26_gram1710_checked : box27686_26_gram1710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1708_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1710_run (by decide +kernel)

def box27686_26_gram1708 : Tree 12 := .split 20 0x765398406372a27184a02130849380734031327043a732a787a3a0739143a072a371537143717031 1 10 (112569624499098) box27686_26_gram1709 box27686_26_gram1710
private theorem box27686_26_gram1708_checked : box27686_26_gram1708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1707_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1708_run box27686_26_gram1708_left_eq box27686_26_gram1708_right_eq box27686_26_gram1709_checked box27686_26_gram1710_checked

private def box27686_26_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1707_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762186b9967561756372762161a576a2a6219840615252a19571a271954184a021308493527380739143904354314031327043a732a787a3a073a072a371537197317031))).map Grid.toRows)
private def box27686_26_gram1711_run0 : Option (Grid 12) := box27686_26_gram1711_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1711_run0_eq : (box27686_26_gram1707_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762186b9967561756372762161a576a2a6219840615252a19571a271954184a021308493527380739143904354314031327043a732a787a3a073a072a371537197317031)) = box27686_26_gram1711_run0 := by decide +kernel

private def box27686_26_gram1711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1711_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b6967563758671762186b9))).map Grid.toRows)
private def box27686_26_gram1711_run32 : Option (Grid 12) := box27686_26_gram1711_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1711_run32_eq : (box27686_26_gram1711_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b6967563758671762186b9)) = box27686_26_gram1711_run32 := by decide +kernel

private theorem box27686_26_gram1711_run : box27686_26_gram1707_right.bind (run row27686Orientation.signs 41 0x63b996b8b39898b6967563758671762186b9967561756372762161a576a2a6219840615252a19571a271954184a021308493527380739143904354314031327043a732a787a3a073a072a371537197317031) = box27686_26_gram1711_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b6967563758671762186b9967561756372762161a576a2a6219840615252a19571a271954184a021308493527380739143904354314031327043a732a787a3a073a072a371537197317031 box27686_26_gram1711_run0_eq (box27686_26_gram1711_run32_eq)

def box27686_26_gram1711 : Tree 12 := .close 41 0x63b996b8b39898b6967563758671762186b9967561756372762161a576a2a6219840615252a19571a271954184a021308493527380739143904354314031327043a732a787a3a073a072a371537197317031
private theorem box27686_26_gram1711_checked : box27686_26_gram1711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1707_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1711_run (by decide +kernel)

def box27686_26_gram1707 : Tree 12 := .split 8 0x9871547187a3a27375a1a471a3719731 3 7 (108545294314623) box27686_26_gram1708 box27686_26_gram1711
private theorem box27686_26_gram1707_checked : box27686_26_gram1707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1706_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1707_run box27686_26_gram1707_left_eq box27686_26_gram1707_right_eq box27686_26_gram1708_checked box27686_26_gram1711_checked

private def box27686_26_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1706_right.bind (run row27686Orientation.signs 15 0x21a7a27140512130327032a7a273507375a1a47184715471a37197317031))).map Grid.toRows)
private def box27686_26_gram1712_run0 : Option (Grid 12) := box27686_26_gram1712_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1712_run0_eq : (box27686_26_gram1706_right.bind (run row27686Orientation.signs 15 0x21a7a27140512130327032a7a273507375a1a47184715471a37197317031)) = box27686_26_gram1712_run0 := by decide +kernel

private theorem box27686_26_gram1712_run : box27686_26_gram1706_right.bind (run row27686Orientation.signs 15 0x21a7a27140512130327032a7a273507375a1a47184715471a37197317031) = box27686_26_gram1712_run0 :=
  box27686_26_gram1712_run0_eq

private def box27686_26_gram1712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1712_run0 0 0 3 7 (108545294314623) false).map Grid.toRows)
private def box27686_26_gram1712_left : Option (Grid 12) := box27686_26_gram1712_leftRows.map Grid.ofRows
private theorem box27686_26_gram1712_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1712_run0 0 0 3 7 (108545294314623) false = box27686_26_gram1712_left := by decide +kernel

private def box27686_26_gram1712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1712_run0 0 0 3 7 (108545294314623) true).map Grid.toRows)
private def box27686_26_gram1712_right : Option (Grid 12) := box27686_26_gram1712_rightRows.map Grid.ofRows
private theorem box27686_26_gram1712_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1712_run0 0 0 3 7 (108545294314623) true = box27686_26_gram1712_right := by decide +kernel

private def box27686_26_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1712_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984021a76175762184a097537692615252a1a27140519541923192a0a9409740213021a752738073914350a1a2713270213043a732a787a3a073a072a37153717031))).map Grid.toRows)
private def box27686_26_gram1713_run0 : Option (Grid 12) := box27686_26_gram1713_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1713_run0_eq : (box27686_26_gram1712_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984021a76175762184a097537692615252a1a27140519541923192a0a9409740213021a752738073914350a1a2713270213043a732a787a3a073a072a37153717031)) = box27686_26_gram1713_run0 := by decide +kernel

private def box27686_26_gram1713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1713_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675867176219840))).map Grid.toRows)
private def box27686_26_gram1713_run32 : Option (Grid 12) := box27686_26_gram1713_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1713_run32_eq : (box27686_26_gram1713_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675867176219840)) = box27686_26_gram1713_run32 := by decide +kernel

private theorem box27686_26_gram1713_run : box27686_26_gram1712_left.bind (run row27686Orientation.signs 39 0x86b996b898b6967586717621984021a76175762184a097537692615252a1a27140519541923192a0a9409740213021a752738073914350a1a2713270213043a732a787a3a073a072a37153717031) = box27686_26_gram1713_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b6967586717621984021a76175762184a097537692615252a1a27140519541923192a0a9409740213021a752738073914350a1a2713270213043a732a787a3a073a072a37153717031 box27686_26_gram1713_run0_eq (box27686_26_gram1713_run32_eq)

def box27686_26_gram1713 : Tree 12 := .close 39 0x86b996b898b6967586717621984021a76175762184a097537692615252a1a27140519541923192a0a9409740213021a752738073914350a1a2713270213043a732a787a3a073a072a37153717031
private theorem box27686_26_gram1713_checked : box27686_26_gram1713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1712_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1713_run (by decide +kernel)

private def box27686_26_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1712_right.bind (run row27686Orientation.signs 32 0x96b898b6967598a3a37286717621a321a94098402130321021a7617587a3a372a2714051974195419731762184a02130321021a7807391437692615252a150a1a2715271923192a0a940213043a732a787a3a073a072a3717031))).map Grid.toRows)
private def box27686_26_gram1714_run0 : Option (Grid 12) := box27686_26_gram1714_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1714_run0_eq : (box27686_26_gram1712_right.bind (run row27686Orientation.signs 32 0x96b898b6967598a3a37286717621a321a94098402130321021a7617587a3a372a2714051974195419731762184a02130321021a7807391437692615252a150a1a2715271923192a0a940213043a732a787a3a073a072a3717031)) = box27686_26_gram1714_run0 := by decide +kernel

private def box27686_26_gram1714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1714_run0.bind (run row27686Orientation.signs 13 0x96b898b6967598a3a37286717621a321a94098402130321021a7))).map Grid.toRows)
private def box27686_26_gram1714_run32 : Option (Grid 12) := box27686_26_gram1714_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1714_run32_eq : (box27686_26_gram1714_run0.bind (run row27686Orientation.signs 13 0x96b898b6967598a3a37286717621a321a94098402130321021a7)) = box27686_26_gram1714_run32 := by decide +kernel

private theorem box27686_26_gram1714_run : box27686_26_gram1712_right.bind (run row27686Orientation.signs 45 0x96b898b6967598a3a37286717621a321a94098402130321021a7617587a3a372a2714051974195419731762184a02130321021a7807391437692615252a150a1a2715271923192a0a940213043a732a787a3a073a072a3717031) = box27686_26_gram1714_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x96b898b6967598a3a37286717621a321a94098402130321021a7617587a3a372a2714051974195419731762184a02130321021a7807391437692615252a150a1a2715271923192a0a940213043a732a787a3a073a072a3717031 box27686_26_gram1714_run0_eq (box27686_26_gram1714_run32_eq)

def box27686_26_gram1714 : Tree 12 := .close 45 0x96b898b6967598a3a37286717621a321a94098402130321021a7617587a3a372a2714051974195419731762184a02130321021a7807391437692615252a150a1a2715271923192a0a940213043a732a787a3a073a072a3717031
private theorem box27686_26_gram1714_checked : box27686_26_gram1714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1712_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1714_run (by decide +kernel)

def box27686_26_gram1712 : Tree 12 := .split 15 0x21a7a27140512130327032a7a273507375a1a47184715471a37197317031 3 7 (108545294314623) box27686_26_gram1713 box27686_26_gram1714
private theorem box27686_26_gram1712_checked : box27686_26_gram1712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1706_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1712_run box27686_26_gram1712_left_eq box27686_26_gram1712_right_eq box27686_26_gram1713_checked box27686_26_gram1714_checked

def box27686_26_gram1706 : Tree 12 := .split 1 0x54a1 1 7 (-38946335238856) box27686_26_gram1707 box27686_26_gram1712
private theorem box27686_26_gram1706_checked : box27686_26_gram1706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1688_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1706_run box27686_26_gram1706_left_eq box27686_26_gram1706_right_eq box27686_26_gram1707_checked box27686_26_gram1712_checked

def box27686_26_gram1688 : Tree 12 := .split 3 0x923032707031 1 10 (106910469005980) box27686_26_gram1689 box27686_26_gram1706
theorem box27686_26_gram1688_checked : box27686_26_gram1688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1650_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1688_run box27686_26_gram1688_left_eq box27686_26_gram1688_right_eq box27686_26_gram1689_checked box27686_26_gram1706_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
