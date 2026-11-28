module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1706_right.bind (run row27686Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box27686_23_gram1720_run0 : Option (Grid 12) := box27686_23_gram1720_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1720_run0_eq : (box27686_23_gram1706_right.bind (run row27686Orientation.signs 1 0x43a7)) = box27686_23_gram1720_run0 := by decide +kernel

private theorem box27686_23_gram1720_run : box27686_23_gram1706_right.bind (run row27686Orientation.signs 1 0x43a7) = box27686_23_gram1720_run0 :=
  box27686_23_gram1720_run0_eq

private def box27686_23_gram1720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1720_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1720_left : Option (Grid 12) := box27686_23_gram1720_leftRows.map Grid.ofRows
private theorem box27686_23_gram1720_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1720_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1720_left := by decide +kernel

private def box27686_23_gram1720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1720_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1720_right : Option (Grid 12) := box27686_23_gram1720_rightRows.map Grid.ofRows
private theorem box27686_23_gram1720_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1720_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1720_right := by decide +kernel

private def box27686_23_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1720_left.bind (run row27686Orientation.signs 3 0x637232707031))).map Grid.toRows)
private def box27686_23_gram1721_run0 : Option (Grid 12) := box27686_23_gram1721_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1721_run0_eq : (box27686_23_gram1720_left.bind (run row27686Orientation.signs 3 0x637232707031)) = box27686_23_gram1721_run0 := by decide +kernel

private theorem box27686_23_gram1721_run : box27686_23_gram1720_left.bind (run row27686Orientation.signs 3 0x637232707031) = box27686_23_gram1721_run0 :=
  box27686_23_gram1721_run0_eq

private def box27686_23_gram1721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1721_run0 0 0 1 10 (150421642104829) false).map Grid.toRows)
private def box27686_23_gram1721_left : Option (Grid 12) := box27686_23_gram1721_leftRows.map Grid.ofRows
private theorem box27686_23_gram1721_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1721_run0 0 0 1 10 (150421642104829) false = box27686_23_gram1721_left := by decide +kernel

private def box27686_23_gram1721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1721_run0 0 0 1 10 (150421642104829) true).map Grid.toRows)
private def box27686_23_gram1721_right : Option (Grid 12) := box27686_23_gram1721_rightRows.map Grid.ofRows
private theorem box27686_23_gram1721_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1721_run0 0 0 1 10 (150421642104829) true = box27686_23_gram1721_right := by decide +kernel

private def box27686_23_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1721_left.bind (run row27686Orientation.signs 4 0x87a175a182a1a471))).map Grid.toRows)
private def box27686_23_gram1722_run0 : Option (Grid 12) := box27686_23_gram1722_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1722_run0_eq : (box27686_23_gram1721_left.bind (run row27686Orientation.signs 4 0x87a175a182a1a471)) = box27686_23_gram1722_run0 := by decide +kernel

private theorem box27686_23_gram1722_run : box27686_23_gram1721_left.bind (run row27686Orientation.signs 4 0x87a175a182a1a471) = box27686_23_gram1722_run0 :=
  box27686_23_gram1722_run0_eq

private def box27686_23_gram1722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1722_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1722_left : Option (Grid 12) := box27686_23_gram1722_leftRows.map Grid.ofRows
private theorem box27686_23_gram1722_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1722_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1722_left := by decide +kernel

private def box27686_23_gram1722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1722_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1722_right : Option (Grid 12) := box27686_23_gram1722_rightRows.map Grid.ofRows
private theorem box27686_23_gram1722_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1722_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1722_right := by decide +kernel

private def box27686_23_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1722_left.bind (run row27686Orientation.signs 32 0x976196b898b6862186b998b661a596718261a621862186b961a59671a621762161a5a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a37153717031))).map Grid.toRows)
private def box27686_23_gram1723_run0 : Option (Grid 12) := box27686_23_gram1723_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1723_run0_eq : (box27686_23_gram1722_left.bind (run row27686Orientation.signs 32 0x976196b898b6862186b998b661a596718261a621862186b961a59671a621762161a5a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a37153717031)) = box27686_23_gram1723_run0 := by decide +kernel

private def box27686_23_gram1723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1723_run0.bind (run row27686Orientation.signs 8 0x976196b898b6862186b998b661a59671))).map Grid.toRows)
private def box27686_23_gram1723_run32 : Option (Grid 12) := box27686_23_gram1723_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1723_run32_eq : (box27686_23_gram1723_run0.bind (run row27686Orientation.signs 8 0x976196b898b6862186b998b661a59671)) = box27686_23_gram1723_run32 := by decide +kernel

private theorem box27686_23_gram1723_run : box27686_23_gram1722_left.bind (run row27686Orientation.signs 40 0x976196b898b6862186b998b661a596718261a621862186b961a59671a621762161a5a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a37153717031) = box27686_23_gram1723_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x976196b898b6862186b998b661a596718261a621862186b961a59671a621762161a5a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a37153717031 box27686_23_gram1723_run0_eq (box27686_23_gram1723_run32_eq)

def box27686_23_gram1723 : Tree 12 := .close 40 0x976196b898b6862186b998b661a596718261a621862186b961a59671a621762161a5a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a37153717031
private theorem box27686_23_gram1723_checked : box27686_23_gram1723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1722_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1723_run (by decide +kernel)

private def box27686_23_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1722_right.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a621862186b998b661a596718261a62186217621984086b984a761a587a19671a621762161a581939731a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a371537197317031))).map Grid.toRows)
private def box27686_23_gram1724_run0 : Option (Grid 12) := box27686_23_gram1724_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1724_run0_eq : (box27686_23_gram1722_right.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a621862186b998b661a596718261a62186217621984086b984a761a587a19671a621762161a581939731a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a371537197317031)) = box27686_23_gram1724_run0 := by decide +kernel

private def box27686_23_gram1724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1724_run0.bind (run row27686Orientation.signs 17 0x976196b898b661a59671a621862186b998b661a596718261a62186217621984086b9))).map Grid.toRows)
private def box27686_23_gram1724_run32 : Option (Grid 12) := box27686_23_gram1724_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1724_run32_eq : (box27686_23_gram1724_run0.bind (run row27686Orientation.signs 17 0x976196b898b661a59671a621862186b998b661a596718261a62186217621984086b9)) = box27686_23_gram1724_run32 := by decide +kernel

private theorem box27686_23_gram1724_run : box27686_23_gram1722_right.bind (run row27686Orientation.signs 49 0x976196b898b661a59671a621862186b998b661a596718261a62186217621984086b984a761a587a19671a621762161a581939731a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a371537197317031) = box27686_23_gram1724_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x976196b898b661a59671a621862186b998b661a596718261a62186217621984086b984a761a587a19671a621762161a581939731a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a371537197317031 box27686_23_gram1724_run0_eq (box27686_23_gram1724_run32_eq)

def box27686_23_gram1724 : Tree 12 := .close 49 0x976196b898b661a59671a621862186b998b661a596718261a62186217621984086b984a761a587a19671a621762161a581939731a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a371537197317031
private theorem box27686_23_gram1724_checked : box27686_23_gram1724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1722_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1724_run (by decide +kernel)

def box27686_23_gram1722 : Tree 12 := .split 4 0x87a175a182a1a471 3 7 (60268909748020) box27686_23_gram1723 box27686_23_gram1724
private theorem box27686_23_gram1722_checked : box27686_23_gram1722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1721_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1722_run box27686_23_gram1722_left_eq box27686_23_gram1722_right_eq box27686_23_gram1723_checked box27686_23_gram1724_checked

private def box27686_23_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1721_right.bind (run row27686Orientation.signs 7 0xa05152735073537187a175a1a471))).map Grid.toRows)
private def box27686_23_gram1725_run0 : Option (Grid 12) := box27686_23_gram1725_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1725_run0_eq : (box27686_23_gram1721_right.bind (run row27686Orientation.signs 7 0xa05152735073537187a175a1a471)) = box27686_23_gram1725_run0 := by decide +kernel

private theorem box27686_23_gram1725_run : box27686_23_gram1721_right.bind (run row27686Orientation.signs 7 0xa05152735073537187a175a1a471) = box27686_23_gram1725_run0 :=
  box27686_23_gram1725_run0_eq

private def box27686_23_gram1725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1725_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1725_left : Option (Grid 12) := box27686_23_gram1725_leftRows.map Grid.ofRows
private theorem box27686_23_gram1725_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1725_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1725_left := by decide +kernel

private def box27686_23_gram1725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1725_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1725_right : Option (Grid 12) := box27686_23_gram1725_rightRows.map Grid.ofRows
private theorem box27686_23_gram1725_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1725_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1725_right := by decide +kernel

private def box27686_23_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1725_left.bind (run row27686Orientation.signs 32 0x98b698738732967182618621762186b996b898b661a5827321739671a6218621762132a086b921a761a59675a2738273217382a1967195719731a621762132a098409740914021a761a5a27321738073914390434031a62132a084a743a721a761a587a3a2732173a6537653a0726352a3715371973170313270))).map Grid.toRows)
private def box27686_23_gram1726_run0 : Option (Grid 12) := box27686_23_gram1726_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1726_run0_eq : (box27686_23_gram1725_left.bind (run row27686Orientation.signs 32 0x98b698738732967182618621762186b996b898b661a5827321739671a6218621762132a086b921a761a59675a2738273217382a1967195719731a621762132a098409740914021a761a5a27321738073914390434031a62132a084a743a721a761a587a3a2732173a6537653a0726352a3715371973170313270)) = box27686_23_gram1726_run0 := by decide +kernel

private def box27686_23_gram1726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1726_run0.bind (run row27686Orientation.signs 29 0x98b698738732967182618621762186b996b898b661a5827321739671a6218621762132a086b921a761a59675a2738273217382a1967195719731))).map Grid.toRows)
private def box27686_23_gram1726_run32 : Option (Grid 12) := box27686_23_gram1726_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1726_run32_eq : (box27686_23_gram1726_run0.bind (run row27686Orientation.signs 29 0x98b698738732967182618621762186b996b898b661a5827321739671a6218621762132a086b921a761a59675a2738273217382a1967195719731)) = box27686_23_gram1726_run32 := by decide +kernel

private theorem box27686_23_gram1726_run : box27686_23_gram1725_left.bind (run row27686Orientation.signs 61 0x98b698738732967182618621762186b996b898b661a5827321739671a6218621762132a086b921a761a59675a2738273217382a1967195719731a621762132a098409740914021a761a5a27321738073914390434031a62132a084a743a721a761a587a3a2732173a6537653a0726352a3715371973170313270) = box27686_23_gram1726_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x98b698738732967182618621762186b996b898b661a5827321739671a6218621762132a086b921a761a59675a2738273217382a1967195719731a621762132a098409740914021a761a5a27321738073914390434031a62132a084a743a721a761a587a3a2732173a6537653a0726352a3715371973170313270 box27686_23_gram1726_run0_eq (box27686_23_gram1726_run32_eq)

def box27686_23_gram1726 : Tree 12 := .close 61 0x98b698738732967182618621762186b996b898b661a5827321739671a6218621762132a086b921a761a59675a2738273217382a1967195719731a621762132a098409740914021a761a5a27321738073914390434031a62132a084a743a721a761a587a3a2732173a6537653a0726352a3715371973170313270
private theorem box27686_23_gram1726_checked : box27686_23_gram1726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1725_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1726_run (by decide +kernel)

private def box27686_23_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1725_right.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b921a796756175a27382739671957176219840974061a521738073914390434031a621327084a743a732a721a761a587a3a2732173a6537653a0726352a3715371973170313270))).map Grid.toRows)
private def box27686_23_gram1727_run0 : Option (Grid 12) := box27686_23_gram1727_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1727_run0_eq : (box27686_23_gram1725_right.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b921a796756175a27382739671957176219840974061a521738073914390434031a621327084a743a732a721a761a587a3a2732173a6537653a0726352a3715371973170313270)) = box27686_23_gram1727_run0 := by decide +kernel

private def box27686_23_gram1727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1727_run0.bind (run row27686Orientation.signs 22 0x976196b898b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b921a796756175))).map Grid.toRows)
private def box27686_23_gram1727_run32 : Option (Grid 12) := box27686_23_gram1727_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1727_run32_eq : (box27686_23_gram1727_run0.bind (run row27686Orientation.signs 22 0x976196b898b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b921a796756175)) = box27686_23_gram1727_run32 := by decide +kernel

private theorem box27686_23_gram1727_run : box27686_23_gram1725_right.bind (run row27686Orientation.signs 54 0x976196b898b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b921a796756175a27382739671957176219840974061a521738073914390434031a621327084a743a732a721a761a587a3a2732173a6537653a0726352a3715371973170313270) = box27686_23_gram1727_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x976196b898b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b921a796756175a27382739671957176219840974061a521738073914390434031a621327084a743a732a721a761a587a3a2732173a6537653a0726352a3715371973170313270 box27686_23_gram1727_run0_eq (box27686_23_gram1727_run32_eq)

def box27686_23_gram1727 : Tree 12 := .close 54 0x976196b898b661a59671a6218621762186b998b661a5827321739671a6218621762132a086b921a796756175a27382739671957176219840974061a521738073914390434031a621327084a743a732a721a761a587a3a2732173a6537653a0726352a3715371973170313270
private theorem box27686_23_gram1727_checked : box27686_23_gram1727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1725_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1727_run (by decide +kernel)

def box27686_23_gram1725 : Tree 12 := .split 7 0xa05152735073537187a175a1a471 3 7 (60268909748020) box27686_23_gram1726 box27686_23_gram1727
private theorem box27686_23_gram1725_checked : box27686_23_gram1725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1721_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1725_run box27686_23_gram1725_left_eq box27686_23_gram1725_right_eq box27686_23_gram1726_checked box27686_23_gram1727_checked

def box27686_23_gram1721 : Tree 12 := .split 3 0x637232707031 1 10 (150421642104829) box27686_23_gram1722 box27686_23_gram1725
private theorem box27686_23_gram1721_checked : box27686_23_gram1721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1720_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1721_run box27686_23_gram1721_left_eq box27686_23_gram1721_right_eq box27686_23_gram1722_checked box27686_23_gram1725_checked

private def box27686_23_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1720_right.bind (run row27686Orientation.signs 14 0xa27332a0a27321736372537140313270a073a07275a1a37143717031))).map Grid.toRows)
private def box27686_23_gram1728_run0 : Option (Grid 12) := box27686_23_gram1728_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1728_run0_eq : (box27686_23_gram1720_right.bind (run row27686Orientation.signs 14 0xa27332a0a27321736372537140313270a073a07275a1a37143717031)) = box27686_23_gram1728_run0 := by decide +kernel

private theorem box27686_23_gram1728_run : box27686_23_gram1720_right.bind (run row27686Orientation.signs 14 0xa27332a0a27321736372537140313270a073a07275a1a37143717031) = box27686_23_gram1728_run0 :=
  box27686_23_gram1728_run0_eq

private def box27686_23_gram1728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1728_run0 0 0 1 10 (150421642104829) false).map Grid.toRows)
private def box27686_23_gram1728_left : Option (Grid 12) := box27686_23_gram1728_leftRows.map Grid.ofRows
private theorem box27686_23_gram1728_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1728_run0 0 0 1 10 (150421642104829) false = box27686_23_gram1728_left := by decide +kernel

private def box27686_23_gram1728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1728_run0 0 0 1 10 (150421642104829) true).map Grid.toRows)
private def box27686_23_gram1728_right : Option (Grid 12) := box27686_23_gram1728_rightRows.map Grid.ofRows
private theorem box27686_23_gram1728_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1728_run0 0 0 1 10 (150421642104829) true = box27686_23_gram1728_right := by decide +kernel

private def box27686_23_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1728_left.bind (run row27686Orientation.signs 24 0x217332a06175a273762132a061a5217376536352a0515031a62132a061a552735073a65363525371527387a175a1a471))).map Grid.toRows)
private def box27686_23_gram1729_run0 : Option (Grid 12) := box27686_23_gram1729_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1729_run0_eq : (box27686_23_gram1728_left.bind (run row27686Orientation.signs 24 0x217332a06175a273762132a061a5217376536352a0515031a62132a061a552735073a65363525371527387a175a1a471)) = box27686_23_gram1729_run0 := by decide +kernel

private theorem box27686_23_gram1729_run : box27686_23_gram1728_left.bind (run row27686Orientation.signs 24 0x217332a06175a273762132a061a5217376536352a0515031a62132a061a552735073a65363525371527387a175a1a471) = box27686_23_gram1729_run0 :=
  box27686_23_gram1729_run0_eq

private def box27686_23_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1729_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1729_left : Option (Grid 12) := box27686_23_gram1729_leftRows.map Grid.ofRows
private theorem box27686_23_gram1729_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1729_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1729_left := by decide +kernel

private def box27686_23_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1729_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1729_right : Option (Grid 12) := box27686_23_gram1729_rightRows.map Grid.ofRows
private theorem box27686_23_gram1729_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1729_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1729_right := by decide +kernel

private def box27686_23_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1729_left.bind (run row27686Orientation.signs 32 0xa165a6736173a38276326371826186b963b996b8b39898b6862186b998b661a58273217396718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217382a196719731a6218621762132a09840914061a5a2738273217380739143904382a1a051705150314031a62132a084a743a7617587a3a2732173a072a3715371437170317621))).map Grid.toRows)
private def box27686_23_gram1730_run0 : Option (Grid 12) := box27686_23_gram1730_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1730_run0_eq : (box27686_23_gram1729_left.bind (run row27686Orientation.signs 32 0xa165a6736173a38276326371826186b963b996b8b39898b6862186b998b661a58273217396718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217382a196719731a6218621762132a09840914061a5a2738273217380739143904382a1a051705150314031a62132a084a743a7617587a3a2732173a072a3715371437170317621)) = box27686_23_gram1730_run0 := by decide +kernel

private def box27686_23_gram1730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1730_run0.bind (run row27686Orientation.signs 32 0xa165a6736173a38276326371826186b963b996b8b39898b6862186b998b661a58273217396718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217382a196719731))).map Grid.toRows)
private def box27686_23_gram1730_run32 : Option (Grid 12) := box27686_23_gram1730_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1730_run32_eq : (box27686_23_gram1730_run0.bind (run row27686Orientation.signs 32 0xa165a6736173a38276326371826186b963b996b8b39898b6862186b998b661a58273217396718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217382a196719731)) = box27686_23_gram1730_run32 := by decide +kernel

private def box27686_23_gram1730_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1730_run32.bind (run row27686Orientation.signs 12 0xa165a6736173a38276326371826186b963b996b8b39898b6))).map Grid.toRows)
private def box27686_23_gram1730_run64 : Option (Grid 12) := box27686_23_gram1730_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1730_run64_eq : (box27686_23_gram1730_run32.bind (run row27686Orientation.signs 12 0xa165a6736173a38276326371826186b963b996b8b39898b6)) = box27686_23_gram1730_run64 := by decide +kernel

private theorem box27686_23_gram1730_run : box27686_23_gram1729_left.bind (run row27686Orientation.signs 76 0xa165a6736173a38276326371826186b963b996b8b39898b6862186b998b661a58273217396718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217382a196719731a6218621762132a09840914061a5a2738273217380739143904382a1a051705150314031a62132a084a743a7617587a3a2732173a072a3715371437170317621) = box27686_23_gram1730_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xa165a6736173a38276326371826186b963b996b8b39898b6862186b998b661a58273217396718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217382a196719731a6218621762132a09840914061a5a2738273217380739143904382a1a051705150314031a62132a084a743a7617587a3a2732173a072a3715371437170317621 box27686_23_gram1730_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xa165a6736173a38276326371826186b963b996b8b39898b6862186b998b661a58273217396718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217382a196719731 box27686_23_gram1730_run32_eq (box27686_23_gram1730_run64_eq))

def box27686_23_gram1730 : Tree 12 := .close 76 0xa165a6736173a38276326371826186b963b996b8b39898b6862186b998b661a58273217396718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217382a196719731a6218621762132a09840914061a5a2738273217380739143904382a1a051705150314031a62132a084a743a7617587a3a2732173a072a3715371437170317621
private theorem box27686_23_gram1730_checked : box27686_23_gram1730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1729_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1730_run (by decide +kernel)

private def box27686_23_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1729_right.bind (run row27686Orientation.signs 32 0x76919761763163b996b8b39898b697a3a983a382763263718261984086b963b996b8b39884a798b680a2873296718261862186b998b661a596718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217396719731a6218621762132a0a94098406175a2738273217380739143904382a1a05150314031762132a084a743a7617587a3a2732173a073a072a371537170317621))).map Grid.toRows)
private def box27686_23_gram1731_run0 : Option (Grid 12) := box27686_23_gram1731_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1731_run0_eq : (box27686_23_gram1729_right.bind (run row27686Orientation.signs 32 0x76919761763163b996b8b39898b697a3a983a382763263718261984086b963b996b8b39884a798b680a2873296718261862186b998b661a596718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217396719731a6218621762132a0a94098406175a2738273217380739143904382a1a05150314031762132a084a743a7617587a3a2732173a073a072a371537170317621)) = box27686_23_gram1731_run0 := by decide +kernel

private def box27686_23_gram1731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1731_run0.bind (run row27686Orientation.signs 32 0x76919761763163b996b8b39898b697a3a983a382763263718261984086b963b996b8b39884a798b680a2873296718261862186b998b661a596718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a273827321739671))).map Grid.toRows)
private def box27686_23_gram1731_run32 : Option (Grid 12) := box27686_23_gram1731_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1731_run32_eq : (box27686_23_gram1731_run0.bind (run row27686Orientation.signs 32 0x76919761763163b996b8b39898b697a3a983a382763263718261984086b963b996b8b39884a798b680a2873296718261862186b998b661a596718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a273827321739671)) = box27686_23_gram1731_run32 := by decide +kernel

private def box27686_23_gram1731_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1731_run32.bind (run row27686Orientation.signs 20 0x76919761763163b996b8b39898b697a3a983a382763263718261984086b963b996b8b39884a798b6))).map Grid.toRows)
private def box27686_23_gram1731_run64 : Option (Grid 12) := box27686_23_gram1731_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1731_run64_eq : (box27686_23_gram1731_run32.bind (run row27686Orientation.signs 20 0x76919761763163b996b8b39898b697a3a983a382763263718261984086b963b996b8b39884a798b6)) = box27686_23_gram1731_run64 := by decide +kernel

private theorem box27686_23_gram1731_run : box27686_23_gram1729_right.bind (run row27686Orientation.signs 84 0x76919761763163b996b8b39898b697a3a983a382763263718261984086b963b996b8b39884a798b680a2873296718261862186b998b661a596718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217396719731a6218621762132a0a94098406175a2738273217380739143904382a1a05150314031762132a084a743a7617587a3a2732173a073a072a371537170317621) = box27686_23_gram1731_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x76919761763163b996b8b39898b697a3a983a382763263718261984086b963b996b8b39884a798b680a2873296718261862186b998b661a596718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217396719731a6218621762132a0a94098406175a2738273217380739143904382a1a05150314031762132a084a743a7617587a3a2732173a073a072a371537170317621 box27686_23_gram1731_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x76919761763163b996b8b39898b697a3a983a382763263718261984086b963b996b8b39884a798b680a2873296718261862186b998b661a596718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a273827321739671 box27686_23_gram1731_run32_eq (box27686_23_gram1731_run64_eq))

def box27686_23_gram1731 : Tree 12 := .close 84 0x76919761763163b996b8b39898b697a3a983a382763263718261984086b963b996b8b39884a798b680a2873296718261862186b998b661a596718261a6218621762132a086b998b661a5a273827321739671a6218621762132a086b998b661a5a2738273217396719731a6218621762132a0a94098406175a2738273217380739143904382a1a05150314031762132a084a743a7617587a3a2732173a073a072a371537170317621
private theorem box27686_23_gram1731_checked : box27686_23_gram1731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1729_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1731_run (by decide +kernel)

def box27686_23_gram1729 : Tree 12 := .split 24 0x217332a06175a273762132a061a5217376536352a0515031a62132a061a552735073a65363525371527387a175a1a471 3 7 (60268909748020) box27686_23_gram1730 box27686_23_gram1731
private theorem box27686_23_gram1729_checked : box27686_23_gram1729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1728_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1729_run box27686_23_gram1729_left_eq box27686_23_gram1729_right_eq box27686_23_gram1730_checked box27686_23_gram1731_checked

private def box27686_23_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1728_right.bind (run row27686Orientation.signs 32 0xa94061a590a3a62161a5217382a1a62132a0a94021a761a5a273a6212173a051503132a021a761a5a273537132a087a3a273a073507387a175a180a1a471a371))).map Grid.toRows)
private def box27686_23_gram1732_run0 : Option (Grid 12) := box27686_23_gram1732_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1732_run0_eq : (box27686_23_gram1728_right.bind (run row27686Orientation.signs 32 0xa94061a590a3a62161a5217382a1a62132a0a94021a761a5a273a6212173a051503132a021a761a5a273537132a087a3a273a073507387a175a180a1a471a371)) = box27686_23_gram1732_run0 := by decide +kernel

private theorem box27686_23_gram1732_run : box27686_23_gram1728_right.bind (run row27686Orientation.signs 32 0xa94061a590a3a62161a5217382a1a62132a0a94021a761a5a273a6212173a051503132a021a761a5a273537132a087a3a273a073507387a175a180a1a471a371) = box27686_23_gram1732_run0 :=
  box27686_23_gram1732_run0_eq

private def box27686_23_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1732_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1732_left : Option (Grid 12) := box27686_23_gram1732_leftRows.map Grid.ofRows
private theorem box27686_23_gram1732_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1732_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1732_left := by decide +kernel

private def box27686_23_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1732_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1732_right : Option (Grid 12) := box27686_23_gram1732_rightRows.map Grid.ofRows
private theorem box27686_23_gram1732_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1732_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1732_right := by decide +kernel

private def box27686_23_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1732_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b697a387a390a3a27382738173217380739143a37287a196718621762132a0a9409840914084a743a797a387a390a380a3a27382738173217380739143a072a37143717031))).map Grid.toRows)
private def box27686_23_gram1733_run0 : Option (Grid 12) := box27686_23_gram1733_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1733_run0_eq : (box27686_23_gram1732_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b697a387a390a3a27382738173217380739143a37287a196718621762132a0a9409840914084a743a797a387a390a380a3a27382738173217380739143a072a37143717031)) = box27686_23_gram1733_run0 := by decide +kernel

private def box27686_23_gram1733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1733_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b697a387a3))).map Grid.toRows)
private def box27686_23_gram1733_run32 : Option (Grid 12) := box27686_23_gram1733_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1733_run32_eq : (box27686_23_gram1733_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b697a387a3)) = box27686_23_gram1733_run32 := by decide +kernel

private theorem box27686_23_gram1733_run : box27686_23_gram1732_left.bind (run row27686Orientation.signs 49 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b697a387a390a3a27382738173217380739143a37287a196718621762132a0a9409840914084a743a797a387a390a380a3a27382738173217380739143a072a37143717031) = box27686_23_gram1733_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b697a387a390a3a27382738173217380739143a37287a196718621762132a0a9409840914084a743a797a387a390a380a3a27382738173217380739143a072a37143717031 box27686_23_gram1733_run0_eq (box27686_23_gram1733_run32_eq)

def box27686_23_gram1733 : Tree 12 := .close 49 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b697a387a390a3a27382738173217380739143a37287a196718621762132a0a9409840914084a743a797a387a390a380a3a27382738173217380739143a072a37143717031
private theorem box27686_23_gram1733_checked : box27686_23_gram1733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1732_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1733_run (by decide +kernel)

private def box27686_23_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1732_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826182a02130321086b996b881a721a798b661a587a380a3a273a3729671a05197315031a6218621762132a098409740213084a732a721a787a390a3a2738273817380739143a372a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1734_run0 : Option (Grid 12) := box27686_23_gram1734_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1734_run0_eq : (box27686_23_gram1732_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826182a02130321086b996b881a721a798b661a587a380a3a273a3729671a05197315031a6218621762132a098409740213084a732a721a787a390a3a2738273817380739143a372a072a371537143717031)) = box27686_23_gram1734_run0 := by decide +kernel

private def box27686_23_gram1734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1734_run0.bind (run row27686Orientation.signs 14 0xa283a2738273a382a372826182a02130321086b996b881a721a798b6))).map Grid.toRows)
private def box27686_23_gram1734_run32 : Option (Grid 12) := box27686_23_gram1734_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1734_run32_eq : (box27686_23_gram1734_run0.bind (run row27686Orientation.signs 14 0xa283a2738273a382a372826182a02130321086b996b881a721a798b6)) = box27686_23_gram1734_run32 := by decide +kernel

private theorem box27686_23_gram1734_run : box27686_23_gram1732_right.bind (run row27686Orientation.signs 46 0xa283a2738273a382a372826182a02130321086b996b881a721a798b661a587a380a3a273a3729671a05197315031a6218621762132a098409740213084a732a721a787a390a3a2738273817380739143a372a072a371537143717031) = box27686_23_gram1734_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa283a2738273a382a372826182a02130321086b996b881a721a798b661a587a380a3a273a3729671a05197315031a6218621762132a098409740213084a732a721a787a390a3a2738273817380739143a372a072a371537143717031 box27686_23_gram1734_run0_eq (box27686_23_gram1734_run32_eq)

def box27686_23_gram1734 : Tree 12 := .close 46 0xa283a2738273a382a372826182a02130321086b996b881a721a798b661a587a380a3a273a3729671a05197315031a6218621762132a098409740213084a732a721a787a390a3a2738273817380739143a372a072a371537143717031
private theorem box27686_23_gram1734_checked : box27686_23_gram1734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1732_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1734_run (by decide +kernel)

def box27686_23_gram1732 : Tree 12 := .split 32 0xa94061a590a3a62161a5217382a1a62132a0a94021a761a5a273a6212173a051503132a021a761a5a273537132a087a3a273a073507387a175a180a1a471a371 3 7 (60268909748020) box27686_23_gram1733 box27686_23_gram1734
private theorem box27686_23_gram1732_checked : box27686_23_gram1732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1728_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1732_run box27686_23_gram1732_left_eq box27686_23_gram1732_right_eq box27686_23_gram1733_checked box27686_23_gram1734_checked

def box27686_23_gram1728 : Tree 12 := .split 14 0xa27332a0a27321736372537140313270a073a07275a1a37143717031 1 10 (150421642104829) box27686_23_gram1729 box27686_23_gram1732
private theorem box27686_23_gram1728_checked : box27686_23_gram1728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1720_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1728_run box27686_23_gram1728_left_eq box27686_23_gram1728_right_eq box27686_23_gram1729_checked box27686_23_gram1732_checked

def box27686_23_gram1720 : Tree 12 := .split 1 0x43a7 1 7 (-60200440474821) box27686_23_gram1721 box27686_23_gram1728
theorem box27686_23_gram1720_checked : box27686_23_gram1720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1706_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1720_run box27686_23_gram1720_left_eq box27686_23_gram1720_right_eq box27686_23_gram1721_checked box27686_23_gram1728_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
