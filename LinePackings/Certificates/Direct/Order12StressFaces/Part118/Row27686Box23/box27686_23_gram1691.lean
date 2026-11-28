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
private def box27686_23_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1675_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_23_gram1691_run0 : Option (Grid 12) := box27686_23_gram1691_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1691_run0_eq : (box27686_23_gram1675_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_23_gram1691_run0 := by decide +kernel

private theorem box27686_23_gram1691_run : box27686_23_gram1675_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_23_gram1691_run0 :=
  box27686_23_gram1691_run0_eq

private def box27686_23_gram1691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1691_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1691_left : Option (Grid 12) := box27686_23_gram1691_leftRows.map Grid.ofRows
private theorem box27686_23_gram1691_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1691_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1691_left := by decide +kernel

private def box27686_23_gram1691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1691_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1691_right : Option (Grid 12) := box27686_23_gram1691_rightRows.map Grid.ofRows
private theorem box27686_23_gram1691_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1691_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1691_right := by decide +kernel

private def box27686_23_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1691_left.bind (run row27686Orientation.signs 6 0x914040319143637143717031))).map Grid.toRows)
private def box27686_23_gram1692_run0 : Option (Grid 12) := box27686_23_gram1692_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1692_run0_eq : (box27686_23_gram1691_left.bind (run row27686Orientation.signs 6 0x914040319143637143717031)) = box27686_23_gram1692_run0 := by decide +kernel

private theorem box27686_23_gram1692_run : box27686_23_gram1691_left.bind (run row27686Orientation.signs 6 0x914040319143637143717031) = box27686_23_gram1692_run0 :=
  box27686_23_gram1692_run0_eq

private def box27686_23_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1692_run0 0 0 1 10 (128228193209665) false).map Grid.toRows)
private def box27686_23_gram1692_left : Option (Grid 12) := box27686_23_gram1692_leftRows.map Grid.ofRows
private theorem box27686_23_gram1692_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1692_run0 0 0 1 10 (128228193209665) false = box27686_23_gram1692_left := by decide +kernel

private def box27686_23_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1692_run0 0 0 1 10 (128228193209665) true).map Grid.toRows)
private def box27686_23_gram1692_right : Option (Grid 12) := box27686_23_gram1692_rightRows.map Grid.ofRows
private theorem box27686_23_gram1692_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1692_run0 0 0 1 10 (128228193209665) true = box27686_23_gram1692_right := by decide +kernel

private def box27686_23_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1692_left.bind (run row27686Orientation.signs 25 0x98408073765384719783637287a18193984084a181939840849380738471984084a7a67587a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1693_run0 : Option (Grid 12) := box27686_23_gram1693_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1693_run0_eq : (box27686_23_gram1692_left.bind (run row27686Orientation.signs 25 0x98408073765384719783637287a18193984084a181939840849380738471984084a7a67587a380a3a07387a175a1a471a371)) = box27686_23_gram1693_run0 := by decide +kernel

private theorem box27686_23_gram1693_run : box27686_23_gram1692_left.bind (run row27686Orientation.signs 25 0x98408073765384719783637287a18193984084a181939840849380738471984084a7a67587a380a3a07387a175a1a471a371) = box27686_23_gram1693_run0 :=
  box27686_23_gram1693_run0_eq

private def box27686_23_gram1693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1693_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1693_left : Option (Grid 12) := box27686_23_gram1693_leftRows.map Grid.ofRows
private theorem box27686_23_gram1693_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1693_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1693_left := by decide +kernel

private def box27686_23_gram1693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1693_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1693_right : Option (Grid 12) := box27686_23_gram1693_rightRows.map Grid.ofRows
private theorem box27686_23_gram1693_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1693_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1693_right := by decide +kernel

private def box27686_23_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1693_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b896a561a596a381939173807387a19571a6218621a9409840974061a5917481939783a2738273917321738073a653635287a184a187414031327084938193a983978352739173a073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1694_run0 : Option (Grid 12) := box27686_23_gram1694_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1694_run0_eq : (box27686_23_gram1693_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b896a561a596a381939173807387a19571a6218621a9409840974061a5917481939783a2738273917321738073a653635287a184a187414031327084938193a983978352739173a073914390436372a3715371437170313270)) = box27686_23_gram1694_run0 := by decide +kernel

private def box27686_23_gram1694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1694_run0.bind (run row27686Orientation.signs 17 0x70627681608186b996b896a561a596a381939173807387a19571a6218621a9409840))).map Grid.toRows)
private def box27686_23_gram1694_run32 : Option (Grid 12) := box27686_23_gram1694_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1694_run32_eq : (box27686_23_gram1694_run0.bind (run row27686Orientation.signs 17 0x70627681608186b996b896a561a596a381939173807387a19571a6218621a9409840)) = box27686_23_gram1694_run32 := by decide +kernel

private theorem box27686_23_gram1694_run : box27686_23_gram1693_left.bind (run row27686Orientation.signs 49 0x70627681608186b996b896a561a596a381939173807387a19571a6218621a9409840974061a5917481939783a2738273917321738073a653635287a184a187414031327084938193a983978352739173a073914390436372a3715371437170313270) = box27686_23_gram1694_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x70627681608186b996b896a561a596a381939173807387a19571a6218621a9409840974061a5917481939783a2738273917321738073a653635287a184a187414031327084938193a983978352739173a073914390436372a3715371437170313270 box27686_23_gram1694_run0_eq (box27686_23_gram1694_run32_eq)

def box27686_23_gram1694 : Tree 12 := .close 49 0x70627681608186b996b896a561a596a381939173807387a19571a6218621a9409840974061a5917481939783a2738273917321738073a653635287a184a187414031327084938193a983978352739173a073914390436372a3715371437170313270
private theorem box27686_23_gram1694_checked : box27686_23_gram1694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1693_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1694_run (by decide +kernel)

private def box27686_23_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1693_right.bind (run row27686Orientation.signs 32 0x91767695967561759765917497837692956287a1967195719731762196b861a5917492a38193978387a1a621862192a0a940984061a5917481939783a2738273917321738073a65376539043635287a184a187414031327084938193a983978352739173a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1695_run0 : Option (Grid 12) := box27686_23_gram1695_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1695_run0_eq : (box27686_23_gram1693_right.bind (run row27686Orientation.signs 32 0x91767695967561759765917497837692956287a1967195719731762196b861a5917492a38193978387a1a621862192a0a940984061a5917481939783a2738273917321738073a65376539043635287a184a187414031327084938193a983978352739173a07391436372a3715371437170313270)) = box27686_23_gram1695_run0 := by decide +kernel

private def box27686_23_gram1695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1695_run0.bind (run row27686Orientation.signs 26 0x91767695967561759765917497837692956287a1967195719731762196b861a5917492a38193978387a1a621862192a0a9409840))).map Grid.toRows)
private def box27686_23_gram1695_run32 : Option (Grid 12) := box27686_23_gram1695_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1695_run32_eq : (box27686_23_gram1695_run0.bind (run row27686Orientation.signs 26 0x91767695967561759765917497837692956287a1967195719731762196b861a5917492a38193978387a1a621862192a0a9409840)) = box27686_23_gram1695_run32 := by decide +kernel

private theorem box27686_23_gram1695_run : box27686_23_gram1693_right.bind (run row27686Orientation.signs 58 0x91767695967561759765917497837692956287a1967195719731762196b861a5917492a38193978387a1a621862192a0a940984061a5917481939783a2738273917321738073a65376539043635287a184a187414031327084938193a983978352739173a07391436372a3715371437170313270) = box27686_23_gram1695_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x91767695967561759765917497837692956287a1967195719731762196b861a5917492a38193978387a1a621862192a0a940984061a5917481939783a2738273917321738073a65376539043635287a184a187414031327084938193a983978352739173a07391436372a3715371437170313270 box27686_23_gram1695_run0_eq (box27686_23_gram1695_run32_eq)

def box27686_23_gram1695 : Tree 12 := .close 58 0x91767695967561759765917497837692956287a1967195719731762196b861a5917492a38193978387a1a621862192a0a940984061a5917481939783a2738273917321738073a65376539043635287a184a187414031327084938193a983978352739173a07391436372a3715371437170313270
private theorem box27686_23_gram1695_checked : box27686_23_gram1695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1693_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1695_run (by decide +kernel)

def box27686_23_gram1693 : Tree 12 := .split 25 0x98408073765384719783637287a18193984084a181939840849380738471984084a7a67587a380a3a07387a175a1a471a371 3 7 (60268909748020) box27686_23_gram1694 box27686_23_gram1695
private theorem box27686_23_gram1693_checked : box27686_23_gram1693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1692_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1693_run box27686_23_gram1693_left_eq box27686_23_gram1693_right_eq box27686_23_gram1694_checked box27686_23_gram1695_checked

private def box27686_23_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1692_right.bind (run row27686Orientation.signs 10 0x76a2984084a787a3a273807387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1696_run0 : Option (Grid 12) := box27686_23_gram1696_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1696_run0_eq : (box27686_23_gram1692_right.bind (run row27686Orientation.signs 10 0x76a2984084a787a3a273807387a175a1a471a371)) = box27686_23_gram1696_run0 := by decide +kernel

private theorem box27686_23_gram1696_run : box27686_23_gram1692_right.bind (run row27686Orientation.signs 10 0x76a2984084a787a3a273807387a175a1a471a371) = box27686_23_gram1696_run0 :=
  box27686_23_gram1696_run0_eq

private def box27686_23_gram1696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1696_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1696_left : Option (Grid 12) := box27686_23_gram1696_leftRows.map Grid.ofRows
private theorem box27686_23_gram1696_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1696_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1696_left := by decide +kernel

private def box27686_23_gram1696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1696_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1696_right : Option (Grid 12) := box27686_23_gram1696_rightRows.map Grid.ofRows
private theorem box27686_23_gram1696_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1696_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1696_right := by decide +kernel

private def box27686_23_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1696_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a58193827387a19671a62186217621984061a5819382a18471a62198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a37153714371973170313270))).map Grid.toRows)
private def box27686_23_gram1697_run0 : Option (Grid 12) := box27686_23_gram1697_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1697_run0_eq : (box27686_23_gram1696_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a58193827387a19671a62186217621984061a5819382a18471a62198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a37153714371973170313270)) = box27686_23_gram1697_run0 := by decide +kernel

private def box27686_23_gram1697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1697_run0.bind (run row27686Orientation.signs 20 0x862186b996b898b661a58193827387a19671a62186217621984061a5819382a18471a62198409740))).map Grid.toRows)
private def box27686_23_gram1697_run32 : Option (Grid 12) := box27686_23_gram1697_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1697_run32_eq : (box27686_23_gram1697_run0.bind (run row27686Orientation.signs 20 0x862186b996b898b661a58193827387a19671a62186217621984061a5819382a18471a62198409740)) = box27686_23_gram1697_run32 := by decide +kernel

private theorem box27686_23_gram1697_run : box27686_23_gram1696_left.bind (run row27686Orientation.signs 52 0x862186b996b898b661a58193827387a19671a62186217621984061a5819382a18471a62198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a37153714371973170313270) = box27686_23_gram1697_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862186b996b898b661a58193827387a19671a62186217621984061a5819382a18471a62198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a37153714371973170313270 box27686_23_gram1697_run0_eq (box27686_23_gram1697_run32_eq)

def box27686_23_gram1697 : Tree 12 := .close 52 0x862186b996b898b661a58193827387a19671a62186217621984061a5819382a18471a62198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a37153714371973170313270
private theorem box27686_23_gram1697_checked : box27686_23_gram1697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1696_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1697_run (by decide +kernel)

private def box27686_23_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1696_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b8967561758193967186217621984061a581938073769287a195718471a62192a0a9409840974061a592a3849381939783a27382732173a6539843914390436352847140313270a940984084a743a787a384935273a07380736372a072a3715371973170313270))).map Grid.toRows)
private def box27686_23_gram1698_run0 : Option (Grid 12) := box27686_23_gram1698_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1698_run0_eq : (box27686_23_gram1696_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b8967561758193967186217621984061a581938073769287a195718471a62192a0a9409840974061a592a3849381939783a27382732173a6539843914390436352847140313270a940984084a743a787a384935273a07380736372a072a3715371973170313270)) = box27686_23_gram1698_run0 := by decide +kernel

private def box27686_23_gram1698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1698_run0.bind (run row27686Orientation.signs 28 0x608280726072768160818261862186b996b8967561758193967186217621984061a581938073769287a195718471a62192a0a94098409740))).map Grid.toRows)
private def box27686_23_gram1698_run32 : Option (Grid 12) := box27686_23_gram1698_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1698_run32_eq : (box27686_23_gram1698_run0.bind (run row27686Orientation.signs 28 0x608280726072768160818261862186b996b8967561758193967186217621984061a581938073769287a195718471a62192a0a94098409740)) = box27686_23_gram1698_run32 := by decide +kernel

private theorem box27686_23_gram1698_run : box27686_23_gram1696_right.bind (run row27686Orientation.signs 60 0x608280726072768160818261862186b996b8967561758193967186217621984061a581938073769287a195718471a62192a0a9409840974061a592a3849381939783a27382732173a6539843914390436352847140313270a940984084a743a787a384935273a07380736372a072a3715371973170313270) = box27686_23_gram1698_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x608280726072768160818261862186b996b8967561758193967186217621984061a581938073769287a195718471a62192a0a9409840974061a592a3849381939783a27382732173a6539843914390436352847140313270a940984084a743a787a384935273a07380736372a072a3715371973170313270 box27686_23_gram1698_run0_eq (box27686_23_gram1698_run32_eq)

def box27686_23_gram1698 : Tree 12 := .close 60 0x608280726072768160818261862186b996b8967561758193967186217621984061a581938073769287a195718471a62192a0a9409840974061a592a3849381939783a27382732173a6539843914390436352847140313270a940984084a743a787a384935273a07380736372a072a3715371973170313270
private theorem box27686_23_gram1698_checked : box27686_23_gram1698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1696_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1698_run (by decide +kernel)

def box27686_23_gram1696 : Tree 12 := .split 10 0x76a2984084a787a3a273807387a175a1a471a371 3 7 (60268909748020) box27686_23_gram1697 box27686_23_gram1698
private theorem box27686_23_gram1696_checked : box27686_23_gram1696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1692_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1696_run box27686_23_gram1696_left_eq box27686_23_gram1696_right_eq box27686_23_gram1697_checked box27686_23_gram1698_checked

def box27686_23_gram1692 : Tree 12 := .split 6 0x914040319143637143717031 1 10 (128228193209665) box27686_23_gram1693 box27686_23_gram1696
private theorem box27686_23_gram1692_checked : box27686_23_gram1692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1691_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1692_run box27686_23_gram1692_left_eq box27686_23_gram1692_right_eq box27686_23_gram1693_checked box27686_23_gram1696_checked

private def box27686_23_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1691_right.bind (run row27686Orientation.signs 7 0x637250315371327075a143717031))).map Grid.toRows)
private def box27686_23_gram1699_run0 : Option (Grid 12) := box27686_23_gram1699_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1699_run0_eq : (box27686_23_gram1691_right.bind (run row27686Orientation.signs 7 0x637250315371327075a143717031)) = box27686_23_gram1699_run0 := by decide +kernel

private theorem box27686_23_gram1699_run : box27686_23_gram1691_right.bind (run row27686Orientation.signs 7 0x637250315371327075a143717031) = box27686_23_gram1699_run0 :=
  box27686_23_gram1699_run0_eq

private def box27686_23_gram1699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1699_run0 0 0 1 10 (128228193209665) false).map Grid.toRows)
private def box27686_23_gram1699_left : Option (Grid 12) := box27686_23_gram1699_leftRows.map Grid.ofRows
private theorem box27686_23_gram1699_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1699_run0 0 0 1 10 (128228193209665) false = box27686_23_gram1699_left := by decide +kernel

private def box27686_23_gram1699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1699_run0 0 0 1 10 (128228193209665) true).map Grid.toRows)
private def box27686_23_gram1699_right : Option (Grid 12) := box27686_23_gram1699_rightRows.map Grid.ofRows
private theorem box27686_23_gram1699_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1699_run0 0 0 1 10 (128228193209665) true = box27686_23_gram1699_right := by decide +kernel

private def box27686_23_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1699_left.bind (run row27686Orientation.signs 14 0x984084a7527387a132707051503180735073537187a375a1a471a371))).map Grid.toRows)
private def box27686_23_gram1700_run0 : Option (Grid 12) := box27686_23_gram1700_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1700_run0_eq : (box27686_23_gram1699_left.bind (run row27686Orientation.signs 14 0x984084a7527387a132707051503180735073537187a375a1a471a371)) = box27686_23_gram1700_run0 := by decide +kernel

private theorem box27686_23_gram1700_run : box27686_23_gram1699_left.bind (run row27686Orientation.signs 14 0x984084a7527387a132707051503180735073537187a375a1a471a371) = box27686_23_gram1700_run0 :=
  box27686_23_gram1700_run0_eq

private def box27686_23_gram1700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1700_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1700_left : Option (Grid 12) := box27686_23_gram1700_leftRows.map Grid.ofRows
private theorem box27686_23_gram1700_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1700_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1700_left := by decide +kernel

private def box27686_23_gram1700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1700_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1700_right : Option (Grid 12) := box27686_23_gram1700_rightRows.map Grid.ofRows
private theorem box27686_23_gram1700_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1700_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1700_right := by decide +kernel

private def box27686_23_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1700_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6617598a381939671973186217621a9409840914096b861a584939783827381732173765398439143904387a184714031a62186213270984084a743a761a587a382a38493a983a273827381732173a0738073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1701_run0 : Option (Grid 12) := box27686_23_gram1701_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1701_run0_eq : (box27686_23_gram1700_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6617598a381939671973186217621a9409840914096b861a584939783827381732173765398439143904387a184714031a62186213270984084a743a761a587a382a38493a983a273827381732173a0738073a6536352a3715371437170313270)) = box27686_23_gram1701_run0 := by decide +kernel

private def box27686_23_gram1701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1701_run0.bind (run row27686Orientation.signs 20 0x862186b996b898b6617598a381939671973186217621a9409840914096b861a58493978382738173))).map Grid.toRows)
private def box27686_23_gram1701_run32 : Option (Grid 12) := box27686_23_gram1701_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1701_run32_eq : (box27686_23_gram1701_run0.bind (run row27686Orientation.signs 20 0x862186b996b898b6617598a381939671973186217621a9409840914096b861a58493978382738173)) = box27686_23_gram1701_run32 := by decide +kernel

private theorem box27686_23_gram1701_run : box27686_23_gram1700_left.bind (run row27686Orientation.signs 52 0x862186b996b898b6617598a381939671973186217621a9409840914096b861a584939783827381732173765398439143904387a184714031a62186213270984084a743a761a587a382a38493a983a273827381732173a0738073a6536352a3715371437170313270) = box27686_23_gram1701_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862186b996b898b6617598a381939671973186217621a9409840914096b861a584939783827381732173765398439143904387a184714031a62186213270984084a743a761a587a382a38493a983a273827381732173a0738073a6536352a3715371437170313270 box27686_23_gram1701_run0_eq (box27686_23_gram1701_run32_eq)

def box27686_23_gram1701 : Tree 12 := .close 52 0x862186b996b898b6617598a381939671973186217621a9409840914096b861a584939783827381732173765398439143904387a184714031a62186213270984084a743a761a587a382a38493a983a273827381732173a0738073a6536352a3715371437170313270
private theorem box27686_23_gram1701_checked : box27686_23_gram1701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1700_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1701_run (by decide +kernel)

private def box27686_23_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1700_right.bind (run row27686Orientation.signs 32 0x826186b996b8617598a39671973186217621a940984061a58193978382732173a07376539843914384714031a6213270984084a743a761a587a38493a983a273817321738073a6536352a37170313270))).map Grid.toRows)
private def box27686_23_gram1702_run0 : Option (Grid 12) := box27686_23_gram1702_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1702_run0_eq : (box27686_23_gram1700_right.bind (run row27686Orientation.signs 32 0x826186b996b8617598a39671973186217621a940984061a58193978382732173a07376539843914384714031a6213270984084a743a761a587a38493a983a273817321738073a6536352a37170313270)) = box27686_23_gram1702_run0 := by decide +kernel

private def box27686_23_gram1702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1702_run0.bind (run row27686Orientation.signs 8 0x826186b996b8617598a3967197318621))).map Grid.toRows)
private def box27686_23_gram1702_run32 : Option (Grid 12) := box27686_23_gram1702_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1702_run32_eq : (box27686_23_gram1702_run0.bind (run row27686Orientation.signs 8 0x826186b996b8617598a3967197318621)) = box27686_23_gram1702_run32 := by decide +kernel

private theorem box27686_23_gram1702_run : box27686_23_gram1700_right.bind (run row27686Orientation.signs 40 0x826186b996b8617598a39671973186217621a940984061a58193978382732173a07376539843914384714031a6213270984084a743a761a587a38493a983a273817321738073a6536352a37170313270) = box27686_23_gram1702_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826186b996b8617598a39671973186217621a940984061a58193978382732173a07376539843914384714031a6213270984084a743a761a587a38493a983a273817321738073a6536352a37170313270 box27686_23_gram1702_run0_eq (box27686_23_gram1702_run32_eq)

def box27686_23_gram1702 : Tree 12 := .close 40 0x826186b996b8617598a39671973186217621a940984061a58193978382732173a07376539843914384714031a6213270984084a743a761a587a38493a983a273817321738073a6536352a37170313270
private theorem box27686_23_gram1702_checked : box27686_23_gram1702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1700_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1702_run (by decide +kernel)

def box27686_23_gram1700 : Tree 12 := .split 14 0x984084a7527387a132707051503180735073537187a375a1a471a371 3 7 (60268909748020) box27686_23_gram1701 box27686_23_gram1702
private theorem box27686_23_gram1700_checked : box27686_23_gram1700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1699_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1700_run box27686_23_gram1700_left_eq box27686_23_gram1700_right_eq box27686_23_gram1701_checked box27686_23_gram1702_checked

private def box27686_23_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1699_right.bind (run row27686Orientation.signs 32 0x617576216175762161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a2732173327098408073a65363527051503132705273914353717051403184a743a787a3507387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1703_run0 : Option (Grid 12) := box27686_23_gram1703_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1703_run0_eq : (box27686_23_gram1699_right.bind (run row27686Orientation.signs 32 0x617576216175762161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a2732173327098408073a65363527051503132705273914353717051403184a743a787a3507387a175a1a471a371)) = box27686_23_gram1703_run0 := by decide +kernel

private def box27686_23_gram1703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1703_run0.bind (run row27686Orientation.signs 9 0x617576216175762161a576a2a62161a5a621))).map Grid.toRows)
private def box27686_23_gram1703_run32 : Option (Grid 12) := box27686_23_gram1703_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1703_run32_eq : (box27686_23_gram1703_run0.bind (run row27686Orientation.signs 9 0x617576216175762161a576a2a62161a5a621)) = box27686_23_gram1703_run32 := by decide +kernel

private theorem box27686_23_gram1703_run : box27686_23_gram1699_right.bind (run row27686Orientation.signs 41 0x617576216175762161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a2732173327098408073a65363527051503132705273914353717051403184a743a787a3507387a175a1a471a371) = box27686_23_gram1703_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x617576216175762161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a2732173327098408073a65363527051503132705273914353717051403184a743a787a3507387a175a1a471a371 box27686_23_gram1703_run0_eq (box27686_23_gram1703_run32_eq)

private def box27686_23_gram1703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1703_run32 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1703_left : Option (Grid 12) := box27686_23_gram1703_leftRows.map Grid.ofRows
private theorem box27686_23_gram1703_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1703_run32 0 0 3 7 (60268909748020) false = box27686_23_gram1703_left := by decide +kernel

private def box27686_23_gram1703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1703_run32 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1703_right : Option (Grid 12) := box27686_23_gram1703_rightRows.map Grid.ofRows
private theorem box27686_23_gram1703_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1703_run32 0 0 3 7 (60268909748020) true = box27686_23_gram1703_right := by decide +kernel

private def box27686_23_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1703_left.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b984a7617582738173217380739143904387a182a19671705197315031403176213270984084a743a7617587a3849381732173807391439043a37153714371703176213270))).map Grid.toRows)
private def box27686_23_gram1704_run0 : Option (Grid 12) := box27686_23_gram1704_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1704_run0_eq : (box27686_23_gram1703_left.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b984a7617582738173217380739143904387a182a19671705197315031403176213270984084a743a7617587a3849381732173807391439043a37153714371703176213270)) = box27686_23_gram1704_run0 := by decide +kernel

private def box27686_23_gram1704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1704_run0.bind (run row27686Orientation.signs 10 0x96b898b69671973186217621984086b984a76175))).map Grid.toRows)
private def box27686_23_gram1704_run32 : Option (Grid 12) := box27686_23_gram1704_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1704_run32_eq : (box27686_23_gram1704_run0.bind (run row27686Orientation.signs 10 0x96b898b69671973186217621984086b984a76175)) = box27686_23_gram1704_run32 := by decide +kernel

private theorem box27686_23_gram1704_run : box27686_23_gram1703_left.bind (run row27686Orientation.signs 42 0x96b898b69671973186217621984086b984a7617582738173217380739143904387a182a19671705197315031403176213270984084a743a7617587a3849381732173807391439043a37153714371703176213270) = box27686_23_gram1704_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b69671973186217621984086b984a7617582738173217380739143904387a182a19671705197315031403176213270984084a743a7617587a3849381732173807391439043a37153714371703176213270 box27686_23_gram1704_run0_eq (box27686_23_gram1704_run32_eq)

def box27686_23_gram1704 : Tree 12 := .close 42 0x96b898b69671973186217621984086b984a7617582738173217380739143904387a182a19671705197315031403176213270984084a743a7617587a3849381732173807391439043a37153714371703176213270
private theorem box27686_23_gram1704_checked : box27686_23_gram1704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1703_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1704_run (by decide +kernel)

private def box27686_23_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1703_right.bind (run row27686Orientation.signs 32 0x96b898b698439671847197318621762198a084a086b9617584938193827321738073914382a1967176213270a940984084a743a787a32173a0738073a072a37197317031))).map Grid.toRows)
private def box27686_23_gram1705_run0 : Option (Grid 12) := box27686_23_gram1705_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1705_run0_eq : (box27686_23_gram1703_right.bind (run row27686Orientation.signs 32 0x96b898b698439671847197318621762198a084a086b9617584938193827321738073914382a1967176213270a940984084a743a787a32173a0738073a072a37197317031)) = box27686_23_gram1705_run0 := by decide +kernel

private def box27686_23_gram1705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1705_run0.bind (run row27686Orientation.signs 2 0x96b898b6))).map Grid.toRows)
private def box27686_23_gram1705_run32 : Option (Grid 12) := box27686_23_gram1705_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1705_run32_eq : (box27686_23_gram1705_run0.bind (run row27686Orientation.signs 2 0x96b898b6)) = box27686_23_gram1705_run32 := by decide +kernel

private theorem box27686_23_gram1705_run : box27686_23_gram1703_right.bind (run row27686Orientation.signs 34 0x96b898b698439671847197318621762198a084a086b9617584938193827321738073914382a1967176213270a940984084a743a787a32173a0738073a072a37197317031) = box27686_23_gram1705_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x96b898b698439671847197318621762198a084a086b9617584938193827321738073914382a1967176213270a940984084a743a787a32173a0738073a072a37197317031 box27686_23_gram1705_run0_eq (box27686_23_gram1705_run32_eq)

def box27686_23_gram1705 : Tree 12 := .close 34 0x96b898b698439671847197318621762198a084a086b9617584938193827321738073914382a1967176213270a940984084a743a787a32173a0738073a072a37197317031
private theorem box27686_23_gram1705_checked : box27686_23_gram1705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1703_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1705_run (by decide +kernel)

def box27686_23_gram1703 : Tree 12 := .split 41 0x617576216175762161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a2732173327098408073a65363527051503132705273914353717051403184a743a787a3507387a175a1a471a371 3 7 (60268909748020) box27686_23_gram1704 box27686_23_gram1705
private theorem box27686_23_gram1703_checked : box27686_23_gram1703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1699_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1703_run box27686_23_gram1703_left_eq box27686_23_gram1703_right_eq box27686_23_gram1704_checked box27686_23_gram1705_checked

def box27686_23_gram1699 : Tree 12 := .split 7 0x637250315371327075a143717031 1 10 (128228193209665) box27686_23_gram1700 box27686_23_gram1703
private theorem box27686_23_gram1699_checked : box27686_23_gram1699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1691_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1699_run box27686_23_gram1699_left_eq box27686_23_gram1699_right_eq box27686_23_gram1700_checked box27686_23_gram1703_checked

def box27686_23_gram1691 : Tree 12 := .split 2 0x92303270 1 7 (-60200440474821) box27686_23_gram1692 box27686_23_gram1699
theorem box27686_23_gram1691_checked : box27686_23_gram1691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1675_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1691_run box27686_23_gram1691_left_eq box27686_23_gram1691_right_eq box27686_23_gram1692_checked box27686_23_gram1699_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
