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
private def box27686_24_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1775_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_24_gram1791_run0 : Option (Grid 12) := box27686_24_gram1791_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1791_run0_eq : (box27686_24_gram1775_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_24_gram1791_run0 := by decide +kernel

private theorem box27686_24_gram1791_run : box27686_24_gram1775_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_24_gram1791_run0 :=
  box27686_24_gram1791_run0_eq

private def box27686_24_gram1791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1791_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1791_left : Option (Grid 12) := box27686_24_gram1791_leftRows.map Grid.ofRows
private theorem box27686_24_gram1791_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1791_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1791_left := by decide +kernel

private def box27686_24_gram1791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1791_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1791_right : Option (Grid 12) := box27686_24_gram1791_rightRows.map Grid.ofRows
private theorem box27686_24_gram1791_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1791_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1791_right := by decide +kernel

private def box27686_24_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1791_left.bind (run row27686Orientation.signs 5 0x91404031914343717031))).map Grid.toRows)
private def box27686_24_gram1792_run0 : Option (Grid 12) := box27686_24_gram1792_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1792_run0_eq : (box27686_24_gram1791_left.bind (run row27686Orientation.signs 5 0x91404031914343717031)) = box27686_24_gram1792_run0 := by decide +kernel

private theorem box27686_24_gram1792_run : box27686_24_gram1791_left.bind (run row27686Orientation.signs 5 0x91404031914343717031) = box27686_24_gram1792_run0 :=
  box27686_24_gram1792_run0_eq

private def box27686_24_gram1792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1792_run0 0 0 1 10 (128537770835581) false).map Grid.toRows)
private def box27686_24_gram1792_left : Option (Grid 12) := box27686_24_gram1792_leftRows.map Grid.ofRows
private theorem box27686_24_gram1792_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1792_run0 0 0 1 10 (128537770835581) false = box27686_24_gram1792_left := by decide +kernel

private def box27686_24_gram1792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1792_run0 0 0 1 10 (128537770835581) true).map Grid.toRows)
private def box27686_24_gram1792_right : Option (Grid 12) := box27686_24_gram1792_rightRows.map Grid.ofRows
private theorem box27686_24_gram1792_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1792_run0 0 0 1 10 (128537770835581) true = box27686_24_gram1792_right := by decide +kernel

private def box27686_24_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1792_left.bind (run row27686Orientation.signs 24 0x9840847180737653637287a18193984084a1819398408493847184a08073984084a787a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram1793_run0 : Option (Grid 12) := box27686_24_gram1793_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1793_run0_eq : (box27686_24_gram1792_left.bind (run row27686Orientation.signs 24 0x9840847180737653637287a18193984084a1819398408493847184a08073984084a787a380a3a07387a175a1a471a371)) = box27686_24_gram1793_run0 := by decide +kernel

private theorem box27686_24_gram1793_run : box27686_24_gram1792_left.bind (run row27686Orientation.signs 24 0x9840847180737653637287a18193984084a1819398408493847184a08073984084a787a380a3a07387a175a1a471a371) = box27686_24_gram1793_run0 :=
  box27686_24_gram1793_run0_eq

private def box27686_24_gram1793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1793_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1793_left : Option (Grid 12) := box27686_24_gram1793_leftRows.map Grid.ofRows
private theorem box27686_24_gram1793_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1793_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1793_left := by decide +kernel

private def box27686_24_gram1793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1793_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1793_right : Option (Grid 12) := box27686_24_gram1793_rightRows.map Grid.ofRows
private theorem box27686_24_gram1793_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1793_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1793_right := by decide +kernel

private def box27686_24_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1793_left.bind (run row27686Orientation.signs 32 0x98b6967597837692956287a19671957186217621984096b861a5917481939783827391738073769287a18471a621862192a0974061a5917498a392a381939783a2738273527391732173a653635287a1874140313270a94084938193a98397835273a073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1794_run0 : Option (Grid 12) := box27686_24_gram1794_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1794_run0_eq : (box27686_24_gram1793_left.bind (run row27686Orientation.signs 32 0x98b6967597837692956287a19671957186217621984096b861a5917481939783827391738073769287a18471a621862192a0974061a5917498a392a381939783a2738273527391732173a653635287a1874140313270a94084938193a98397835273a073914390436372a3715371437170313270)) = box27686_24_gram1794_run0 := by decide +kernel

private def box27686_24_gram1794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1794_run0.bind (run row27686Orientation.signs 26 0x98b6967597837692956287a19671957186217621984096b861a5917481939783827391738073769287a18471a621862192a09740))).map Grid.toRows)
private def box27686_24_gram1794_run32 : Option (Grid 12) := box27686_24_gram1794_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1794_run32_eq : (box27686_24_gram1794_run0.bind (run row27686Orientation.signs 26 0x98b6967597837692956287a19671957186217621984096b861a5917481939783827391738073769287a18471a621862192a09740)) = box27686_24_gram1794_run32 := by decide +kernel

private theorem box27686_24_gram1794_run : box27686_24_gram1793_left.bind (run row27686Orientation.signs 58 0x98b6967597837692956287a19671957186217621984096b861a5917481939783827391738073769287a18471a621862192a0974061a5917498a392a381939783a2738273527391732173a653635287a1874140313270a94084938193a98397835273a073914390436372a3715371437170313270) = box27686_24_gram1794_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x98b6967597837692956287a19671957186217621984096b861a5917481939783827391738073769287a18471a621862192a0974061a5917498a392a381939783a2738273527391732173a653635287a1874140313270a94084938193a98397835273a073914390436372a3715371437170313270 box27686_24_gram1794_run0_eq (box27686_24_gram1794_run32_eq)

def box27686_24_gram1794 : Tree 12 := .close 58 0x98b6967597837692956287a19671957186217621984096b861a5917481939783827391738073769287a18471a621862192a0974061a5917498a392a381939783a2738273527391732173a653635287a1874140313270a94084938193a98397835273a073914390436372a3715371437170313270
private theorem box27686_24_gram1794_checked : box27686_24_gram1794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1793_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1794_run (by decide +kernel)

private def box27686_24_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1793_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967197318621762196b861a591748193978382739173769287a18741a621862192a09840974061a5917492a381939783a2738273917321738073a653635287a184a13270a94084938193a98397835273a073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1795_run0 : Option (Grid 12) := box27686_24_gram1795_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1795_run0_eq : (box27686_24_gram1793_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967197318621762196b861a591748193978382739173769287a18741a621862192a09840974061a5917492a381939783a2738273917321738073a653635287a184a13270a94084938193a98397835273a073914390436372a3715371437170313270)) = box27686_24_gram1795_run0 := by decide +kernel

private def box27686_24_gram1795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1795_run0.bind (run row27686Orientation.signs 20 0x86b996b898b6967197318621762196b861a591748193978382739173769287a18741a621862192a0))).map Grid.toRows)
private def box27686_24_gram1795_run32 : Option (Grid 12) := box27686_24_gram1795_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1795_run32_eq : (box27686_24_gram1795_run0.bind (run row27686Orientation.signs 20 0x86b996b898b6967197318621762196b861a591748193978382739173769287a18741a621862192a0)) = box27686_24_gram1795_run32 := by decide +kernel

private theorem box27686_24_gram1795_run : box27686_24_gram1793_right.bind (run row27686Orientation.signs 52 0x86b996b898b6967197318621762196b861a591748193978382739173769287a18741a621862192a09840974061a5917492a381939783a2738273917321738073a653635287a184a13270a94084938193a98397835273a073914390436372a3715371437170313270) = box27686_24_gram1795_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b6967197318621762196b861a591748193978382739173769287a18741a621862192a09840974061a5917492a381939783a2738273917321738073a653635287a184a13270a94084938193a98397835273a073914390436372a3715371437170313270 box27686_24_gram1795_run0_eq (box27686_24_gram1795_run32_eq)

def box27686_24_gram1795 : Tree 12 := .close 52 0x86b996b898b6967197318621762196b861a591748193978382739173769287a18741a621862192a09840974061a5917492a381939783a2738273917321738073a653635287a184a13270a94084938193a98397835273a073914390436372a3715371437170313270
private theorem box27686_24_gram1795_checked : box27686_24_gram1795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1793_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1795_run (by decide +kernel)

def box27686_24_gram1793 : Tree 12 := .split 24 0x9840847180737653637287a18193984084a1819398408493847184a08073984084a787a380a3a07387a175a1a471a371 3 7 (60637848726196) box27686_24_gram1794 box27686_24_gram1795
private theorem box27686_24_gram1793_checked : box27686_24_gram1793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1792_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1793_run box27686_24_gram1793_left_eq box27686_24_gram1793_right_eq box27686_24_gram1794_checked box27686_24_gram1795_checked

private def box27686_24_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1792_right.bind (run row27686Orientation.signs 11 0x765363725371984084a787a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram1796_run0 : Option (Grid 12) := box27686_24_gram1796_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1796_run0_eq : (box27686_24_gram1792_right.bind (run row27686Orientation.signs 11 0x765363725371984084a787a3807387a175a1a471a371)) = box27686_24_gram1796_run0 := by decide +kernel

private theorem box27686_24_gram1796_run : box27686_24_gram1792_right.bind (run row27686Orientation.signs 11 0x765363725371984084a787a3807387a175a1a471a371) = box27686_24_gram1796_run0 :=
  box27686_24_gram1796_run0_eq

private def box27686_24_gram1796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1796_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1796_left : Option (Grid 12) := box27686_24_gram1796_leftRows.map Grid.ofRows
private theorem box27686_24_gram1796_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1796_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1796_left := by decide +kernel

private def box27686_24_gram1796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1796_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1796_right : Option (Grid 12) := box27686_24_gram1796_rightRows.map Grid.ofRows
private theorem box27686_24_gram1796_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1796_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1796_right := by decide +kernel

private def box27686_24_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1796_left.bind (run row27686Orientation.signs 32 0x21866175216575a382a3a273a38261828261862186b996b86175967186217621984061a58193769282a18471a62192a098409740914061a592a38493819397839873a273827321738073a653914390436352847140313270a9409840974084a743a787a384935273a073807390436372a37153714371973170313270))).map Grid.toRows)
private def box27686_24_gram1797_run0 : Option (Grid 12) := box27686_24_gram1797_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1797_run0_eq : (box27686_24_gram1796_left.bind (run row27686Orientation.signs 32 0x21866175216575a382a3a273a38261828261862186b996b86175967186217621984061a58193769282a18471a62192a098409740914061a592a38493819397839873a273827321738073a653914390436352847140313270a9409840974084a743a787a384935273a073807390436372a37153714371973170313270)) = box27686_24_gram1797_run0 := by decide +kernel

private def box27686_24_gram1797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1797_run0.bind (run row27686Orientation.signs 30 0x21866175216575a382a3a273a38261828261862186b996b86175967186217621984061a58193769282a18471a62192a098409740914061a592a38493))).map Grid.toRows)
private def box27686_24_gram1797_run32 : Option (Grid 12) := box27686_24_gram1797_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1797_run32_eq : (box27686_24_gram1797_run0.bind (run row27686Orientation.signs 30 0x21866175216575a382a3a273a38261828261862186b996b86175967186217621984061a58193769282a18471a62192a098409740914061a592a38493)) = box27686_24_gram1797_run32 := by decide +kernel

private theorem box27686_24_gram1797_run : box27686_24_gram1796_left.bind (run row27686Orientation.signs 62 0x21866175216575a382a3a273a38261828261862186b996b86175967186217621984061a58193769282a18471a62192a098409740914061a592a38493819397839873a273827321738073a653914390436352847140313270a9409840974084a743a787a384935273a073807390436372a37153714371973170313270) = box27686_24_gram1797_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x21866175216575a382a3a273a38261828261862186b996b86175967186217621984061a58193769282a18471a62192a098409740914061a592a38493819397839873a273827321738073a653914390436352847140313270a9409840974084a743a787a384935273a073807390436372a37153714371973170313270 box27686_24_gram1797_run0_eq (box27686_24_gram1797_run32_eq)

def box27686_24_gram1797 : Tree 12 := .close 62 0x21866175216575a382a3a273a38261828261862186b996b86175967186217621984061a58193769282a18471a62192a098409740914061a592a38493819397839873a273827321738073a653914390436352847140313270a9409840974084a743a787a384935273a073807390436372a37153714371973170313270
private theorem box27686_24_gram1797_checked : box27686_24_gram1797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1796_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1797_run (by decide +kernel)

private def box27686_24_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1796_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b861a581938471a6218621984061a581938471a6219840974061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a3715371973170313270))).map Grid.toRows)
private def box27686_24_gram1798_run0 : Option (Grid 12) := box27686_24_gram1798_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1798_run0_eq : (box27686_24_gram1796_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b861a581938471a6218621984061a581938471a6219840974061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a3715371973170313270)) = box27686_24_gram1798_run0 := by decide +kernel

private def box27686_24_gram1798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1798_run0.bind (run row27686Orientation.signs 18 0x86b996b898b6967186217621984096b861a581938471a6218621984061a581938471a621))).map Grid.toRows)
private def box27686_24_gram1798_run32 : Option (Grid 12) := box27686_24_gram1798_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1798_run32_eq : (box27686_24_gram1798_run0.bind (run row27686Orientation.signs 18 0x86b996b898b6967186217621984096b861a581938471a6218621984061a581938471a621)) = box27686_24_gram1798_run32 := by decide +kernel

private theorem box27686_24_gram1798_run : box27686_24_gram1796_right.bind (run row27686Orientation.signs 50 0x86b996b898b6967186217621984096b861a581938471a6218621984061a581938471a6219840974061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a3715371973170313270) = box27686_24_gram1798_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86b996b898b6967186217621984096b861a581938471a6218621984061a581938471a6219840974061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a3715371973170313270 box27686_24_gram1798_run0_eq (box27686_24_gram1798_run32_eq)

def box27686_24_gram1798 : Tree 12 := .close 50 0x86b996b898b6967186217621984096b861a581938471a6218621984061a581938471a6219840974061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a38493527380736372a3715371973170313270
private theorem box27686_24_gram1798_checked : box27686_24_gram1798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1796_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1798_run (by decide +kernel)

def box27686_24_gram1796 : Tree 12 := .split 11 0x765363725371984084a787a3807387a175a1a471a371 3 7 (60637848726196) box27686_24_gram1797 box27686_24_gram1798
private theorem box27686_24_gram1796_checked : box27686_24_gram1796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1792_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1796_run box27686_24_gram1796_left_eq box27686_24_gram1796_right_eq box27686_24_gram1797_checked box27686_24_gram1798_checked

def box27686_24_gram1792 : Tree 12 := .split 5 0x91404031914343717031 1 10 (128537770835581) box27686_24_gram1793 box27686_24_gram1796
private theorem box27686_24_gram1792_checked : box27686_24_gram1792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1791_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1792_run box27686_24_gram1792_left_eq box27686_24_gram1792_right_eq box27686_24_gram1793_checked box27686_24_gram1796_checked

private def box27686_24_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1791_right.bind (run row27686Orientation.signs 4 0x6372327043717031))).map Grid.toRows)
private def box27686_24_gram1799_run0 : Option (Grid 12) := box27686_24_gram1799_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1799_run0_eq : (box27686_24_gram1791_right.bind (run row27686Orientation.signs 4 0x6372327043717031)) = box27686_24_gram1799_run0 := by decide +kernel

private theorem box27686_24_gram1799_run : box27686_24_gram1791_right.bind (run row27686Orientation.signs 4 0x6372327043717031) = box27686_24_gram1799_run0 :=
  box27686_24_gram1799_run0_eq

private def box27686_24_gram1799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1799_run0 0 0 1 10 (128537770835581) false).map Grid.toRows)
private def box27686_24_gram1799_left : Option (Grid 12) := box27686_24_gram1799_leftRows.map Grid.ofRows
private theorem box27686_24_gram1799_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1799_run0 0 0 1 10 (128537770835581) false = box27686_24_gram1799_left := by decide +kernel

private def box27686_24_gram1799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1799_run0 0 0 1 10 (128537770835581) true).map Grid.toRows)
private def box27686_24_gram1799_right : Option (Grid 12) := box27686_24_gram1799_rightRows.map Grid.ofRows
private theorem box27686_24_gram1799_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1799_run0 0 0 1 10 (128537770835581) true = box27686_24_gram1799_right := by decide +kernel

private def box27686_24_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1799_left.bind (run row27686Orientation.signs 16 0x984087a184a75273817387a132707051503180735073537187a375a1a471a371))).map Grid.toRows)
private def box27686_24_gram1800_run0 : Option (Grid 12) := box27686_24_gram1800_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1800_run0_eq : (box27686_24_gram1799_left.bind (run row27686Orientation.signs 16 0x984087a184a75273817387a132707051503180735073537187a375a1a471a371)) = box27686_24_gram1800_run0 := by decide +kernel

private theorem box27686_24_gram1800_run : box27686_24_gram1799_left.bind (run row27686Orientation.signs 16 0x984087a184a75273817387a132707051503180735073537187a375a1a471a371) = box27686_24_gram1800_run0 :=
  box27686_24_gram1800_run0_eq

private def box27686_24_gram1800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1800_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1800_left : Option (Grid 12) := box27686_24_gram1800_leftRows.map Grid.ofRows
private theorem box27686_24_gram1800_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1800_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1800_left := by decide +kernel

private def box27686_24_gram1800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1800_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1800_right : Option (Grid 12) := box27686_24_gram1800_rightRows.map Grid.ofRows
private theorem box27686_24_gram1800_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1800_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1800_right := by decide +kernel

private def box27686_24_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1800_left.bind (run row27686Orientation.signs 32 0x8162826186b996b8617598a381939671973186217621a9409840914061a584939783827381732173a073807376539143904382a184714031a6213270984084a743a761a587a38493a983a2732173a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1801_run0 : Option (Grid 12) := box27686_24_gram1801_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1801_run0_eq : (box27686_24_gram1800_left.bind (run row27686Orientation.signs 32 0x8162826186b996b8617598a381939671973186217621a9409840914061a584939783827381732173a073807376539143904382a184714031a6213270984084a743a761a587a38493a983a2732173a6536352a3715371437170313270)) = box27686_24_gram1801_run0 := by decide +kernel

private def box27686_24_gram1801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1801_run0.bind (run row27686Orientation.signs 14 0x8162826186b996b8617598a381939671973186217621a94098409140))).map Grid.toRows)
private def box27686_24_gram1801_run32 : Option (Grid 12) := box27686_24_gram1801_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1801_run32_eq : (box27686_24_gram1801_run0.bind (run row27686Orientation.signs 14 0x8162826186b996b8617598a381939671973186217621a94098409140)) = box27686_24_gram1801_run32 := by decide +kernel

private theorem box27686_24_gram1801_run : box27686_24_gram1800_left.bind (run row27686Orientation.signs 46 0x8162826186b996b8617598a381939671973186217621a9409840914061a584939783827381732173a073807376539143904382a184714031a6213270984084a743a761a587a38493a983a2732173a6536352a3715371437170313270) = box27686_24_gram1801_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8162826186b996b8617598a381939671973186217621a9409840914061a584939783827381732173a073807376539143904382a184714031a6213270984084a743a761a587a38493a983a2732173a6536352a3715371437170313270 box27686_24_gram1801_run0_eq (box27686_24_gram1801_run32_eq)

def box27686_24_gram1801 : Tree 12 := .close 46 0x8162826186b996b8617598a381939671973186217621a9409840914061a584939783827381732173a073807376539143904382a184714031a6213270984084a743a761a587a38493a983a2732173a6536352a3715371437170313270
private theorem box27686_24_gram1801_checked : box27686_24_gram1801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1800_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1801_run (by decide +kernel)

private def box27686_24_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1800_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b861759671973186217621984061a584938193978382732173807376539843914384714031a6213270984084a743a761a587a38493a273817321738073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1802_run0 : Option (Grid 12) := box27686_24_gram1802_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1802_run0_eq : (box27686_24_gram1800_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b861759671973186217621984061a584938193978382732173807376539843914384714031a6213270984084a743a761a587a38493a273817321738073a6536352a3715371437170313270)) = box27686_24_gram1802_run0 := by decide +kernel

private def box27686_24_gram1802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1802_run0.bind (run row27686Orientation.signs 14 0x608280726072768160818261862186b996b861759671973186217621))).map Grid.toRows)
private def box27686_24_gram1802_run32 : Option (Grid 12) := box27686_24_gram1802_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1802_run32_eq : (box27686_24_gram1802_run0.bind (run row27686Orientation.signs 14 0x608280726072768160818261862186b996b861759671973186217621)) = box27686_24_gram1802_run32 := by decide +kernel

private theorem box27686_24_gram1802_run : box27686_24_gram1800_right.bind (run row27686Orientation.signs 46 0x608280726072768160818261862186b996b861759671973186217621984061a584938193978382732173807376539843914384714031a6213270984084a743a761a587a38493a273817321738073a6536352a3715371437170313270) = box27686_24_gram1802_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x608280726072768160818261862186b996b861759671973186217621984061a584938193978382732173807376539843914384714031a6213270984084a743a761a587a38493a273817321738073a6536352a3715371437170313270 box27686_24_gram1802_run0_eq (box27686_24_gram1802_run32_eq)

def box27686_24_gram1802 : Tree 12 := .close 46 0x608280726072768160818261862186b996b861759671973186217621984061a584938193978382732173807376539843914384714031a6213270984084a743a761a587a38493a273817321738073a6536352a3715371437170313270
private theorem box27686_24_gram1802_checked : box27686_24_gram1802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1800_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1802_run (by decide +kernel)

def box27686_24_gram1800 : Tree 12 := .split 16 0x984087a184a75273817387a132707051503180735073537187a375a1a471a371 3 7 (60637848726196) box27686_24_gram1801 box27686_24_gram1802
private theorem box27686_24_gram1800_checked : box27686_24_gram1800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1799_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1800_run box27686_24_gram1800_left_eq box27686_24_gram1800_right_eq box27686_24_gram1801_checked box27686_24_gram1802_checked

private def box27686_24_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1799_right.bind (run row27686Orientation.signs 10 0x527332707051503150735371403187a175a1a471))).map Grid.toRows)
private def box27686_24_gram1803_run0 : Option (Grid 12) := box27686_24_gram1803_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1803_run0_eq : (box27686_24_gram1799_right.bind (run row27686Orientation.signs 10 0x527332707051503150735371403187a175a1a471)) = box27686_24_gram1803_run0 := by decide +kernel

private theorem box27686_24_gram1803_run : box27686_24_gram1799_right.bind (run row27686Orientation.signs 10 0x527332707051503150735371403187a175a1a471) = box27686_24_gram1803_run0 :=
  box27686_24_gram1803_run0_eq

private def box27686_24_gram1803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1803_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1803_left : Option (Grid 12) := box27686_24_gram1803_leftRows.map Grid.ofRows
private theorem box27686_24_gram1803_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1803_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1803_left := by decide +kernel

private def box27686_24_gram1803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1803_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1803_right : Option (Grid 12) := box27686_24_gram1803_rightRows.map Grid.ofRows
private theorem box27686_24_gram1803_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1803_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1803_right := by decide +kernel

private def box27686_24_gram1804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1803_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b9617582738173967197317621984061a5217380737653914390434031a621327084a743a761a587a3a2732173a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1804_run0 : Option (Grid 12) := box27686_24_gram1804_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1804_run0_eq : (box27686_24_gram1803_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b9617582738173967197317621984061a5217380737653914390434031a621327084a743a761a587a3a2732173a6536352a3715371437170313270)) = box27686_24_gram1804_run0 := by decide +kernel

private def box27686_24_gram1804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1804_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671))).map Grid.toRows)
private def box27686_24_gram1804_run32 : Option (Grid 12) := box27686_24_gram1804_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1804_run32_eq : (box27686_24_gram1804_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671)) = box27686_24_gram1804_run32 := by decide +kernel

private theorem box27686_24_gram1804_run : box27686_24_gram1803_left.bind (run row27686Orientation.signs 36 0x86b996b898b696718621762186b9617582738173967197317621984061a5217380737653914390434031a621327084a743a761a587a3a2732173a6536352a3715371437170313270) = box27686_24_gram1804_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696718621762186b9617582738173967197317621984061a5217380737653914390434031a621327084a743a761a587a3a2732173a6536352a3715371437170313270 box27686_24_gram1804_run0_eq (box27686_24_gram1804_run32_eq)

def box27686_24_gram1804 : Tree 12 := .close 36 0x86b996b898b696718621762186b9617582738173967197317621984061a5217380737653914390434031a621327084a743a761a587a3a2732173a6536352a3715371437170313270
private theorem box27686_24_gram1804_checked : box27686_24_gram1804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1803_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1804_run (by decide +kernel)

private def box27686_24_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1803_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598439671847186217621984086b996b861758193967197318621762184a0984061a5849382738173217380739143904382a1a05150314031a6213270984084a743a761a587a3a27321738073a6537653a0726352a371537170313270))).map Grid.toRows)
private def box27686_24_gram1805_run0 : Option (Grid 12) := box27686_24_gram1805_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1805_run0_eq : (box27686_24_gram1803_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598439671847186217621984086b996b861758193967197318621762184a0984061a5849382738173217380739143904382a1a05150314031a6213270984084a743a761a587a3a27321738073a6537653a0726352a371537170313270)) = box27686_24_gram1805_run0 := by decide +kernel

private def box27686_24_gram1805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1805_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6637598439671847186217621984086b996b8617581939671973186217621))).map Grid.toRows)
private def box27686_24_gram1805_run32 : Option (Grid 12) := box27686_24_gram1805_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1805_run32_eq : (box27686_24_gram1805_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6637598439671847186217621984086b996b8617581939671973186217621)) = box27686_24_gram1805_run32 := by decide +kernel

private theorem box27686_24_gram1805_run : box27686_24_gram1803_right.bind (run row27686Orientation.signs 51 0x63b996b8b39898b6637598439671847186217621984086b996b861758193967197318621762184a0984061a5849382738173217380739143904382a1a05150314031a6213270984084a743a761a587a3a27321738073a6537653a0726352a371537170313270) = box27686_24_gram1805_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b6637598439671847186217621984086b996b861758193967197318621762184a0984061a5849382738173217380739143904382a1a05150314031a6213270984084a743a761a587a3a27321738073a6537653a0726352a371537170313270 box27686_24_gram1805_run0_eq (box27686_24_gram1805_run32_eq)

def box27686_24_gram1805 : Tree 12 := .close 51 0x63b996b8b39898b6637598439671847186217621984086b996b861758193967197318621762184a0984061a5849382738173217380739143904382a1a05150314031a6213270984084a743a761a587a3a27321738073a6537653a0726352a371537170313270
private theorem box27686_24_gram1805_checked : box27686_24_gram1805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1803_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1805_run (by decide +kernel)

def box27686_24_gram1803 : Tree 12 := .split 10 0x527332707051503150735371403187a175a1a471 3 7 (60637848726196) box27686_24_gram1804 box27686_24_gram1805
private theorem box27686_24_gram1803_checked : box27686_24_gram1803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1799_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1803_run box27686_24_gram1803_left_eq box27686_24_gram1803_right_eq box27686_24_gram1804_checked box27686_24_gram1805_checked

def box27686_24_gram1799 : Tree 12 := .split 4 0x6372327043717031 1 10 (128537770835581) box27686_24_gram1800 box27686_24_gram1803
private theorem box27686_24_gram1799_checked : box27686_24_gram1799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1791_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1799_run box27686_24_gram1799_left_eq box27686_24_gram1799_right_eq box27686_24_gram1800_checked box27686_24_gram1803_checked

def box27686_24_gram1791 : Tree 12 := .split 2 0x92303270 1 7 (-60678974701468) box27686_24_gram1792 box27686_24_gram1799
theorem box27686_24_gram1791_checked : box27686_24_gram1791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1775_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1791_run box27686_24_gram1791_left_eq box27686_24_gram1791_right_eq box27686_24_gram1792_checked box27686_24_gram1799_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
