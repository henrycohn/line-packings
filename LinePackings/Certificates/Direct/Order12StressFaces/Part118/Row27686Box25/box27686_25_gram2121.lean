module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram2121_run : box27686_25_gram2103_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2103_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2103_right

private def box27686_25_gram2121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2103_right 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram2121_left : Option (Grid 12) := box27686_25_gram2121_leftRows.map Grid.ofRows
private theorem box27686_25_gram2121_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2103_right 0 0 1 7 (-61157902896872) false = box27686_25_gram2121_left := by decide +kernel

private def box27686_25_gram2121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2103_right 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram2121_right : Option (Grid 12) := box27686_25_gram2121_rightRows.map Grid.ofRows
private theorem box27686_25_gram2121_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2103_right 0 0 1 7 (-61157902896872) true = box27686_25_gram2121_right := by decide +kernel

private def box27686_25_gram2122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2121_left.bind (run row27686Orientation.signs 6 0x507375a16371437132717031))).map Grid.toRows)
private def box27686_25_gram2122_run0 : Option (Grid 12) := box27686_25_gram2122_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2122_run0_eq : (box27686_25_gram2121_left.bind (run row27686Orientation.signs 6 0x507375a16371437132717031)) = box27686_25_gram2122_run0 := by decide +kernel

private theorem box27686_25_gram2122_run : box27686_25_gram2121_left.bind (run row27686Orientation.signs 6 0x507375a16371437132717031) = box27686_25_gram2122_run0 :=
  box27686_25_gram2122_run0_eq

private def box27686_25_gram2122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2122_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2122_left : Option (Grid 12) := box27686_25_gram2122_leftRows.map Grid.ofRows
private theorem box27686_25_gram2122_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2122_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2122_left := by decide +kernel

private def box27686_25_gram2122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2122_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2122_right : Option (Grid 12) := box27686_25_gram2122_rightRows.map Grid.ofRows
private theorem box27686_25_gram2122_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2122_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2122_right := by decide +kernel

private def box27686_25_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2122_left.bind (run row27686Orientation.signs 13 0x984084a084938073983084a787a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2123_run0 : Option (Grid 12) := box27686_25_gram2123_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2123_run0_eq : (box27686_25_gram2122_left.bind (run row27686Orientation.signs 13 0x984084a084938073983084a787a380a3a07375a1a471a371a051)) = box27686_25_gram2123_run0 := by decide +kernel

private theorem box27686_25_gram2123_run : box27686_25_gram2122_left.bind (run row27686Orientation.signs 13 0x984084a084938073983084a787a380a3a07375a1a471a371a051) = box27686_25_gram2123_run0 :=
  box27686_25_gram2123_run0_eq

private def box27686_25_gram2123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2123_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram2123_left : Option (Grid 12) := box27686_25_gram2123_leftRows.map Grid.ofRows
private theorem box27686_25_gram2123_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2123_run0 0 0 3 7 (84620895400745) false = box27686_25_gram2123_left := by decide +kernel

private def box27686_25_gram2123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2123_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram2123_right : Option (Grid 12) := box27686_25_gram2123_rightRows.map Grid.ofRows
private theorem box27686_25_gram2123_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2123_run0 0 0 3 7 (84620895400745) true = box27686_25_gram2123_right := by decide +kernel

private def box27686_25_gram2124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2123_left.bind (run row27686Orientation.signs 32 0x7152753252b6b28182718731b198b597b184819382739173b7819571973187318490984091749783b183807387a1903184a0b79381939173b398b18491749783807387a198408193917384a09174978352732173807387a14031327084938193914343717031))).map Grid.toRows)
private def box27686_25_gram2124_run0 : Option (Grid 12) := box27686_25_gram2124_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2124_run0_eq : (box27686_25_gram2123_left.bind (run row27686Orientation.signs 32 0x7152753252b6b28182718731b198b597b184819382739173b7819571973187318490984091749783b183807387a1903184a0b79381939173b398b18491749783807387a198408193917384a09174978352732173807387a14031327084938193914343717031)) = box27686_25_gram2124_run0 := by decide +kernel

private def box27686_25_gram2124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2124_run0.bind (run row27686Orientation.signs 19 0x7152753252b6b28182718731b198b597b184819382739173b781957197318731849098409174))).map Grid.toRows)
private def box27686_25_gram2124_run32 : Option (Grid 12) := box27686_25_gram2124_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2124_run32_eq : (box27686_25_gram2124_run0.bind (run row27686Orientation.signs 19 0x7152753252b6b28182718731b198b597b184819382739173b781957197318731849098409174)) = box27686_25_gram2124_run32 := by decide +kernel

private theorem box27686_25_gram2124_run : box27686_25_gram2123_left.bind (run row27686Orientation.signs 51 0x7152753252b6b28182718731b198b597b184819382739173b7819571973187318490984091749783b183807387a1903184a0b79381939173b398b18491749783807387a198408193917384a09174978352732173807387a14031327084938193914343717031) = box27686_25_gram2124_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x7152753252b6b28182718731b198b597b184819382739173b7819571973187318490984091749783b183807387a1903184a0b79381939173b398b18491749783807387a198408193917384a09174978352732173807387a14031327084938193914343717031 box27686_25_gram2124_run0_eq (box27686_25_gram2124_run32_eq)

def box27686_25_gram2124 : Tree 12 := .close 51 0x7152753252b6b28182718731b198b597b184819382739173b7819571973187318490984091749783b183807387a1903184a0b79381939173b398b18491749783807387a198408193917384a09174978352732173807387a14031327084938193914343717031
private theorem box27686_25_gram2124_checked : box27686_25_gram2124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2123_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2124_run (by decide +kernel)

private def box27686_25_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2123_right.bind (run row27686Orientation.signs 20 0x63727653637276536372765363727653637287a14031327081935273914353714371327170313270))).map Grid.toRows)
private def box27686_25_gram2125_run0 : Option (Grid 12) := box27686_25_gram2125_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2125_run0_eq : (box27686_25_gram2123_right.bind (run row27686Orientation.signs 20 0x63727653637276536372765363727653637287a14031327081935273914353714371327170313270)) = box27686_25_gram2125_run0 := by decide +kernel

private theorem box27686_25_gram2125_run : box27686_25_gram2123_right.bind (run row27686Orientation.signs 20 0x63727653637276536372765363727653637287a14031327081935273914353714371327170313270) = box27686_25_gram2125_run0 :=
  box27686_25_gram2125_run0_eq

private def box27686_25_gram2125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2125_run0 0 0 1 7 (-66828389321171) false).map Grid.toRows)
private def box27686_25_gram2125_left : Option (Grid 12) := box27686_25_gram2125_leftRows.map Grid.ofRows
private theorem box27686_25_gram2125_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2125_run0 0 0 1 7 (-66828389321171) false = box27686_25_gram2125_left := by decide +kernel

private def box27686_25_gram2125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2125_run0 0 0 1 7 (-66828389321171) true).map Grid.toRows)
private def box27686_25_gram2125_right : Option (Grid 12) := box27686_25_gram2125_rightRows.map Grid.ofRows
private theorem box27686_25_gram2125_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2125_run0 0 0 1 7 (-66828389321171) true = box27686_25_gram2125_right := by decide +kernel

private def box27686_25_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2125_left.bind (run row27686Orientation.signs 32 0x98b69675867585a49574978386738573984387a185a19571857154719741762184a0213061a584938193a0738073a65376539143635287a175a1a471a3715371437132717031))).map Grid.toRows)
private def box27686_25_gram2126_run0 : Option (Grid 12) := box27686_25_gram2126_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2126_run0_eq : (box27686_25_gram2125_left.bind (run row27686Orientation.signs 32 0x98b69675867585a49574978386738573984387a185a19571857154719741762184a0213061a584938193a0738073a65376539143635287a175a1a471a3715371437132717031)) = box27686_25_gram2126_run0 := by decide +kernel

private def box27686_25_gram2126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2126_run0.bind (run row27686Orientation.signs 3 0x98b696758675))).map Grid.toRows)
private def box27686_25_gram2126_run32 : Option (Grid 12) := box27686_25_gram2126_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2126_run32_eq : (box27686_25_gram2126_run0.bind (run row27686Orientation.signs 3 0x98b696758675)) = box27686_25_gram2126_run32 := by decide +kernel

private theorem box27686_25_gram2126_run : box27686_25_gram2125_left.bind (run row27686Orientation.signs 35 0x98b69675867585a49574978386738573984387a185a19571857154719741762184a0213061a584938193a0738073a65376539143635287a175a1a471a3715371437132717031) = box27686_25_gram2126_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b69675867585a49574978386738573984387a185a19571857154719741762184a0213061a584938193a0738073a65376539143635287a175a1a471a3715371437132717031 box27686_25_gram2126_run0_eq (box27686_25_gram2126_run32_eq)

def box27686_25_gram2126 : Tree 12 := .close 35 0x98b69675867585a49574978386738573984387a185a19571857154719741762184a0213061a584938193a0738073a65376539143635287a175a1a471a3715371437132717031
private theorem box27686_25_gram2126_checked : box27686_25_gram2126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2125_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2126_run (by decide +kernel)

private def box27686_25_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2125_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b896758675617596a3978386738573617321738073984360726352763287a185a195718571974184a03270a940a6758193a9835273a073807376539143904375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram2127_run0 : Option (Grid 12) := box27686_25_gram2127_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2127_run0_eq : (box27686_25_gram2125_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b896758675617596a3978386738573617321738073984360726352763287a185a195718571974184a03270a940a6758193a9835273a073807376539143904375a1a471a3716371537143717031)) = box27686_25_gram2127_run0 := by decide +kernel

private def box27686_25_gram2127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2127_run0.bind (run row27686Orientation.signs 12 0x76217680618086b960a996b896758675617596a397838673))).map Grid.toRows)
private def box27686_25_gram2127_run32 : Option (Grid 12) := box27686_25_gram2127_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2127_run32_eq : (box27686_25_gram2127_run0.bind (run row27686Orientation.signs 12 0x76217680618086b960a996b896758675617596a397838673)) = box27686_25_gram2127_run32 := by decide +kernel

private theorem box27686_25_gram2127_run : box27686_25_gram2125_right.bind (run row27686Orientation.signs 44 0x76217680618086b960a996b896758675617596a3978386738573617321738073984360726352763287a185a195718571974184a03270a940a6758193a9835273a073807376539143904375a1a471a3716371537143717031) = box27686_25_gram2127_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x76217680618086b960a996b896758675617596a3978386738573617321738073984360726352763287a185a195718571974184a03270a940a6758193a9835273a073807376539143904375a1a471a3716371537143717031 box27686_25_gram2127_run0_eq (box27686_25_gram2127_run32_eq)

def box27686_25_gram2127 : Tree 12 := .close 44 0x76217680618086b960a996b896758675617596a3978386738573617321738073984360726352763287a185a195718571974184a03270a940a6758193a9835273a073807376539143904375a1a471a3716371537143717031
private theorem box27686_25_gram2127_checked : box27686_25_gram2127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2125_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2127_run (by decide +kernel)

def box27686_25_gram2125 : Tree 12 := .split 20 0x63727653637276536372765363727653637287a14031327081935273914353714371327170313270 1 7 (-66828389321171) box27686_25_gram2126 box27686_25_gram2127
private theorem box27686_25_gram2125_checked : box27686_25_gram2125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2123_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2125_run box27686_25_gram2125_left_eq box27686_25_gram2125_right_eq box27686_25_gram2126_checked box27686_25_gram2127_checked

def box27686_25_gram2123 : Tree 12 := .split 13 0x984084a084938073983084a787a380a3a07375a1a471a371a051 3 7 (84620895400745) box27686_25_gram2124 box27686_25_gram2125
private theorem box27686_25_gram2123_checked : box27686_25_gram2123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2122_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2123_run box27686_25_gram2123_left_eq box27686_25_gram2123_right_eq box27686_25_gram2124_checked box27686_25_gram2125_checked

private def box27686_25_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2122_right.bind (run row27686Orientation.signs 7 0x98408073403184a787a175a1a471))).map Grid.toRows)
private def box27686_25_gram2128_run0 : Option (Grid 12) := box27686_25_gram2128_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2128_run0_eq : (box27686_25_gram2122_right.bind (run row27686Orientation.signs 7 0x98408073403184a787a175a1a471)) = box27686_25_gram2128_run0 := by decide +kernel

private theorem box27686_25_gram2128_run : box27686_25_gram2122_right.bind (run row27686Orientation.signs 7 0x98408073403184a787a175a1a471) = box27686_25_gram2128_run0 :=
  box27686_25_gram2128_run0_eq

private def box27686_25_gram2128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2128_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram2128_left : Option (Grid 12) := box27686_25_gram2128_leftRows.map Grid.ofRows
private theorem box27686_25_gram2128_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2128_run0 0 0 3 7 (84620895400745) false = box27686_25_gram2128_left := by decide +kernel

private def box27686_25_gram2128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2128_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram2128_right : Option (Grid 12) := box27686_25_gram2128_rightRows.map Grid.ofRows
private theorem box27686_25_gram2128_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2128_run0 0 0 3 7 (84620895400745) true = box27686_25_gram2128_right := by decide +kernel

private def box27686_25_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2128_left.bind (run row27686Orientation.signs 23 0x6372615281935273217391439043503140313270984084a743a787a380a38493a07376536372a371537170313270))).map Grid.toRows)
private def box27686_25_gram2129_run0 : Option (Grid 12) := box27686_25_gram2129_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2129_run0_eq : (box27686_25_gram2128_left.bind (run row27686Orientation.signs 23 0x6372615281935273217391439043503140313270984084a743a787a380a38493a07376536372a371537170313270)) = box27686_25_gram2129_run0 := by decide +kernel

private theorem box27686_25_gram2129_run : box27686_25_gram2128_left.bind (run row27686Orientation.signs 23 0x6372615281935273217391439043503140313270984084a743a787a380a38493a07376536372a371537170313270) = box27686_25_gram2129_run0 :=
  box27686_25_gram2129_run0_eq

private def box27686_25_gram2129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2129_run0 0 0 1 10 (134874226412755) false).map Grid.toRows)
private def box27686_25_gram2129_left : Option (Grid 12) := box27686_25_gram2129_leftRows.map Grid.ofRows
private theorem box27686_25_gram2129_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2129_run0 0 0 1 10 (134874226412755) false = box27686_25_gram2129_left := by decide +kernel

private def box27686_25_gram2129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2129_run0 0 0 1 10 (134874226412755) true).map Grid.toRows)
private def box27686_25_gram2129_right : Option (Grid 12) := box27686_25_gram2129_rightRows.map Grid.ofRows
private theorem box27686_25_gram2129_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2129_run0 0 0 1 10 (134874226412755) true = box27686_25_gram2129_right := by decide +kernel

private def box27686_25_gram2130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2129_left.bind (run row27686Orientation.signs 32 0x98b696759571862176219840974086b996b861a596a3849381939783a6537653984391439043635253714031862184a021a0a94043a7a675a27382735273807387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2130_run0 : Option (Grid 12) := box27686_25_gram2130_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2130_run0_eq : (box27686_25_gram2129_left.bind (run row27686Orientation.signs 32 0x98b696759571862176219840974086b996b861a596a3849381939783a6537653984391439043635253714031862184a021a0a94043a7a675a27382735273807387a175a182a1a471a371a051)) = box27686_25_gram2130_run0 := by decide +kernel

private def box27686_25_gram2130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2130_run0.bind (run row27686Orientation.signs 6 0x98b696759571862176219840))).map Grid.toRows)
private def box27686_25_gram2130_run32 : Option (Grid 12) := box27686_25_gram2130_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2130_run32_eq : (box27686_25_gram2130_run0.bind (run row27686Orientation.signs 6 0x98b696759571862176219840)) = box27686_25_gram2130_run32 := by decide +kernel

private theorem box27686_25_gram2130_run : box27686_25_gram2129_left.bind (run row27686Orientation.signs 38 0x98b696759571862176219840974086b996b861a596a3849381939783a6537653984391439043635253714031862184a021a0a94043a7a675a27382735273807387a175a182a1a471a371a051) = box27686_25_gram2130_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b696759571862176219840974086b996b861a596a3849381939783a6537653984391439043635253714031862184a021a0a94043a7a675a27382735273807387a175a182a1a471a371a051 box27686_25_gram2130_run0_eq (box27686_25_gram2130_run32_eq)

def box27686_25_gram2130 : Tree 12 := .close 38 0x98b696759571862176219840974086b996b861a596a3849381939783a6537653984391439043635253714031862184a021a0a94043a7a675a27382735273807387a175a182a1a471a371a051
private theorem box27686_25_gram2130_checked : box27686_25_gram2130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2129_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2130_run (by decide +kernel)

private def box27686_25_gram2131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2129_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6967561759783b183984387a184a1957197418621762121a086b9b39861a596a38193a2738273a6537653984391436352537184a0a94043a732a7a6755273a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2131_run0 : Option (Grid 12) := box27686_25_gram2131_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2131_run0_eq : (box27686_25_gram2129_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6967561759783b183984387a184a1957197418621762121a086b9b39861a596a38193a2738273a6537653984391436352537184a0a94043a732a7a6755273a073807387a175a1a471a371a051)) = box27686_25_gram2131_run0 := by decide +kernel

private def box27686_25_gram2131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2131_run0.bind (run row27686Orientation.signs 9 0x61b8b19898b6967561759783b183984387a1))).map Grid.toRows)
private def box27686_25_gram2131_run32 : Option (Grid 12) := box27686_25_gram2131_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2131_run32_eq : (box27686_25_gram2131_run0.bind (run row27686Orientation.signs 9 0x61b8b19898b6967561759783b183984387a1)) = box27686_25_gram2131_run32 := by decide +kernel

private theorem box27686_25_gram2131_run : box27686_25_gram2129_right.bind (run row27686Orientation.signs 41 0x61b8b19898b6967561759783b183984387a184a1957197418621762121a086b9b39861a596a38193a2738273a6537653984391436352537184a0a94043a732a7a6755273a073807387a175a1a471a371a051) = box27686_25_gram2131_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61b8b19898b6967561759783b183984387a184a1957197418621762121a086b9b39861a596a38193a2738273a6537653984391436352537184a0a94043a732a7a6755273a073807387a175a1a471a371a051 box27686_25_gram2131_run0_eq (box27686_25_gram2131_run32_eq)

def box27686_25_gram2131 : Tree 12 := .close 41 0x61b8b19898b6967561759783b183984387a184a1957197418621762121a086b9b39861a596a38193a2738273a6537653984391436352537184a0a94043a732a7a6755273a073807387a175a1a471a371a051
private theorem box27686_25_gram2131_checked : box27686_25_gram2131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2129_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2131_run (by decide +kernel)

def box27686_25_gram2129 : Tree 12 := .split 23 0x6372615281935273217391439043503140313270984084a743a787a380a38493a07376536372a371537170313270 1 10 (134874226412755) box27686_25_gram2130 box27686_25_gram2131
private theorem box27686_25_gram2129_checked : box27686_25_gram2129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2128_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2129_run box27686_25_gram2129_left_eq box27686_25_gram2129_right_eq box27686_25_gram2130_checked box27686_25_gram2131_checked

private def box27686_25_gram2132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2128_right.bind (run row27686Orientation.signs 21 0x63728193914332709840213084a743a787a38493a073807376536372a371637153713271973170313270))).map Grid.toRows)
private def box27686_25_gram2132_run0 : Option (Grid 12) := box27686_25_gram2132_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2132_run0_eq : (box27686_25_gram2128_right.bind (run row27686Orientation.signs 21 0x63728193914332709840213084a743a787a38493a073807376536372a371637153713271973170313270)) = box27686_25_gram2132_run0 := by decide +kernel

private theorem box27686_25_gram2132_run : box27686_25_gram2128_right.bind (run row27686Orientation.signs 21 0x63728193914332709840213084a743a787a38493a073807376536372a371637153713271973170313270) = box27686_25_gram2132_run0 :=
  box27686_25_gram2132_run0_eq

private def box27686_25_gram2132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2132_run0 0 0 1 10 (134874226412755) false).map Grid.toRows)
private def box27686_25_gram2132_left : Option (Grid 12) := box27686_25_gram2132_leftRows.map Grid.ofRows
private theorem box27686_25_gram2132_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2132_run0 0 0 1 10 (134874226412755) false = box27686_25_gram2132_left := by decide +kernel

private def box27686_25_gram2132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2132_run0 0 0 1 10 (134874226412755) true).map Grid.toRows)
private def box27686_25_gram2132_right : Option (Grid 12) := box27686_25_gram2132_rightRows.map Grid.ofRows
private theorem box27686_25_gram2132_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2132_run0 0 0 1 10 (134874226412755) true = box27686_25_gram2132_right := by decide +kernel

private def box27686_25_gram2133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2132_left.bind (run row27686Orientation.signs 32 0x409898b696758621762184a0974086b961a596a38193a6537653984395439143904363529571537170515431403184a021a0a94043a7a6759783a27382735273807387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2133_run0 : Option (Grid 12) := box27686_25_gram2133_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2133_run0_eq : (box27686_25_gram2132_left.bind (run row27686Orientation.signs 32 0x409898b696758621762184a0974086b961a596a38193a6537653984395439143904363529571537170515431403184a021a0a94043a7a6759783a27382735273807387a175a154a182a1a471a371a051)) = box27686_25_gram2133_run0 := by decide +kernel

private def box27686_25_gram2133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2133_run0.bind (run row27686Orientation.signs 8 0x409898b696758621762184a0974086b9))).map Grid.toRows)
private def box27686_25_gram2133_run32 : Option (Grid 12) := box27686_25_gram2133_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2133_run32_eq : (box27686_25_gram2133_run0.bind (run row27686Orientation.signs 8 0x409898b696758621762184a0974086b9)) = box27686_25_gram2133_run32 := by decide +kernel

private theorem box27686_25_gram2133_run : box27686_25_gram2132_left.bind (run row27686Orientation.signs 40 0x409898b696758621762184a0974086b961a596a38193a6537653984395439143904363529571537170515431403184a021a0a94043a7a6759783a27382735273807387a175a154a182a1a471a371a051) = box27686_25_gram2133_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b696758621762184a0974086b961a596a38193a6537653984395439143904363529571537170515431403184a021a0a94043a7a6759783a27382735273807387a175a154a182a1a471a371a051 box27686_25_gram2133_run0_eq (box27686_25_gram2133_run32_eq)

def box27686_25_gram2133 : Tree 12 := .close 40 0x409898b696758621762184a0974086b961a596a38193a6537653984395439143904363529571537170515431403184a021a0a94043a7a6759783a27382735273807387a175a154a182a1a471a371a051
private theorem box27686_25_gram2133_checked : box27686_25_gram2133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2132_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2133_run (by decide +kernel)

private def box27686_25_gram2134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2132_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597839843954387a1957197418621762182a021a086b943a761a596a38193a273a65376539843914363525371a451543184a0a94043a732a7a6755273a073807387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2134_run0 : Option (Grid 12) := box27686_25_gram2134_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2134_run0_eq : (box27686_25_gram2132_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597839843954387a1957197418621762182a021a086b943a761a596a38193a273a65376539843914363525371a451543184a0a94043a732a7a6755273a073807387a175a154a182a1a471a371a051)) = box27686_25_gram2134_run0 := by decide +kernel

private def box27686_25_gram2134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2134_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b69675637597839843954387a1957197418621))).map Grid.toRows)
private def box27686_25_gram2134_run32 : Option (Grid 12) := box27686_25_gram2134_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2134_run32_eq : (box27686_25_gram2134_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b69675637597839843954387a1957197418621)) = box27686_25_gram2134_run32 := by decide +kernel

private theorem box27686_25_gram2134_run : box27686_25_gram2132_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b69675637597839843954387a1957197418621762182a021a086b943a761a596a38193a273a65376539843914363525371a451543184a0a94043a732a7a6755273a073807387a175a154a182a1a471a371a051) = box27686_25_gram2134_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b69675637597839843954387a1957197418621762182a021a086b943a761a596a38193a273a65376539843914363525371a451543184a0a94043a732a7a6755273a073807387a175a154a182a1a471a371a051 box27686_25_gram2134_run0_eq (box27686_25_gram2134_run32_eq)

def box27686_25_gram2134 : Tree 12 := .close 45 0x63b996b8b39898b69675637597839843954387a1957197418621762182a021a086b943a761a596a38193a273a65376539843914363525371a451543184a0a94043a732a7a6755273a073807387a175a154a182a1a471a371a051
private theorem box27686_25_gram2134_checked : box27686_25_gram2134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2132_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2134_run (by decide +kernel)

def box27686_25_gram2132 : Tree 12 := .split 21 0x63728193914332709840213084a743a787a38493a073807376536372a371637153713271973170313270 1 10 (134874226412755) box27686_25_gram2133 box27686_25_gram2134
private theorem box27686_25_gram2132_checked : box27686_25_gram2132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2128_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2132_run box27686_25_gram2132_left_eq box27686_25_gram2132_right_eq box27686_25_gram2133_checked box27686_25_gram2134_checked

def box27686_25_gram2128 : Tree 12 := .split 7 0x98408073403184a787a175a1a471 3 7 (84620895400745) box27686_25_gram2129 box27686_25_gram2132
private theorem box27686_25_gram2128_checked : box27686_25_gram2128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2122_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2128_run box27686_25_gram2128_left_eq box27686_25_gram2128_right_eq box27686_25_gram2129_checked box27686_25_gram2132_checked

def box27686_25_gram2122 : Tree 12 := .split 6 0x507375a16371437132717031 1 10 (129203739988456) box27686_25_gram2123 box27686_25_gram2128
private theorem box27686_25_gram2122_checked : box27686_25_gram2122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2121_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2122_run box27686_25_gram2122_left_eq box27686_25_gram2122_right_eq box27686_25_gram2123_checked box27686_25_gram2128_checked

private def box27686_25_gram2135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2121_right.bind (run row27686Orientation.signs 3 0x954154717031))).map Grid.toRows)
private def box27686_25_gram2135_run0 : Option (Grid 12) := box27686_25_gram2135_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2135_run0_eq : (box27686_25_gram2121_right.bind (run row27686Orientation.signs 3 0x954154717031)) = box27686_25_gram2135_run0 := by decide +kernel

private theorem box27686_25_gram2135_run : box27686_25_gram2121_right.bind (run row27686Orientation.signs 3 0x954154717031) = box27686_25_gram2135_run0 :=
  box27686_25_gram2135_run0_eq

private def box27686_25_gram2135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2135_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2135_left : Option (Grid 12) := box27686_25_gram2135_leftRows.map Grid.ofRows
private theorem box27686_25_gram2135_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2135_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2135_left := by decide +kernel

private def box27686_25_gram2135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2135_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2135_right : Option (Grid 12) := box27686_25_gram2135_rightRows.map Grid.ofRows
private theorem box27686_25_gram2135_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2135_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2135_right := by decide +kernel

private def box27686_25_gram2136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2135_left.bind (run row27686Orientation.signs 8 0x403184a743a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram2136_run0 : Option (Grid 12) := box27686_25_gram2136_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2136_run0_eq : (box27686_25_gram2135_left.bind (run row27686Orientation.signs 8 0x403184a743a787a387a175a1a471a371)) = box27686_25_gram2136_run0 := by decide +kernel

private theorem box27686_25_gram2136_run : box27686_25_gram2135_left.bind (run row27686Orientation.signs 8 0x403184a743a787a387a175a1a471a371) = box27686_25_gram2136_run0 :=
  box27686_25_gram2136_run0_eq

private def box27686_25_gram2136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2136_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram2136_left : Option (Grid 12) := box27686_25_gram2136_leftRows.map Grid.ofRows
private theorem box27686_25_gram2136_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2136_run0 0 0 3 7 (84620895400745) false = box27686_25_gram2136_left := by decide +kernel

private def box27686_25_gram2136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2136_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram2136_right : Option (Grid 12) := box27686_25_gram2136_rightRows.map Grid.ofRows
private theorem box27686_25_gram2136_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2136_run0 0 0 3 7 (84620895400745) true = box27686_25_gram2136_right := by decide +kernel

private def box27686_25_gram2137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2136_left.bind (run row27686Orientation.signs 12 0x637276536372984084a087a3a0738073a371537170313270))).map Grid.toRows)
private def box27686_25_gram2137_run0 : Option (Grid 12) := box27686_25_gram2137_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2137_run0_eq : (box27686_25_gram2136_left.bind (run row27686Orientation.signs 12 0x637276536372984084a087a3a0738073a371537170313270)) = box27686_25_gram2137_run0 := by decide +kernel

private theorem box27686_25_gram2137_run : box27686_25_gram2136_left.bind (run row27686Orientation.signs 12 0x637276536372984084a087a3a0738073a371537170313270) = box27686_25_gram2137_run0 :=
  box27686_25_gram2137_run0_eq

private def box27686_25_gram2137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2137_run0 0 0 1 7 (-55487416472573) false).map Grid.toRows)
private def box27686_25_gram2137_left : Option (Grid 12) := box27686_25_gram2137_leftRows.map Grid.ofRows
private theorem box27686_25_gram2137_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2137_run0 0 0 1 7 (-55487416472573) false = box27686_25_gram2137_left := by decide +kernel

private def box27686_25_gram2137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2137_run0 0 0 1 7 (-55487416472573) true).map Grid.toRows)
private def box27686_25_gram2137_right : Option (Grid 12) := box27686_25_gram2137_rightRows.map Grid.ofRows
private theorem box27686_25_gram2137_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2137_run0 0 0 1 7 (-55487416472573) true = box27686_25_gram2137_right := by decide +kernel

private def box27686_25_gram2138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2137_left.bind (run row27686Orientation.signs 32 0x81b6b17686756175b183b162b781b281857187418621762184a0b74086b9b398b09861a5b18498a396a384938193b183b083827321738073a6539143635287a132a03270a940b39843a7a67581935273a0737653984391439043a07275a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram2138_run0 : Option (Grid 12) := box27686_25_gram2138_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2138_run0_eq : (box27686_25_gram2137_left.bind (run row27686Orientation.signs 32 0x81b6b17686756175b183b162b781b281857187418621762184a0b74086b9b398b09861a5b18498a396a384938193b183b083827321738073a6539143635287a132a03270a940b39843a7a67581935273a0737653984391439043a07275a1a4718471a3716371537143717031)) = box27686_25_gram2138_run0 := by decide +kernel

private def box27686_25_gram2138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2138_run0.bind (run row27686Orientation.signs 22 0x81b6b17686756175b183b162b781b281857187418621762184a0b74086b9b398b09861a5b18498a396a38493))).map Grid.toRows)
private def box27686_25_gram2138_run32 : Option (Grid 12) := box27686_25_gram2138_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2138_run32_eq : (box27686_25_gram2138_run0.bind (run row27686Orientation.signs 22 0x81b6b17686756175b183b162b781b281857187418621762184a0b74086b9b398b09861a5b18498a396a38493)) = box27686_25_gram2138_run32 := by decide +kernel

private theorem box27686_25_gram2138_run : box27686_25_gram2137_left.bind (run row27686Orientation.signs 54 0x81b6b17686756175b183b162b781b281857187418621762184a0b74086b9b398b09861a5b18498a396a384938193b183b083827321738073a6539143635287a132a03270a940b39843a7a67581935273a0737653984391439043a07275a1a4718471a3716371537143717031) = box27686_25_gram2138_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x81b6b17686756175b183b162b781b281857187418621762184a0b74086b9b398b09861a5b18498a396a384938193b183b083827321738073a6539143635287a132a03270a940b39843a7a67581935273a0737653984391439043a07275a1a4718471a3716371537143717031 box27686_25_gram2138_run0_eq (box27686_25_gram2138_run32_eq)

def box27686_25_gram2138 : Tree 12 := .close 54 0x81b6b17686756175b183b162b781b281857187418621762184a0b74086b9b398b09861a5b18498a396a384938193b183b083827321738073a6539143635287a132a03270a940b39843a7a67581935273a0737653984391439043a07275a1a4718471a3716371537143717031
private theorem box27686_25_gram2138_checked : box27686_25_gram2138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2137_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2138_run (by decide +kernel)

private def box27686_25_gram2139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2137_right.bind (run row27686Orientation.signs 31 0x98b6967597839843957197318621762184a061a5827321738073a6539143635287a15371327043a781935273a0739143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram2139_run0 : Option (Grid 12) := box27686_25_gram2139_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2139_run0_eq : (box27686_25_gram2137_right.bind (run row27686Orientation.signs 31 0x98b6967597839843957197318621762184a061a5827321738073a6539143635287a15371327043a781935273a0739143a07275a1a471a371537143717031)) = box27686_25_gram2139_run0 := by decide +kernel

private theorem box27686_25_gram2139_run : box27686_25_gram2137_right.bind (run row27686Orientation.signs 31 0x98b6967597839843957197318621762184a061a5827321738073a6539143635287a15371327043a781935273a0739143a07275a1a471a371537143717031) = box27686_25_gram2139_run0 :=
  box27686_25_gram2139_run0_eq

def box27686_25_gram2139 : Tree 12 := .close 31 0x98b6967597839843957197318621762184a061a5827321738073a6539143635287a15371327043a781935273a0739143a07275a1a471a371537143717031
private theorem box27686_25_gram2139_checked : box27686_25_gram2139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2137_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2139_run (by decide +kernel)

def box27686_25_gram2137 : Tree 12 := .split 12 0x637276536372984084a087a3a0738073a371537170313270 1 7 (-55487416472573) box27686_25_gram2138 box27686_25_gram2139
private theorem box27686_25_gram2137_checked : box27686_25_gram2137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2136_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2137_run box27686_25_gram2137_left_eq box27686_25_gram2137_right_eq box27686_25_gram2138_checked box27686_25_gram2139_checked

private def box27686_25_gram2140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2136_right.bind (run row27686Orientation.signs 17 0x637276538493819391436372403184a03270984043a787a3a0738073a37153717031))).map Grid.toRows)
private def box27686_25_gram2140_run0 : Option (Grid 12) := box27686_25_gram2140_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2140_run0_eq : (box27686_25_gram2136_right.bind (run row27686Orientation.signs 17 0x637276538493819391436372403184a03270984043a787a3a0738073a37153717031)) = box27686_25_gram2140_run0 := by decide +kernel

private theorem box27686_25_gram2140_run : box27686_25_gram2136_right.bind (run row27686Orientation.signs 17 0x637276538493819391436372403184a03270984043a787a3a0738073a37153717031) = box27686_25_gram2140_run0 :=
  box27686_25_gram2140_run0_eq

private def box27686_25_gram2140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2140_run0 0 0 1 7 (-55487416472573) false).map Grid.toRows)
private def box27686_25_gram2140_left : Option (Grid 12) := box27686_25_gram2140_leftRows.map Grid.ofRows
private theorem box27686_25_gram2140_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2140_run0 0 0 1 7 (-55487416472573) false = box27686_25_gram2140_left := by decide +kernel

private def box27686_25_gram2140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2140_run0 0 0 1 7 (-55487416472573) true).map Grid.toRows)
private def box27686_25_gram2140_right : Option (Grid 12) := box27686_25_gram2140_rightRows.map Grid.ofRows
private theorem box27686_25_gram2140_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2140_run0 0 0 1 7 (-55487416472573) true = box27686_25_gram2140_right := by decide +kernel

private def box27686_25_gram2141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2140_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a38193b183b08382732173a653984391438043635287a1403184a032a03270a940b39843a7a67581935273a0738073984391439043a07287a175a1a4718471a37163715371437132717031))).map Grid.toRows)
private def box27686_25_gram2141_run0 : Option (Grid 12) := box27686_25_gram2141_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2141_run0_eq : (box27686_25_gram2140_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a38193b183b08382732173a653984391438043635287a1403184a032a03270a940b39843a7a67581935273a0738073984391439043a07287a175a1a4718471a37163715371437132717031)) = box27686_25_gram2141_run0 := by decide +kernel

private def box27686_25_gram2141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2141_run0.bind (run row27686Orientation.signs 23 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a38193b183b08382732173))).map Grid.toRows)
private def box27686_25_gram2141_run32 : Option (Grid 12) := box27686_25_gram2141_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2141_run32_eq : (box27686_25_gram2141_run0.bind (run row27686Orientation.signs 23 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a38193b183b08382732173)) = box27686_25_gram2141_run32 := by decide +kernel

private theorem box27686_25_gram2141_run : box27686_25_gram2140_left.bind (run row27686Orientation.signs 55 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a38193b183b08382732173a653984391438043635287a1403184a032a03270a940b39843a7a67581935273a0738073984391439043a07287a175a1a4718471a37163715371437132717031) = box27686_25_gram2141_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a38193b183b08382732173a653984391438043635287a1403184a032a03270a940b39843a7a67581935273a0738073984391439043a07287a175a1a4718471a37163715371437132717031 box27686_25_gram2141_run0_eq (box27686_25_gram2141_run32_eq)

def box27686_25_gram2141 : Tree 12 := .close 55 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a38193b183b08382732173a653984391438043635287a1403184a032a03270a940b39843a7a67581935273a0738073984391439043a07287a175a1a4718471a37163715371437132717031
private theorem box27686_25_gram2141_checked : box27686_25_gram2141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2140_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2141_run (by decide +kernel)

private def box27686_25_gram2142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2140_right.bind (run row27686Orientation.signs 32 0x409898b6967586759783984387a1957185719741762184a0861061a5819321738073a653984391436352327043a732a787a35273a0737653a072607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram2142_run0 : Option (Grid 12) := box27686_25_gram2142_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2142_run0_eq : (box27686_25_gram2140_right.bind (run row27686Orientation.signs 32 0x409898b6967586759783984387a1957185719741762184a0861061a5819321738073a653984391436352327043a732a787a35273a0737653a072607275a1a471a371537143717031)) = box27686_25_gram2142_run0 := by decide +kernel

private def box27686_25_gram2142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2142_run0.bind (run row27686Orientation.signs 4 0x409898b696758675))).map Grid.toRows)
private def box27686_25_gram2142_run32 : Option (Grid 12) := box27686_25_gram2142_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2142_run32_eq : (box27686_25_gram2142_run0.bind (run row27686Orientation.signs 4 0x409898b696758675)) = box27686_25_gram2142_run32 := by decide +kernel

private theorem box27686_25_gram2142_run : box27686_25_gram2140_right.bind (run row27686Orientation.signs 36 0x409898b6967586759783984387a1957185719741762184a0861061a5819321738073a653984391436352327043a732a787a35273a0737653a072607275a1a471a371537143717031) = box27686_25_gram2142_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x409898b6967586759783984387a1957185719741762184a0861061a5819321738073a653984391436352327043a732a787a35273a0737653a072607275a1a471a371537143717031 box27686_25_gram2142_run0_eq (box27686_25_gram2142_run32_eq)

def box27686_25_gram2142 : Tree 12 := .close 36 0x409898b6967586759783984387a1957185719741762184a0861061a5819321738073a653984391436352327043a732a787a35273a0737653a072607275a1a471a371537143717031
private theorem box27686_25_gram2142_checked : box27686_25_gram2142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2140_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2142_run (by decide +kernel)

def box27686_25_gram2140 : Tree 12 := .split 17 0x637276538493819391436372403184a03270984043a787a3a0738073a37153717031 1 7 (-55487416472573) box27686_25_gram2141 box27686_25_gram2142
private theorem box27686_25_gram2140_checked : box27686_25_gram2140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2136_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2140_run box27686_25_gram2140_left_eq box27686_25_gram2140_right_eq box27686_25_gram2141_checked box27686_25_gram2142_checked

def box27686_25_gram2136 : Tree 12 := .split 8 0x403184a743a787a387a175a1a471a371 3 7 (84620895400745) box27686_25_gram2137 box27686_25_gram2140
private theorem box27686_25_gram2136_checked : box27686_25_gram2136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2135_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2136_run box27686_25_gram2136_left_eq box27686_25_gram2136_right_eq box27686_25_gram2137_checked box27686_25_gram2140_checked

private def box27686_25_gram2143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2135_right.bind (run row27686Orientation.signs 7 0x5073547143a775a182a1a471a371))).map Grid.toRows)
private def box27686_25_gram2143_run0 : Option (Grid 12) := box27686_25_gram2143_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2143_run0_eq : (box27686_25_gram2135_right.bind (run row27686Orientation.signs 7 0x5073547143a775a182a1a471a371)) = box27686_25_gram2143_run0 := by decide +kernel

private theorem box27686_25_gram2143_run : box27686_25_gram2135_right.bind (run row27686Orientation.signs 7 0x5073547143a775a182a1a471a371) = box27686_25_gram2143_run0 :=
  box27686_25_gram2143_run0_eq

private def box27686_25_gram2143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2143_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram2143_left : Option (Grid 12) := box27686_25_gram2143_leftRows.map Grid.ofRows
private theorem box27686_25_gram2143_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2143_run0 0 0 3 7 (84620895400745) false = box27686_25_gram2143_left := by decide +kernel

private def box27686_25_gram2143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2143_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram2143_right : Option (Grid 12) := box27686_25_gram2143_rightRows.map Grid.ofRows
private theorem box27686_25_gram2143_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2143_run0 0 0 3 7 (84620895400745) true = box27686_25_gram2143_right := by decide +kernel

private def box27686_25_gram2144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2143_left.bind (run row27686Orientation.signs 32 0x862186b996b898b66175967182618621762186b99675617596717621984061a5807387a18471a62184a061a584938193a65376536352973198a0a940a273827352732173807395439143904363729571a051973150314031327043a732a787a3765391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram2144_run0 : Option (Grid 12) := box27686_25_gram2144_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2144_run0_eq : (box27686_25_gram2143_left.bind (run row27686Orientation.signs 32 0x862186b996b898b66175967182618621762186b99675617596717621984061a5807387a18471a62184a061a584938193a65376536352973198a0a940a273827352732173807395439143904363729571a051973150314031327043a732a787a3765391436372a072a3715371437170313270)) = box27686_25_gram2144_run0 := by decide +kernel

private def box27686_25_gram2144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2144_run0.bind (run row27686Orientation.signs 25 0x862186b996b898b66175967182618621762186b99675617596717621984061a5807387a18471a62184a061a584938193a653))).map Grid.toRows)
private def box27686_25_gram2144_run32 : Option (Grid 12) := box27686_25_gram2144_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2144_run32_eq : (box27686_25_gram2144_run0.bind (run row27686Orientation.signs 25 0x862186b996b898b66175967182618621762186b99675617596717621984061a5807387a18471a62184a061a584938193a653)) = box27686_25_gram2144_run32 := by decide +kernel

private theorem box27686_25_gram2144_run : box27686_25_gram2143_left.bind (run row27686Orientation.signs 57 0x862186b996b898b66175967182618621762186b99675617596717621984061a5807387a18471a62184a061a584938193a65376536352973198a0a940a273827352732173807395439143904363729571a051973150314031327043a732a787a3765391436372a072a3715371437170313270) = box27686_25_gram2144_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x862186b996b898b66175967182618621762186b99675617596717621984061a5807387a18471a62184a061a584938193a65376536352973198a0a940a273827352732173807395439143904363729571a051973150314031327043a732a787a3765391436372a072a3715371437170313270 box27686_25_gram2144_run0_eq (box27686_25_gram2144_run32_eq)

def box27686_25_gram2144 : Tree 12 := .close 57 0x862186b996b898b66175967182618621762186b99675617596717621984061a5807387a18471a62184a061a584938193a65376536352973198a0a940a273827352732173807395439143904363729571a051973150314031327043a732a787a3765391436372a072a3715371437170313270
private theorem box27686_25_gram2144_checked : box27686_25_gram2144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2143_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2144_run (by decide +kernel)

private def box27686_25_gram2145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2143_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b89675617586217621984061a5a62161a584938193a65363529571973198a084a0a94021308493a2738273527380739543914363729571a051973150314031327043a732a787a3765391436372a072a371537170313270))).map Grid.toRows)
private def box27686_25_gram2145_run0 : Option (Grid 12) := box27686_25_gram2145_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2145_run0_eq : (box27686_25_gram2143_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b89675617586217621984061a5a62161a584938193a65363529571973198a084a0a94021308493a2738273527380739543914363729571a051973150314031327043a732a787a3765391436372a072a371537170313270)) = box27686_25_gram2145_run0 := by decide +kernel

private def box27686_25_gram2145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2145_run0.bind (run row27686Orientation.signs 18 0x96b898b696718621762186b996b89675617586217621984061a5a62161a584938193a653))).map Grid.toRows)
private def box27686_25_gram2145_run32 : Option (Grid 12) := box27686_25_gram2145_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2145_run32_eq : (box27686_25_gram2145_run0.bind (run row27686Orientation.signs 18 0x96b898b696718621762186b996b89675617586217621984061a5a62161a584938193a653)) = box27686_25_gram2145_run32 := by decide +kernel

private theorem box27686_25_gram2145_run : box27686_25_gram2143_right.bind (run row27686Orientation.signs 50 0x96b898b696718621762186b996b89675617586217621984061a5a62161a584938193a65363529571973198a084a0a94021308493a2738273527380739543914363729571a051973150314031327043a732a787a3765391436372a072a371537170313270) = box27686_25_gram2145_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x96b898b696718621762186b996b89675617586217621984061a5a62161a584938193a65363529571973198a084a0a94021308493a2738273527380739543914363729571a051973150314031327043a732a787a3765391436372a072a371537170313270 box27686_25_gram2145_run0_eq (box27686_25_gram2145_run32_eq)

def box27686_25_gram2145 : Tree 12 := .close 50 0x96b898b696718621762186b996b89675617586217621984061a5a62161a584938193a65363529571973198a084a0a94021308493a2738273527380739543914363729571a051973150314031327043a732a787a3765391436372a072a371537170313270
private theorem box27686_25_gram2145_checked : box27686_25_gram2145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2143_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2145_run (by decide +kernel)

def box27686_25_gram2143 : Tree 12 := .split 7 0x5073547143a775a182a1a471a371 3 7 (84620895400745) box27686_25_gram2144 box27686_25_gram2145
private theorem box27686_25_gram2143_checked : box27686_25_gram2143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2135_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2143_run box27686_25_gram2143_left_eq box27686_25_gram2143_right_eq box27686_25_gram2144_checked box27686_25_gram2145_checked

def box27686_25_gram2135 : Tree 12 := .split 3 0x954154717031 1 10 (129203739988456) box27686_25_gram2136 box27686_25_gram2143
private theorem box27686_25_gram2135_checked : box27686_25_gram2135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2121_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2135_run box27686_25_gram2135_left_eq box27686_25_gram2135_right_eq box27686_25_gram2136_checked box27686_25_gram2143_checked

def box27686_25_gram2121 : Tree 12 := .split 0 0x0 1 7 (-61157902896872) box27686_25_gram2122 box27686_25_gram2135
theorem box27686_25_gram2121_checked : box27686_25_gram2121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2103_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2121_run box27686_25_gram2121_left_eq box27686_25_gram2121_right_eq box27686_25_gram2122_checked box27686_25_gram2135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
