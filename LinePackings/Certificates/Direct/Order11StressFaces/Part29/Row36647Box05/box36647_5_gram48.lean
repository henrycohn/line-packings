module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram47_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_5_gram48_run0 : Option (Grid 11) := box36647_5_gram48_run0Rows.map Grid.ofRows
private theorem box36647_5_gram48_run0_eq : (box36647_5_gram47_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_5_gram48_run0 := by decide +kernel

private theorem box36647_5_gram48_run : box36647_5_gram47_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_5_gram48_run0 :=
  box36647_5_gram48_run0_eq

private def box36647_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram48_run0 0 0 5 6 (43582074770383) false).map Grid.toRows)
private def box36647_5_gram48_left : Option (Grid 11) := box36647_5_gram48_leftRows.map Grid.ofRows
private theorem box36647_5_gram48_left_eq : splitChild? row36647Orientation.signs box36647_5_gram48_run0 0 0 5 6 (43582074770383) false = box36647_5_gram48_left := by decide +kernel

private def box36647_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram48_run0 0 0 5 6 (43582074770383) true).map Grid.toRows)
private def box36647_5_gram48_right : Option (Grid 11) := box36647_5_gram48_rightRows.map Grid.ofRows
private theorem box36647_5_gram48_right_eq : splitChild? row36647Orientation.signs box36647_5_gram48_run0 0 0 5 6 (43582074770383) true = box36647_5_gram48_right := by decide +kernel

private def box36647_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram48_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a261a5a2659564))).map Grid.toRows)
private def box36647_5_gram49_run0 : Option (Grid 11) := box36647_5_gram49_run0Rows.map Grid.ofRows
private theorem box36647_5_gram49_run0_eq : (box36647_5_gram48_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a261a5a2659564)) = box36647_5_gram49_run0 := by decide +kernel

private theorem box36647_5_gram49_run : box36647_5_gram48_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a261a5a2659564) = box36647_5_gram49_run0 :=
  box36647_5_gram49_run0_eq

private def box36647_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram49_run0 0 0 4 5 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram49_left : Option (Grid 11) := box36647_5_gram49_leftRows.map Grid.ofRows
private theorem box36647_5_gram49_left_eq : splitChild? row36647Orientation.signs box36647_5_gram49_run0 0 0 4 5 (69117883029706) false = box36647_5_gram49_left := by decide +kernel

private def box36647_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram49_run0 0 0 4 5 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram49_right : Option (Grid 11) := box36647_5_gram49_rightRows.map Grid.ofRows
private theorem box36647_5_gram49_right_eq : splitChild? row36647Orientation.signs box36647_5_gram49_run0 0 0 4 5 (69117883029706) true = box36647_5_gram49_right := by decide +kernel

private def box36647_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram49_left.bind (run row36647Orientation.signs 8 0x3210312032104265a4526451425131202165615421a661949154))).map Grid.toRows)
private def box36647_5_gram50_run0 : Option (Grid 11) := box36647_5_gram50_run0Rows.map Grid.ofRows
private theorem box36647_5_gram50_run0_eq : (box36647_5_gram49_left.bind (run row36647Orientation.signs 8 0x3210312032104265a4526451425131202165615421a661949154)) = box36647_5_gram50_run0 := by decide +kernel

private def box36647_5_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram50_run0.bind (run row36647Orientation.signs 5 0x3210312032104265a452))).map Grid.toRows)
private def box36647_5_gram50_run8 : Option (Grid 11) := box36647_5_gram50_run8Rows.map Grid.ofRows
private theorem box36647_5_gram50_run8_eq : (box36647_5_gram50_run0.bind (run row36647Orientation.signs 5 0x3210312032104265a452)) = box36647_5_gram50_run8 := by decide +kernel

private theorem box36647_5_gram50_run : box36647_5_gram49_left.bind (run row36647Orientation.signs 13 0x3210312032104265a4526451425131202165615421a661949154) = box36647_5_gram50_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x3210312032104265a4526451425131202165615421a661949154 box36647_5_gram50_run0_eq (box36647_5_gram50_run8_eq)

private def box36647_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram50_run8 0 0 4 6 (-172682278150963) false).map Grid.toRows)
private def box36647_5_gram50_left : Option (Grid 11) := box36647_5_gram50_leftRows.map Grid.ofRows
private theorem box36647_5_gram50_left_eq : splitChild? row36647Orientation.signs box36647_5_gram50_run8 0 0 4 6 (-172682278150963) false = box36647_5_gram50_left := by decide +kernel

private def box36647_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram50_run8 0 0 4 6 (-172682278150963) true).map Grid.toRows)
private def box36647_5_gram50_right : Option (Grid 11) := box36647_5_gram50_rightRows.map Grid.ofRows
private theorem box36647_5_gram50_right_eq : splitChild? row36647Orientation.signs box36647_5_gram50_run8 0 0 4 6 (-172682278150963) true = box36647_5_gram50_right := by decide +kernel

private def box36647_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram50_left.bind (run row36647Orientation.signs 8 0x9864a06260a1904192a682a686a4a964a0626052405150217495a465a1652165869495646154))).map Grid.toRows)
private def box36647_5_gram51_run0 : Option (Grid 11) := box36647_5_gram51_run0Rows.map Grid.ofRows
private theorem box36647_5_gram51_run0_eq : (box36647_5_gram50_left.bind (run row36647Orientation.signs 8 0x9864a06260a1904192a682a686a4a964a0626052405150217495a465a1652165869495646154)) = box36647_5_gram51_run0 := by decide +kernel

private def box36647_5_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram51_run0.bind (run row36647Orientation.signs 8 0x9864a06260a1904192a682a686a4a964a06260524051))).map Grid.toRows)
private def box36647_5_gram51_run8 : Option (Grid 11) := box36647_5_gram51_run8Rows.map Grid.ofRows
private theorem box36647_5_gram51_run8_eq : (box36647_5_gram51_run0.bind (run row36647Orientation.signs 8 0x9864a06260a1904192a682a686a4a964a06260524051)) = box36647_5_gram51_run8 := by decide +kernel

private def box36647_5_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram51_run8.bind (run row36647Orientation.signs 3 0x9864a06260a1))).map Grid.toRows)
private def box36647_5_gram51_run16 : Option (Grid 11) := box36647_5_gram51_run16Rows.map Grid.ofRows
private theorem box36647_5_gram51_run16_eq : (box36647_5_gram51_run8.bind (run row36647Orientation.signs 3 0x9864a06260a1)) = box36647_5_gram51_run16 := by decide +kernel

private theorem box36647_5_gram51_run : box36647_5_gram50_left.bind (run row36647Orientation.signs 19 0x9864a06260a1904192a682a686a4a964a0626052405150217495a465a1652165869495646154) = box36647_5_gram51_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x9864a06260a1904192a682a686a4a964a0626052405150217495a465a1652165869495646154 box36647_5_gram51_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x9864a06260a1904192a682a686a4a964a06260524051 box36647_5_gram51_run8_eq (box36647_5_gram51_run16_eq))

private def box36647_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram51_run16 0 0 4 5 (56349978900044) false).map Grid.toRows)
private def box36647_5_gram51_left : Option (Grid 11) := box36647_5_gram51_leftRows.map Grid.ofRows
private theorem box36647_5_gram51_left_eq : splitChild? row36647Orientation.signs box36647_5_gram51_run16 0 0 4 5 (56349978900044) false = box36647_5_gram51_left := by decide +kernel

private def box36647_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram51_run16 0 0 4 5 (56349978900044) true).map Grid.toRows)
private def box36647_5_gram51_right : Option (Grid 11) := box36647_5_gram51_rightRows.map Grid.ofRows
private theorem box36647_5_gram51_right_eq : splitChild? row36647Orientation.signs box36647_5_gram51_run16 0 0 4 5 (56349978900044) true = box36647_5_gram51_right := by decide +kernel

private def box36647_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram51_left.bind (run row36647Orientation.signs 8 0xa09880739072a0629842874290a170a160a19254725491547154708382737492a062605287428041502182a981a6a7654265a165216595647654925472546154749242514051))).map Grid.toRows)
private def box36647_5_gram52_run0 : Option (Grid 11) := box36647_5_gram52_run0Rows.map Grid.ofRows
private theorem box36647_5_gram52_run0_eq : (box36647_5_gram51_left.bind (run row36647Orientation.signs 8 0xa09880739072a0629842874290a170a160a19254725491547154708382737492a062605287428041502182a981a6a7654265a165216595647654925472546154749242514051)) = box36647_5_gram52_run0 := by decide +kernel

private def box36647_5_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram52_run0.bind (run row36647Orientation.signs 8 0xa09880739072a0629842874290a170a160a19254725491547154708382737492a062605287428041502182a981a6a7654265a1652165))).map Grid.toRows)
private def box36647_5_gram52_run8 : Option (Grid 11) := box36647_5_gram52_run8Rows.map Grid.ofRows
private theorem box36647_5_gram52_run8_eq : (box36647_5_gram52_run0.bind (run row36647Orientation.signs 8 0xa09880739072a0629842874290a170a160a19254725491547154708382737492a062605287428041502182a981a6a7654265a1652165)) = box36647_5_gram52_run8 := by decide +kernel

private def box36647_5_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram52_run8.bind (run row36647Orientation.signs 8 0xa09880739072a0629842874290a170a160a19254725491547154708382737492a06260528742))).map Grid.toRows)
private def box36647_5_gram52_run16 : Option (Grid 11) := box36647_5_gram52_run16Rows.map Grid.ofRows
private theorem box36647_5_gram52_run16_eq : (box36647_5_gram52_run8.bind (run row36647Orientation.signs 8 0xa09880739072a0629842874290a170a160a19254725491547154708382737492a06260528742)) = box36647_5_gram52_run16 := by decide +kernel

private def box36647_5_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram52_run16.bind (run row36647Orientation.signs 8 0xa09880739072a0629842874290a170a160a192547254))).map Grid.toRows)
private def box36647_5_gram52_run24 : Option (Grid 11) := box36647_5_gram52_run24Rows.map Grid.ofRows
private theorem box36647_5_gram52_run24_eq : (box36647_5_gram52_run16.bind (run row36647Orientation.signs 8 0xa09880739072a0629842874290a170a160a192547254)) = box36647_5_gram52_run24 := by decide +kernel

private def box36647_5_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram52_run24.bind (run row36647Orientation.signs 3 0xa09880739072))).map Grid.toRows)
private def box36647_5_gram52_run32 : Option (Grid 11) := box36647_5_gram52_run32Rows.map Grid.ofRows
private theorem box36647_5_gram52_run32_eq : (box36647_5_gram52_run24.bind (run row36647Orientation.signs 3 0xa09880739072)) = box36647_5_gram52_run32 := by decide +kernel

private theorem box36647_5_gram52_run : box36647_5_gram51_left.bind (run row36647Orientation.signs 35 0xa09880739072a0629842874290a170a160a19254725491547154708382737492a062605287428041502182a981a6a7654265a165216595647654925472546154749242514051) = box36647_5_gram52_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0xa09880739072a0629842874290a170a160a19254725491547154708382737492a062605287428041502182a981a6a7654265a165216595647654925472546154749242514051 box36647_5_gram52_run0_eq (run_from_eq row36647Orientation.signs 8 19 0xa09880739072a0629842874290a170a160a19254725491547154708382737492a062605287428041502182a981a6a7654265a1652165 box36647_5_gram52_run8_eq (run_from_eq row36647Orientation.signs 8 11 0xa09880739072a0629842874290a170a160a19254725491547154708382737492a06260528742 box36647_5_gram52_run16_eq (run_from_eq row36647Orientation.signs 8 3 0xa09880739072a0629842874290a170a160a192547254 box36647_5_gram52_run24_eq (box36647_5_gram52_run32_eq))))

def box36647_5_gram52 : Tree 11 := .close 35 0xa09880739072a0629842874290a170a160a19254725491547154708382737492a062605287428041502182a981a6a7654265a165216595647654925472546154749242514051
private theorem box36647_5_gram52_checked : box36647_5_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram52_run (by decide +kernel)

private def box36647_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram51_right.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a0626052874270a1a751605140518041502182a981a6a765a46592654265a16571652165956476547254715461547492a06260a14251))).map Grid.toRows)
private def box36647_5_gram53_run0 : Option (Grid 11) := box36647_5_gram53_run0Rows.map Grid.ofRows
private theorem box36647_5_gram53_run0_eq : (box36647_5_gram51_right.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a0626052874270a1a751605140518041502182a981a6a765a46592654265a16571652165956476547254715461547492a06260a14251)) = box36647_5_gram53_run0 := by decide +kernel

private def box36647_5_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram53_run0.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a0626052874270a1a751605140518041502182a981a6a765a46592654265a165716521659564))).map Grid.toRows)
private def box36647_5_gram53_run8 : Option (Grid 11) := box36647_5_gram53_run8Rows.map Grid.ofRows
private theorem box36647_5_gram53_run8_eq : (box36647_5_gram53_run0.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a0626052874270a1a751605140518041502182a981a6a765a46592654265a165716521659564)) = box36647_5_gram53_run8 := by decide +kernel

private def box36647_5_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram53_run8.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a0626052874270a1a751605140518041502182a981a6))).map Grid.toRows)
private def box36647_5_gram53_run16 : Option (Grid 11) := box36647_5_gram53_run16Rows.map Grid.ofRows
private theorem box36647_5_gram53_run16_eq : (box36647_5_gram53_run8.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a0626052874270a1a751605140518041502182a981a6)) = box36647_5_gram53_run16 := by decide +kernel

private def box36647_5_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram53_run16.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a06260528742))).map Grid.toRows)
private def box36647_5_gram53_run24 : Option (Grid 11) := box36647_5_gram53_run24Rows.map Grid.ofRows
private theorem box36647_5_gram53_run24_eq : (box36647_5_gram53_run16.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a06260528742)) = box36647_5_gram53_run24 := by decide +kernel

private theorem box36647_5_gram53_run : box36647_5_gram51_right.bind (run row36647Orientation.signs 32 0x804140a881a686a48073a0626052874270a1a751605140518041502182a981a6a765a46592654265a16571652165956476547254715461547492a06260a14251) = box36647_5_gram53_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x804140a881a686a48073a0626052874270a1a751605140518041502182a981a6a765a46592654265a16571652165956476547254715461547492a06260a14251 box36647_5_gram53_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x804140a881a686a48073a0626052874270a1a751605140518041502182a981a6a765a46592654265a165716521659564 box36647_5_gram53_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x804140a881a686a48073a0626052874270a1a751605140518041502182a981a6 box36647_5_gram53_run16_eq (box36647_5_gram53_run24_eq)))

def box36647_5_gram53 : Tree 11 := .close 32 0x804140a881a686a48073a0626052874270a1a751605140518041502182a981a6a765a46592654265a16571652165956476547254715461547492a06260a14251
private theorem box36647_5_gram53_checked : box36647_5_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram53_run (by decide +kernel)

def box36647_5_gram51 : Tree 11 := .split 19 0x9864a06260a1904192a682a686a4a964a0626052405150217495a465a1652165869495646154 4 5 (56349978900044) box36647_5_gram52 box36647_5_gram53
private theorem box36647_5_gram51_checked : box36647_5_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram51_run box36647_5_gram51_left_eq box36647_5_gram51_right_eq box36647_5_gram52_checked box36647_5_gram53_checked

private def box36647_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram50_right.bind (run row36647Orientation.signs 8 0xa371a761a361a7516351763163203120539795743274765472547154749293726052934254616451925142519541502143a8a4654265a1652165916491546154a4625461))).map Grid.toRows)
private def box36647_5_gram54_run0 : Option (Grid 11) := box36647_5_gram54_run0Rows.map Grid.ofRows
private theorem box36647_5_gram54_run0_eq : (box36647_5_gram50_right.bind (run row36647Orientation.signs 8 0xa371a761a361a7516351763163203120539795743274765472547154749293726052934254616451925142519541502143a8a4654265a1652165916491546154a4625461)) = box36647_5_gram54_run0 := by decide +kernel

private def box36647_5_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram54_run0.bind (run row36647Orientation.signs 8 0xa371a761a361a7516351763163203120539795743274765472547154749293726052934254616451925142519541502143a8a465))).map Grid.toRows)
private def box36647_5_gram54_run8 : Option (Grid 11) := box36647_5_gram54_run8Rows.map Grid.ofRows
private theorem box36647_5_gram54_run8_eq : (box36647_5_gram54_run0.bind (run row36647Orientation.signs 8 0xa371a761a361a7516351763163203120539795743274765472547154749293726052934254616451925142519541502143a8a465)) = box36647_5_gram54_run8 := by decide +kernel

private def box36647_5_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram54_run8.bind (run row36647Orientation.signs 8 0xa371a761a361a75163517631632031205397957432747654725471547492937260529342))).map Grid.toRows)
private def box36647_5_gram54_run16 : Option (Grid 11) := box36647_5_gram54_run16Rows.map Grid.ofRows
private theorem box36647_5_gram54_run16_eq : (box36647_5_gram54_run8.bind (run row36647Orientation.signs 8 0xa371a761a361a75163517631632031205397957432747654725471547492937260529342)) = box36647_5_gram54_run16 := by decide +kernel

private def box36647_5_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram54_run16.bind (run row36647Orientation.signs 8 0xa371a761a361a751635176316320312053979574))).map Grid.toRows)
private def box36647_5_gram54_run24 : Option (Grid 11) := box36647_5_gram54_run24Rows.map Grid.ofRows
private theorem box36647_5_gram54_run24_eq : (box36647_5_gram54_run16.bind (run row36647Orientation.signs 8 0xa371a761a361a751635176316320312053979574)) = box36647_5_gram54_run24 := by decide +kernel

private def box36647_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram54_run24.bind (run row36647Orientation.signs 2 0xa371a761))).map Grid.toRows)
private def box36647_5_gram54_run32 : Option (Grid 11) := box36647_5_gram54_run32Rows.map Grid.ofRows
private theorem box36647_5_gram54_run32_eq : (box36647_5_gram54_run24.bind (run row36647Orientation.signs 2 0xa371a761)) = box36647_5_gram54_run32 := by decide +kernel

private theorem box36647_5_gram54_run : box36647_5_gram50_right.bind (run row36647Orientation.signs 34 0xa371a761a361a7516351763163203120539795743274765472547154749293726052934254616451925142519541502143a8a4654265a1652165916491546154a4625461) = box36647_5_gram54_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0xa371a761a361a7516351763163203120539795743274765472547154749293726052934254616451925142519541502143a8a4654265a1652165916491546154a4625461 box36647_5_gram54_run0_eq (run_from_eq row36647Orientation.signs 8 18 0xa371a761a361a7516351763163203120539795743274765472547154749293726052934254616451925142519541502143a8a465 box36647_5_gram54_run8_eq (run_from_eq row36647Orientation.signs 8 10 0xa371a761a361a75163517631632031205397957432747654725471547492937260529342 box36647_5_gram54_run16_eq (run_from_eq row36647Orientation.signs 8 2 0xa371a761a361a751635176316320312053979574 box36647_5_gram54_run24_eq (box36647_5_gram54_run32_eq))))

def box36647_5_gram54 : Tree 11 := .close 34 0xa371a761a361a7516351763163203120539795743274765472547154749293726052934254616451925142519541502143a8a4654265a1652165916491546154a4625461
private theorem box36647_5_gram54_checked : box36647_5_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram54_run (by decide +kernel)

def box36647_5_gram50 : Tree 11 := .split 13 0x3210312032104265a4526451425131202165615421a661949154 4 6 (-172682278150963) box36647_5_gram51 box36647_5_gram54
private theorem box36647_5_gram50_checked : box36647_5_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram50_run box36647_5_gram50_left_eq box36647_5_gram50_right_eq box36647_5_gram51_checked box36647_5_gram54_checked

private def box36647_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram49_right.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265a16521658694986495646154a0629062a4526052a961645142515021a965a165216586949154615421a6619495649154))).map Grid.toRows)
private def box36647_5_gram55_run0 : Option (Grid 11) := box36647_5_gram55_run0Rows.map Grid.ofRows
private theorem box36647_5_gram55_run0_eq : (box36647_5_gram49_right.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265a16521658694986495646154a0629062a4526052a961645142515021a965a165216586949154615421a6619495649154)) = box36647_5_gram55_run0 := by decide +kernel

private def box36647_5_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram55_run0.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265a16521658694986495646154a0629062a4526052a961645142515021a965a165))).map Grid.toRows)
private def box36647_5_gram55_run8 : Option (Grid 11) := box36647_5_gram55_run8Rows.map Grid.ofRows
private theorem box36647_5_gram55_run8_eq : (box36647_5_gram55_run0.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265a16521658694986495646154a0629062a4526052a961645142515021a965a165)) = box36647_5_gram55_run8 := by decide +kernel

private def box36647_5_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram55_run8.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265a16521658694986495646154a0629062))).map Grid.toRows)
private def box36647_5_gram55_run16 : Option (Grid 11) := box36647_5_gram55_run16Rows.map Grid.ofRows
private theorem box36647_5_gram55_run16_eq : (box36647_5_gram55_run8.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265a16521658694986495646154a0629062)) = box36647_5_gram55_run16 := by decide +kernel

private def box36647_5_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram55_run16.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265))).map Grid.toRows)
private def box36647_5_gram55_run24 : Option (Grid 11) := box36647_5_gram55_run24Rows.map Grid.ofRows
private theorem box36647_5_gram55_run24_eq : (box36647_5_gram55_run16.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265)) = box36647_5_gram55_run24 := by decide +kernel

private def box36647_5_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram55_run24.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a06260529842))).map Grid.toRows)
private def box36647_5_gram55_run32 : Option (Grid 11) := box36647_5_gram55_run32Rows.map Grid.ofRows
private theorem box36647_5_gram55_run32_eq : (box36647_5_gram55_run24.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a06260529842)) = box36647_5_gram55_run32 := by decide +kernel

private def box36647_5_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram55_run32.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a1645140517021))).map Grid.toRows)
private def box36647_5_gram55_run40 : Option (Grid 11) := box36647_5_gram55_run40Rows.map Grid.ofRows
private theorem box36647_5_gram55_run40_eq : (box36647_5_gram55_run32.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a1645140517021)) = box36647_5_gram55_run40 := by decide +kernel

private def box36647_5_gram55_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram55_run40.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073))).map Grid.toRows)
private def box36647_5_gram55_run48 : Option (Grid 11) := box36647_5_gram55_run48Rows.map Grid.ofRows
private theorem box36647_5_gram55_run48_eq : (box36647_5_gram55_run40.bind (run row36647Orientation.signs 8 0x80a1a081a05180415041814080a940a881a6a46586948073)) = box36647_5_gram55_run48 := by decide +kernel

private def box36647_5_gram55_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram55_run48.bind (run row36647Orientation.signs 4 0x80a1a081a0518041))).map Grid.toRows)
private def box36647_5_gram55_run56 : Option (Grid 11) := box36647_5_gram55_run56Rows.map Grid.ofRows
private theorem box36647_5_gram55_run56_eq : (box36647_5_gram55_run48.bind (run row36647Orientation.signs 4 0x80a1a081a0518041)) = box36647_5_gram55_run56 := by decide +kernel

private theorem box36647_5_gram55_run : box36647_5_gram49_right.bind (run row36647Orientation.signs 60 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265a16521658694986495646154a0629062a4526052a961645142515021a965a165216586949154615421a6619495649154) = box36647_5_gram55_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265a16521658694986495646154a0629062a4526052a961645142515021a965a165216586949154615421a6619495649154 box36647_5_gram55_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265a16521658694986495646154a0629062a4526052a961645142515021a965a165 box36647_5_gram55_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265a16521658694986495646154a0629062 box36647_5_gram55_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265 box36647_5_gram55_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a06260529842 box36647_5_gram55_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a1645140517021 box36647_5_gram55_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x80a1a081a05180415041814080a940a881a6a46586948073 box36647_5_gram55_run48_eq (box36647_5_gram55_run56_eq)))))))

def box36647_5_gram55 : Tree 11 := .close 60 0x80a1a081a05180415041814080a940a881a6a46586948073a0629842874290a160a164514051702182a992a6915471547492a0626052984260a150a1a961502182a992a682a64265a16521658694986495646154a0629062a4526052a961645142515021a965a165216586949154615421a6619495649154
private theorem box36647_5_gram55_checked : box36647_5_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram55_run (by decide +kernel)

def box36647_5_gram49 : Tree 11 := .split 8 0x65a2a26565a2a26565a261a5a2659564 4 5 (69117883029706) box36647_5_gram50 box36647_5_gram55
private theorem box36647_5_gram49_checked : box36647_5_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram49_run box36647_5_gram49_left_eq box36647_5_gram49_right_eq box36647_5_gram50_checked box36647_5_gram55_checked

private theorem box36647_5_gram56_run : box36647_5_gram48_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram48_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram48_right

private def box36647_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram48_right 0 0 4 5 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram56_left : Option (Grid 11) := box36647_5_gram56_leftRows.map Grid.ofRows
private theorem box36647_5_gram56_left_eq : splitChild? row36647Orientation.signs box36647_5_gram48_right 0 0 4 5 (69117883029706) false = box36647_5_gram56_left := by decide +kernel

private def box36647_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram48_right 0 0 4 5 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram56_right : Option (Grid 11) := box36647_5_gram56_rightRows.map Grid.ofRows
private theorem box36647_5_gram56_right_eq : splitChild? row36647Orientation.signs box36647_5_gram48_right 0 0 4 5 (69117883029706) true = box36647_5_gram56_right := by decide +kernel

private def box36647_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram56_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_5_gram57_run0 : Option (Grid 11) := box36647_5_gram57_run0Rows.map Grid.ofRows
private theorem box36647_5_gram57_run0_eq : (box36647_5_gram56_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_5_gram57_run0 := by decide +kernel

private theorem box36647_5_gram57_run : box36647_5_gram56_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_5_gram57_run0 :=
  box36647_5_gram57_run0_eq

private def box36647_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram57_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram57_left : Option (Grid 11) := box36647_5_gram57_leftRows.map Grid.ofRows
private theorem box36647_5_gram57_left_eq : splitChild? row36647Orientation.signs box36647_5_gram57_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram57_left := by decide +kernel

private def box36647_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram57_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram57_right : Option (Grid 11) := box36647_5_gram57_rightRows.map Grid.ofRows
private theorem box36647_5_gram57_right_eq : splitChild? row36647Orientation.signs box36647_5_gram57_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram57_right := by decide +kernel

private def box36647_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram57_left.bind (run row36647Orientation.signs 8 0x425121a66194915442a6a49686949564))).map Grid.toRows)
private def box36647_5_gram58_run0 : Option (Grid 11) := box36647_5_gram58_run0Rows.map Grid.ofRows
private theorem box36647_5_gram58_run0_eq : (box36647_5_gram57_left.bind (run row36647Orientation.signs 8 0x425121a66194915442a6a49686949564)) = box36647_5_gram58_run0 := by decide +kernel

private theorem box36647_5_gram58_run : box36647_5_gram57_left.bind (run row36647Orientation.signs 8 0x425121a66194915442a6a49686949564) = box36647_5_gram58_run0 :=
  box36647_5_gram58_run0_eq

private def box36647_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram58_run0 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram58_left : Option (Grid 11) := box36647_5_gram58_leftRows.map Grid.ofRows
private theorem box36647_5_gram58_left_eq : splitChild? row36647Orientation.signs box36647_5_gram58_run0 0 0 5 6 (69117883029706) false = box36647_5_gram58_left := by decide +kernel

private def box36647_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram58_run0 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram58_right : Option (Grid 11) := box36647_5_gram58_rightRows.map Grid.ofRows
private theorem box36647_5_gram58_right_eq : splitChild? row36647Orientation.signs box36647_5_gram58_run0 0 0 5 6 (69117883029706) true = box36647_5_gram58_right := by decide +kernel

private def box36647_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram58_left.bind (run row36647Orientation.signs 8 0x32103120321092a6a96431203210a465a452312082a6a265216561546152))).map Grid.toRows)
private def box36647_5_gram59_run0 : Option (Grid 11) := box36647_5_gram59_run0Rows.map Grid.ofRows
private theorem box36647_5_gram59_run0_eq : (box36647_5_gram58_left.bind (run row36647Orientation.signs 8 0x32103120321092a6a96431203210a465a452312082a6a265216561546152)) = box36647_5_gram59_run0 := by decide +kernel

private def box36647_5_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram59_run0.bind (run row36647Orientation.signs 7 0x32103120321092a6a96431203210))).map Grid.toRows)
private def box36647_5_gram59_run8 : Option (Grid 11) := box36647_5_gram59_run8Rows.map Grid.ofRows
private theorem box36647_5_gram59_run8_eq : (box36647_5_gram59_run0.bind (run row36647Orientation.signs 7 0x32103120321092a6a96431203210)) = box36647_5_gram59_run8 := by decide +kernel

private theorem box36647_5_gram59_run : box36647_5_gram58_left.bind (run row36647Orientation.signs 15 0x32103120321092a6a96431203210a465a452312082a6a265216561546152) = box36647_5_gram59_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x32103120321092a6a96431203210a465a452312082a6a265216561546152 box36647_5_gram59_run0_eq (box36647_5_gram59_run8_eq)

private def box36647_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram59_run8 0 0 4 5 (56349978900044) false).map Grid.toRows)
private def box36647_5_gram59_left : Option (Grid 11) := box36647_5_gram59_leftRows.map Grid.ofRows
private theorem box36647_5_gram59_left_eq : splitChild? row36647Orientation.signs box36647_5_gram59_run8 0 0 4 5 (56349978900044) false = box36647_5_gram59_left := by decide +kernel

private def box36647_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram59_run8 0 0 4 5 (56349978900044) true).map Grid.toRows)
private def box36647_5_gram59_right : Option (Grid 11) := box36647_5_gram59_rightRows.map Grid.ofRows
private theorem box36647_5_gram59_right_eq : splitChild? row36647Orientation.signs box36647_5_gram59_run8 0 0 4 5 (56349978900044) true = box36647_5_gram59_right := by decide +kernel

private def box36647_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram59_left.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a582737492874285427254827374928742725471548273749287427254827374928742725474924051502185a682a686a492547254215474927495a4654265956461544251))).map Grid.toRows)
private def box36647_5_gram60_run0 : Option (Grid 11) := box36647_5_gram60_run0Rows.map Grid.ofRows
private theorem box36647_5_gram60_run0_eq : (box36647_5_gram59_left.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a582737492874285427254827374928742725471548273749287427254827374928742725474924051502185a682a686a492547254215474927495a4654265956461544251)) = box36647_5_gram60_run0 := by decide +kernel

private def box36647_5_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram60_run0.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a582737492874285427254827374928742725471548273749287427254827374928742725474924051502185a682a686a492547254))).map Grid.toRows)
private def box36647_5_gram60_run8 : Option (Grid 11) := box36647_5_gram60_run8Rows.map Grid.ofRows
private theorem box36647_5_gram60_run8_eq : (box36647_5_gram60_run0.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a582737492874285427254827374928742725471548273749287427254827374928742725474924051502185a682a686a492547254)) = box36647_5_gram60_run8 := by decide +kernel

private def box36647_5_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram60_run8.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a5827374928742854272548273749287427254715482737492874272548273749287427254))).map Grid.toRows)
private def box36647_5_gram60_run16 : Option (Grid 11) := box36647_5_gram60_run16Rows.map Grid.ofRows
private theorem box36647_5_gram60_run16_eq : (box36647_5_gram60_run8.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a5827374928742854272548273749287427254715482737492874272548273749287427254)) = box36647_5_gram60_run16 := by decide +kernel

private def box36647_5_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram60_run16.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a58273749287428542725482737492874272547154))).map Grid.toRows)
private def box36647_5_gram60_run24 : Option (Grid 11) := box36647_5_gram60_run24Rows.map Grid.ofRows
private theorem box36647_5_gram60_run24_eq : (box36647_5_gram60_run16.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a58273749287428542725482737492874272547154)) = box36647_5_gram60_run24 := by decide +kernel

private def box36647_5_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram60_run24.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a582737492))).map Grid.toRows)
private def box36647_5_gram60_run32 : Option (Grid 11) := box36647_5_gram60_run32Rows.map Grid.ofRows
private theorem box36647_5_gram60_run32_eq : (box36647_5_gram60_run24.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a582737492)) = box36647_5_gram60_run32 := by decide +kernel

private def box36647_5_gram60_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram60_run32.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a572547083827387428542))).map Grid.toRows)
private def box36647_5_gram60_run40 : Option (Grid 11) := box36647_5_gram60_run40Rows.map Grid.ofRows
private theorem box36647_5_gram60_run40_eq : (box36647_5_gram60_run32.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a572547083827387428542)) = box36647_5_gram60_run40 := by decide +kernel

private def box36647_5_gram60_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram60_run40.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a6))).map Grid.toRows)
private def box36647_5_gram60_run48 : Option (Grid 11) := box36647_5_gram60_run48Rows.map Grid.ofRows
private theorem box36647_5_gram60_run48_eq : (box36647_5_gram60_run40.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a6)) = box36647_5_gram60_run48 := by decide +kernel

private def box36647_5_gram60_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram60_run48.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154))).map Grid.toRows)
private def box36647_5_gram60_run56 : Option (Grid 11) := box36647_5_gram60_run56Rows.map Grid.ofRows
private theorem box36647_5_gram60_run56_eq : (box36647_5_gram60_run48.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154)) = box36647_5_gram60_run56 := by decide +kernel

private def box36647_5_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram60_run56.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a5708382734072874285428041))).map Grid.toRows)
private def box36647_5_gram60_run64 : Option (Grid 11) := box36647_5_gram60_run64Rows.map Grid.ofRows
private theorem box36647_5_gram60_run64_eq : (box36647_5_gram60_run56.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a5708382734072874285428041)) = box36647_5_gram60_run64 := by decide +kernel

private def box36647_5_gram60_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram60_run64.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a6))).map Grid.toRows)
private def box36647_5_gram60_run72 : Option (Grid 11) := box36647_5_gram60_run72Rows.map Grid.ofRows
private theorem box36647_5_gram60_run72_eq : (box36647_5_gram60_run64.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a6)) = box36647_5_gram60_run72 := by decide +kernel

private def box36647_5_gram60_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram60_run72.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a57083))).map Grid.toRows)
private def box36647_5_gram60_run80 : Option (Grid 11) := box36647_5_gram60_run80Rows.map Grid.ofRows
private theorem box36647_5_gram60_run80_eq : (box36647_5_gram60_run72.bind (run row36647Orientation.signs 8 0x7082807287427451702182708720712082a686a57083)) = box36647_5_gram60_run80 := by decide +kernel

private def box36647_5_gram60_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram60_run80.bind (run row36647Orientation.signs 3 0x708280728742))).map Grid.toRows)
private def box36647_5_gram60_run88 : Option (Grid 11) := box36647_5_gram60_run88Rows.map Grid.ofRows
private theorem box36647_5_gram60_run88_eq : (box36647_5_gram60_run80.bind (run row36647Orientation.signs 3 0x708280728742)) = box36647_5_gram60_run88 := by decide +kernel

private theorem box36647_5_gram60_run : box36647_5_gram59_left.bind (run row36647Orientation.signs 91 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a582737492874285427254827374928742725471548273749287427254827374928742725474924051502185a682a686a492547254215474927495a4654265956461544251) = box36647_5_gram60_run88 :=
  run_from_eq row36647Orientation.signs 8 83 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a582737492874285427254827374928742725471548273749287427254827374928742725474924051502185a682a686a492547254215474927495a4654265956461544251 box36647_5_gram60_run0_eq (run_from_eq row36647Orientation.signs 8 75 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a582737492874285427254827374928742725471548273749287427254827374928742725474924051502185a682a686a492547254 box36647_5_gram60_run8_eq (run_from_eq row36647Orientation.signs 8 67 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a5827374928742854272548273749287427254715482737492874272548273749287427254 box36647_5_gram60_run16_eq (run_from_eq row36647Orientation.signs 8 59 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a58273749287428542725482737492874272547154 box36647_5_gram60_run24_eq (run_from_eq row36647Orientation.signs 8 51 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a582737492 box36647_5_gram60_run32_eq (run_from_eq row36647Orientation.signs 8 43 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a572547083827387428542 box36647_5_gram60_run40_eq (run_from_eq row36647Orientation.signs 8 35 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a6 box36647_5_gram60_run48_eq (run_from_eq row36647Orientation.signs 8 27 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154 box36647_5_gram60_run56_eq (run_from_eq row36647Orientation.signs 8 19 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a5708382734072874285428041 box36647_5_gram60_run64_eq (run_from_eq row36647Orientation.signs 8 11 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a6 box36647_5_gram60_run72_eq (run_from_eq row36647Orientation.signs 8 3 0x7082807287427451702182708720712082a686a57083 box36647_5_gram60_run80_eq (box36647_5_gram60_run88_eq)))))))))))

def box36647_5_gram60 : Tree 11 := .close 91 0x7082807287427451702182708720712082a686a5708380738742854280417021712085a682a681a686a57083827340728742854280417021712085a682a681a686a572547154708382737492407287428542804185a682a681a686a5725470838273874285428041702185a682a681a686a582737492874285427254827374928742725471548273749287427254827374928742725474924051502185a682a686a492547254215474927495a4654265956461544251
private theorem box36647_5_gram60_checked : box36647_5_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram59_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram60_run (by decide +kernel)

private def box36647_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram59_right.bind (run row36647Orientation.signs 8 0x72547154827374928742725482737492874272548273749287427254827374928742804172547492405150219254725421547492a45281a674954265956461544251))).map Grid.toRows)
private def box36647_5_gram61_run0 : Option (Grid 11) := box36647_5_gram61_run0Rows.map Grid.ofRows
private theorem box36647_5_gram61_run0_eq : (box36647_5_gram59_right.bind (run row36647Orientation.signs 8 0x72547154827374928742725482737492874272548273749287427254827374928742804172547492405150219254725421547492a45281a674954265956461544251)) = box36647_5_gram61_run0 := by decide +kernel

private def box36647_5_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram61_run0.bind (run row36647Orientation.signs 8 0x7254715482737492874272548273749287427254827374928742725482737492874280417254749240515021925472542154))).map Grid.toRows)
private def box36647_5_gram61_run8 : Option (Grid 11) := box36647_5_gram61_run8Rows.map Grid.ofRows
private theorem box36647_5_gram61_run8_eq : (box36647_5_gram61_run0.bind (run row36647Orientation.signs 8 0x7254715482737492874272548273749287427254827374928742725482737492874280417254749240515021925472542154)) = box36647_5_gram61_run8 := by decide +kernel

private def box36647_5_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram61_run8.bind (run row36647Orientation.signs 8 0x72547154827374928742725482737492874272548273749287427254827374928742))).map Grid.toRows)
private def box36647_5_gram61_run16 : Option (Grid 11) := box36647_5_gram61_run16Rows.map Grid.ofRows
private theorem box36647_5_gram61_run16_eq : (box36647_5_gram61_run8.bind (run row36647Orientation.signs 8 0x72547154827374928742725482737492874272548273749287427254827374928742)) = box36647_5_gram61_run16 := by decide +kernel

private def box36647_5_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram61_run16.bind (run row36647Orientation.signs 8 0x725471548273749287427254827374928742))).map Grid.toRows)
private def box36647_5_gram61_run24 : Option (Grid 11) := box36647_5_gram61_run24Rows.map Grid.ofRows
private theorem box36647_5_gram61_run24_eq : (box36647_5_gram61_run16.bind (run row36647Orientation.signs 8 0x725471548273749287427254827374928742)) = box36647_5_gram61_run24 := by decide +kernel

private def box36647_5_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram61_run24.bind (run row36647Orientation.signs 1 0x7254))).map Grid.toRows)
private def box36647_5_gram61_run32 : Option (Grid 11) := box36647_5_gram61_run32Rows.map Grid.ofRows
private theorem box36647_5_gram61_run32_eq : (box36647_5_gram61_run24.bind (run row36647Orientation.signs 1 0x7254)) = box36647_5_gram61_run32 := by decide +kernel

private theorem box36647_5_gram61_run : box36647_5_gram59_right.bind (run row36647Orientation.signs 33 0x72547154827374928742725482737492874272548273749287427254827374928742804172547492405150219254725421547492a45281a674954265956461544251) = box36647_5_gram61_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x72547154827374928742725482737492874272548273749287427254827374928742804172547492405150219254725421547492a45281a674954265956461544251 box36647_5_gram61_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x7254715482737492874272548273749287427254827374928742725482737492874280417254749240515021925472542154 box36647_5_gram61_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x72547154827374928742725482737492874272548273749287427254827374928742 box36647_5_gram61_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x725471548273749287427254827374928742 box36647_5_gram61_run24_eq (box36647_5_gram61_run32_eq))))

private def box36647_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram61_run32 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram61_left : Option (Grid 11) := box36647_5_gram61_leftRows.map Grid.ofRows
private theorem box36647_5_gram61_left_eq : splitChild? row36647Orientation.signs box36647_5_gram61_run32 0 0 4 6 (-184029020196663) false = box36647_5_gram61_left := by decide +kernel

private def box36647_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram61_run32 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram61_right : Option (Grid 11) := box36647_5_gram61_rightRows.map Grid.ofRows
private theorem box36647_5_gram61_right_eq : splitChild? row36647Orientation.signs box36647_5_gram61_run32 0 0 4 6 (-184029020196663) true = box36647_5_gram61_right := by decide +kernel

private def box36647_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram61_left.bind (run row36647Orientation.signs 8 0x7492745171209254708387428041702182a681a686949564))).map Grid.toRows)
private def box36647_5_gram62_run0 : Option (Grid 11) := box36647_5_gram62_run0Rows.map Grid.ofRows
private theorem box36647_5_gram62_run0_eq : (box36647_5_gram61_left.bind (run row36647Orientation.signs 8 0x7492745171209254708387428041702182a681a686949564)) = box36647_5_gram62_run0 := by decide +kernel

private def box36647_5_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram62_run0.bind (run row36647Orientation.signs 4 0x7492745171209254))).map Grid.toRows)
private def box36647_5_gram62_run8 : Option (Grid 11) := box36647_5_gram62_run8Rows.map Grid.ofRows
private theorem box36647_5_gram62_run8_eq : (box36647_5_gram62_run0.bind (run row36647Orientation.signs 4 0x7492745171209254)) = box36647_5_gram62_run8 := by decide +kernel

private theorem box36647_5_gram62_run : box36647_5_gram61_left.bind (run row36647Orientation.signs 12 0x7492745171209254708387428041702182a681a686949564) = box36647_5_gram62_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x7492745171209254708387428041702182a681a686949564 box36647_5_gram62_run0_eq (box36647_5_gram62_run8_eq)

def box36647_5_gram62 : Tree 11 := .close 12 0x7492745171209254708387428041702182a681a686949564
private theorem box36647_5_gram62_checked : box36647_5_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram61_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram62_run (by decide +kernel)

private def box36647_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram61_right.bind (run row36647Orientation.signs 8 0x8073879280929842704290a14081a96192514251a0519051954180415021821082a681a674954265a165216586a48194986495649164725491546154708380737492a46254626152874265427021))).map Grid.toRows)
private def box36647_5_gram63_run0 : Option (Grid 11) := box36647_5_gram63_run0Rows.map Grid.ofRows
private theorem box36647_5_gram63_run0_eq : (box36647_5_gram61_right.bind (run row36647Orientation.signs 8 0x8073879280929842704290a14081a96192514251a0519051954180415021821082a681a674954265a165216586a48194986495649164725491546154708380737492a46254626152874265427021)) = box36647_5_gram63_run0 := by decide +kernel

private def box36647_5_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram63_run0.bind (run row36647Orientation.signs 8 0x8073879280929842704290a14081a96192514251a0519051954180415021821082a681a674954265a165216586a481949864956491647254915461547083))).map Grid.toRows)
private def box36647_5_gram63_run8 : Option (Grid 11) := box36647_5_gram63_run8Rows.map Grid.ofRows
private theorem box36647_5_gram63_run8_eq : (box36647_5_gram63_run0.bind (run row36647Orientation.signs 8 0x8073879280929842704290a14081a96192514251a0519051954180415021821082a681a674954265a165216586a481949864956491647254915461547083)) = box36647_5_gram63_run8 := by decide +kernel

private def box36647_5_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram63_run8.bind (run row36647Orientation.signs 8 0x8073879280929842704290a14081a96192514251a0519051954180415021821082a681a674954265a165216586a4))).map Grid.toRows)
private def box36647_5_gram63_run16 : Option (Grid 11) := box36647_5_gram63_run16Rows.map Grid.ofRows
private theorem box36647_5_gram63_run16_eq : (box36647_5_gram63_run8.bind (run row36647Orientation.signs 8 0x8073879280929842704290a14081a96192514251a0519051954180415021821082a681a674954265a165216586a4)) = box36647_5_gram63_run16 := by decide +kernel

private def box36647_5_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram63_run16.bind (run row36647Orientation.signs 8 0x8073879280929842704290a14081a96192514251a0519051954180415021))).map Grid.toRows)
private def box36647_5_gram63_run24 : Option (Grid 11) := box36647_5_gram63_run24Rows.map Grid.ofRows
private theorem box36647_5_gram63_run24_eq : (box36647_5_gram63_run16.bind (run row36647Orientation.signs 8 0x8073879280929842704290a14081a96192514251a0519051954180415021)) = box36647_5_gram63_run24 := by decide +kernel

private def box36647_5_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram63_run24.bind (run row36647Orientation.signs 7 0x8073879280929842704290a14081))).map Grid.toRows)
private def box36647_5_gram63_run32 : Option (Grid 11) := box36647_5_gram63_run32Rows.map Grid.ofRows
private theorem box36647_5_gram63_run32_eq : (box36647_5_gram63_run24.bind (run row36647Orientation.signs 7 0x8073879280929842704290a14081)) = box36647_5_gram63_run32 := by decide +kernel

private theorem box36647_5_gram63_run : box36647_5_gram61_right.bind (run row36647Orientation.signs 39 0x8073879280929842704290a14081a96192514251a0519051954180415021821082a681a674954265a165216586a48194986495649164725491546154708380737492a46254626152874265427021) = box36647_5_gram63_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x8073879280929842704290a14081a96192514251a0519051954180415021821082a681a674954265a165216586a48194986495649164725491546154708380737492a46254626152874265427021 box36647_5_gram63_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x8073879280929842704290a14081a96192514251a0519051954180415021821082a681a674954265a165216586a481949864956491647254915461547083 box36647_5_gram63_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x8073879280929842704290a14081a96192514251a0519051954180415021821082a681a674954265a165216586a4 box36647_5_gram63_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x8073879280929842704290a14081a96192514251a0519051954180415021 box36647_5_gram63_run24_eq (box36647_5_gram63_run32_eq))))

def box36647_5_gram63 : Tree 11 := .close 39 0x8073879280929842704290a14081a96192514251a0519051954180415021821082a681a674954265a165216586a48194986495649164725491546154708380737492a46254626152874265427021
private theorem box36647_5_gram63_checked : box36647_5_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram61_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram63_run (by decide +kernel)

def box36647_5_gram61 : Tree 11 := .split 33 0x72547154827374928742725482737492874272548273749287427254827374928742804172547492405150219254725421547492a45281a674954265956461544251 4 6 (-184029020196663) box36647_5_gram62 box36647_5_gram63
private theorem box36647_5_gram61_checked : box36647_5_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram61_run box36647_5_gram61_left_eq box36647_5_gram61_right_eq box36647_5_gram62_checked box36647_5_gram63_checked

def box36647_5_gram59 : Tree 11 := .split 15 0x32103120321092a6a96431203210a465a452312082a6a265216561546152 4 5 (56349978900044) box36647_5_gram60 box36647_5_gram61
private theorem box36647_5_gram59_checked : box36647_5_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram59_run box36647_5_gram59_left_eq box36647_5_gram59_right_eq box36647_5_gram60_checked box36647_5_gram61_checked

private def box36647_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram58_right.bind (run row36647Orientation.signs 6 0x321031203210312021656154))).map Grid.toRows)
private def box36647_5_gram64_run0 : Option (Grid 11) := box36647_5_gram64_run0Rows.map Grid.ofRows
private theorem box36647_5_gram64_run0_eq : (box36647_5_gram58_right.bind (run row36647Orientation.signs 6 0x321031203210312021656154)) = box36647_5_gram64_run0 := by decide +kernel

private theorem box36647_5_gram64_run : box36647_5_gram58_right.bind (run row36647Orientation.signs 6 0x321031203210312021656154) = box36647_5_gram64_run0 :=
  box36647_5_gram64_run0_eq

private def box36647_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram64_run0 0 0 5 6 (81885787159368) false).map Grid.toRows)
private def box36647_5_gram64_left : Option (Grid 11) := box36647_5_gram64_leftRows.map Grid.ofRows
private theorem box36647_5_gram64_left_eq : splitChild? row36647Orientation.signs box36647_5_gram64_run0 0 0 5 6 (81885787159368) false = box36647_5_gram64_left := by decide +kernel

private def box36647_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram64_run0 0 0 5 6 (81885787159368) true).map Grid.toRows)
private def box36647_5_gram64_right : Option (Grid 11) := box36647_5_gram64_rightRows.map Grid.ofRows
private theorem box36647_5_gram64_right_eq : splitChild? row36647Orientation.signs box36647_5_gram64_run0 0 0 5 6 (81885787159368) true = box36647_5_gram64_right := by decide +kernel

private def box36647_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram64_left.bind (run row36647Orientation.signs 3 0xa26542656152))).map Grid.toRows)
private def box36647_5_gram65_run0 : Option (Grid 11) := box36647_5_gram65_run0Rows.map Grid.ofRows
private theorem box36647_5_gram65_run0_eq : (box36647_5_gram64_left.bind (run row36647Orientation.signs 3 0xa26542656152)) = box36647_5_gram65_run0 := by decide +kernel

private theorem box36647_5_gram65_run : box36647_5_gram64_left.bind (run row36647Orientation.signs 3 0xa26542656152) = box36647_5_gram65_run0 :=
  box36647_5_gram65_run0_eq

private def box36647_5_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram65_run0 0 0 4 5 (56349978900044) false).map Grid.toRows)
private def box36647_5_gram65_left : Option (Grid 11) := box36647_5_gram65_leftRows.map Grid.ofRows
private theorem box36647_5_gram65_left_eq : splitChild? row36647Orientation.signs box36647_5_gram65_run0 0 0 4 5 (56349978900044) false = box36647_5_gram65_left := by decide +kernel

private def box36647_5_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram65_run0 0 0 4 5 (56349978900044) true).map Grid.toRows)
private def box36647_5_gram65_right : Option (Grid 11) := box36647_5_gram65_rightRows.map Grid.ofRows
private theorem box36647_5_gram65_right_eq : splitChild? row36647Orientation.signs box36647_5_gram65_run0 0 0 4 5 (56349978900044) true = box36647_5_gram65_right := by decide +kernel

private def box36647_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram65_left.bind (run row36647Orientation.signs 8 0x721072547154705470837492874280419254725474924051502192a682a681a674954265a16521658694a9649564615464524251))).map Grid.toRows)
private def box36647_5_gram66_run0 : Option (Grid 11) := box36647_5_gram66_run0Rows.map Grid.ofRows
private theorem box36647_5_gram66_run0_eq : (box36647_5_gram65_left.bind (run row36647Orientation.signs 8 0x721072547154705470837492874280419254725474924051502192a682a681a674954265a16521658694a9649564615464524251)) = box36647_5_gram66_run0 := by decide +kernel

private def box36647_5_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram66_run0.bind (run row36647Orientation.signs 8 0x721072547154705470837492874280419254725474924051502192a682a681a674954265))).map Grid.toRows)
private def box36647_5_gram66_run8 : Option (Grid 11) := box36647_5_gram66_run8Rows.map Grid.ofRows
private theorem box36647_5_gram66_run8_eq : (box36647_5_gram66_run0.bind (run row36647Orientation.signs 8 0x721072547154705470837492874280419254725474924051502192a682a681a674954265)) = box36647_5_gram66_run8 := by decide +kernel

private def box36647_5_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram66_run8.bind (run row36647Orientation.signs 8 0x7210725471547054708374928742804192547254))).map Grid.toRows)
private def box36647_5_gram66_run16 : Option (Grid 11) := box36647_5_gram66_run16Rows.map Grid.ofRows
private theorem box36647_5_gram66_run16_eq : (box36647_5_gram66_run8.bind (run row36647Orientation.signs 8 0x7210725471547054708374928742804192547254)) = box36647_5_gram66_run16 := by decide +kernel

private def box36647_5_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram66_run16.bind (run row36647Orientation.signs 2 0x72107254))).map Grid.toRows)
private def box36647_5_gram66_run24 : Option (Grid 11) := box36647_5_gram66_run24Rows.map Grid.ofRows
private theorem box36647_5_gram66_run24_eq : (box36647_5_gram66_run16.bind (run row36647Orientation.signs 2 0x72107254)) = box36647_5_gram66_run24 := by decide +kernel

private theorem box36647_5_gram66_run : box36647_5_gram65_left.bind (run row36647Orientation.signs 26 0x721072547154705470837492874280419254725474924051502192a682a681a674954265a16521658694a9649564615464524251) = box36647_5_gram66_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x721072547154705470837492874280419254725474924051502192a682a681a674954265a16521658694a9649564615464524251 box36647_5_gram66_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x721072547154705470837492874280419254725474924051502192a682a681a674954265 box36647_5_gram66_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x7210725471547054708374928742804192547254 box36647_5_gram66_run16_eq (box36647_5_gram66_run24_eq)))

def box36647_5_gram66 : Tree 11 := .close 26 0x721072547154705470837492874280419254725474924051502192a682a681a674954265a16521658694a9649564615464524251
private theorem box36647_5_gram66_checked : box36647_5_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram65_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram66_run (by decide +kernel)

private def box36647_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram65_right.bind (run row36647Orientation.signs 8 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a4625462a452645261526052425140516541502185a692a621a674954265a16586a48694a964956461545462a45264524251))).map Grid.toRows)
private def box36647_5_gram67_run0 : Option (Grid 11) := box36647_5_gram67_run0Rows.map Grid.ofRows
private theorem box36647_5_gram67_run0_eq : (box36647_5_gram65_right.bind (run row36647Orientation.signs 8 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a4625462a452645261526052425140516541502185a692a621a674954265a16586a48694a964956461545462a45264524251)) = box36647_5_gram67_run0 := by decide +kernel

private def box36647_5_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram67_run0.bind (run row36647Orientation.signs 8 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a4625462a452645261526052425140516541502185a692a621a674954265a16586a4))).map Grid.toRows)
private def box36647_5_gram67_run8 : Option (Grid 11) := box36647_5_gram67_run8Rows.map Grid.ofRows
private theorem box36647_5_gram67_run8_eq : (box36647_5_gram67_run0.bind (run row36647Orientation.signs 8 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a4625462a452645261526052425140516541502185a692a621a674954265a16586a4)) = box36647_5_gram67_run8 := by decide +kernel

private def box36647_5_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram67_run8.bind (run row36647Orientation.signs 8 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a4625462a452645261526052425140516541))).map Grid.toRows)
private def box36647_5_gram67_run16 : Option (Grid 11) := box36647_5_gram67_run16Rows.map Grid.ofRows
private theorem box36647_5_gram67_run16_eq : (box36647_5_gram67_run8.bind (run row36647Orientation.signs 8 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a4625462a452645261526052425140516541)) = box36647_5_gram67_run16 := by decide +kernel

private def box36647_5_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram67_run16.bind (run row36647Orientation.signs 8 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a462))).map Grid.toRows)
private def box36647_5_gram67_run24 : Option (Grid 11) := box36647_5_gram67_run24Rows.map Grid.ofRows
private theorem box36647_5_gram67_run24_eq : (box36647_5_gram67_run16.bind (run row36647Orientation.signs 8 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a462)) = box36647_5_gram67_run24 := by decide +kernel

private def box36647_5_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram67_run24.bind (run row36647Orientation.signs 8 0x8742873232408730821043a882a681a67495a2654265806586a486948194))).map Grid.toRows)
private def box36647_5_gram67_run32 : Option (Grid 11) := box36647_5_gram67_run32Rows.map Grid.ofRows
private theorem box36647_5_gram67_run32_eq : (box36647_5_gram67_run24.bind (run row36647Orientation.signs 8 0x8742873232408730821043a882a681a67495a2654265806586a486948194)) = box36647_5_gram67_run32 := by decide +kernel

private def box36647_5_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram67_run32.bind (run row36647Orientation.signs 7 0x8742873232408730821043a882a6))).map Grid.toRows)
private def box36647_5_gram67_run40 : Option (Grid 11) := box36647_5_gram67_run40Rows.map Grid.ofRows
private theorem box36647_5_gram67_run40_eq : (box36647_5_gram67_run32.bind (run row36647Orientation.signs 7 0x8742873232408730821043a882a6)) = box36647_5_gram67_run40 := by decide +kernel

private theorem box36647_5_gram67_run : box36647_5_gram65_right.bind (run row36647Orientation.signs 47 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a4625462a452645261526052425140516541502185a692a621a674954265a16586a48694a964956461545462a45264524251) = box36647_5_gram67_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a4625462a452645261526052425140516541502185a692a621a674954265a16586a48694a964956461545462a45264524251 box36647_5_gram67_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a4625462a452645261526052425140516541502185a692a621a674954265a16586a4 box36647_5_gram67_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a4625462a452645261526052425140516541 box36647_5_gram67_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a462 box36647_5_gram67_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x8742873232408730821043a882a681a67495a2654265806586a486948194 box36647_5_gram67_run32_eq (box36647_5_gram67_run40_eq)))))

def box36647_5_gram67 : Tree 11 := .close 47 0x8742873232408730821043a882a681a67495a2654265806586a4869481949564916472549154615470547492a4625462a452645261526052425140516541502185a692a621a674954265a16586a48694a964956461545462a45264524251
private theorem box36647_5_gram67_checked : box36647_5_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram65_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram67_run (by decide +kernel)

def box36647_5_gram65 : Tree 11 := .split 3 0xa26542656152 4 5 (56349978900044) box36647_5_gram66 box36647_5_gram67
private theorem box36647_5_gram65_checked : box36647_5_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram64_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram65_run box36647_5_gram65_left_eq box36647_5_gram65_right_eq box36647_5_gram66_checked box36647_5_gram67_checked

private def box36647_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram64_right.bind (run row36647Orientation.signs 8 0x85a642a681a621a686a48694a45264526052502142a66154a452645242a6a45242a621a6a452645242a6a45242a6a45242a6a45242a6a452a2654265a16561546152))).map Grid.toRows)
private def box36647_5_gram68_run0 : Option (Grid 11) := box36647_5_gram68_run0Rows.map Grid.ofRows
private theorem box36647_5_gram68_run0_eq : (box36647_5_gram64_right.bind (run row36647Orientation.signs 8 0x85a642a681a621a686a48694a45264526052502142a66154a452645242a6a45242a621a6a452645242a6a45242a6a45242a6a45242a6a452a2654265a16561546152)) = box36647_5_gram68_run0 := by decide +kernel

private def box36647_5_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram68_run0.bind (run row36647Orientation.signs 8 0x85a642a681a621a686a48694a45264526052502142a66154a452645242a6a45242a621a6a452645242a6a45242a6a45242a6))).map Grid.toRows)
private def box36647_5_gram68_run8 : Option (Grid 11) := box36647_5_gram68_run8Rows.map Grid.ofRows
private theorem box36647_5_gram68_run8_eq : (box36647_5_gram68_run0.bind (run row36647Orientation.signs 8 0x85a642a681a621a686a48694a45264526052502142a66154a452645242a6a45242a621a6a452645242a6a45242a6a45242a6)) = box36647_5_gram68_run8 := by decide +kernel

private def box36647_5_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram68_run8.bind (run row36647Orientation.signs 8 0x85a642a681a621a686a48694a45264526052502142a66154a452645242a6a45242a6))).map Grid.toRows)
private def box36647_5_gram68_run16 : Option (Grid 11) := box36647_5_gram68_run16Rows.map Grid.ofRows
private theorem box36647_5_gram68_run16_eq : (box36647_5_gram68_run8.bind (run row36647Orientation.signs 8 0x85a642a681a621a686a48694a45264526052502142a66154a452645242a6a45242a6)) = box36647_5_gram68_run16 := by decide +kernel

private def box36647_5_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram68_run16.bind (run row36647Orientation.signs 8 0x85a642a681a621a686a48694a45264526052))).map Grid.toRows)
private def box36647_5_gram68_run24 : Option (Grid 11) := box36647_5_gram68_run24Rows.map Grid.ofRows
private theorem box36647_5_gram68_run24_eq : (box36647_5_gram68_run16.bind (run row36647Orientation.signs 8 0x85a642a681a621a686a48694a45264526052)) = box36647_5_gram68_run24 := by decide +kernel

private def box36647_5_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram68_run24.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_5_gram68_run32 : Option (Grid 11) := box36647_5_gram68_run32Rows.map Grid.ofRows
private theorem box36647_5_gram68_run32_eq : (box36647_5_gram68_run24.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_5_gram68_run32 := by decide +kernel

private theorem box36647_5_gram68_run : box36647_5_gram64_right.bind (run row36647Orientation.signs 33 0x85a642a681a621a686a48694a45264526052502142a66154a452645242a6a45242a621a6a452645242a6a45242a6a45242a6a45242a6a452a2654265a16561546152) = box36647_5_gram68_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x85a642a681a621a686a48694a45264526052502142a66154a452645242a6a45242a621a6a452645242a6a45242a6a45242a6a45242a6a452a2654265a16561546152 box36647_5_gram68_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x85a642a681a621a686a48694a45264526052502142a66154a452645242a6a45242a621a6a452645242a6a45242a6a45242a6 box36647_5_gram68_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x85a642a681a621a686a48694a45264526052502142a66154a452645242a6a45242a6 box36647_5_gram68_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x85a642a681a621a686a48694a45264526052 box36647_5_gram68_run24_eq (box36647_5_gram68_run32_eq))))

private def box36647_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram68_run32 0 0 4 5 (56349978900044) false).map Grid.toRows)
private def box36647_5_gram68_left : Option (Grid 11) := box36647_5_gram68_leftRows.map Grid.ofRows
private theorem box36647_5_gram68_left_eq : splitChild? row36647Orientation.signs box36647_5_gram68_run32 0 0 4 5 (56349978900044) false = box36647_5_gram68_left := by decide +kernel

private def box36647_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram68_run32 0 0 4 5 (56349978900044) true).map Grid.toRows)
private def box36647_5_gram68_right : Option (Grid 11) := box36647_5_gram68_rightRows.map Grid.ofRows
private theorem box36647_5_gram68_right_eq : splitChild? row36647Orientation.signs box36647_5_gram68_run32 0 0 4 5 (56349978900044) true = box36647_5_gram68_right := by decide +kernel

private def box36647_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram68_left.bind (run row36647Orientation.signs 8 0x54305397408540759384986495648564865480547083438264528742405180415021821043a885a682a642a681a621a67495a165806586a4869495646154a4526452605250614251405185415021))).map Grid.toRows)
private def box36647_5_gram69_run0 : Option (Grid 11) := box36647_5_gram69_run0Rows.map Grid.ofRows
private theorem box36647_5_gram69_run0_eq : (box36647_5_gram68_left.bind (run row36647Orientation.signs 8 0x54305397408540759384986495648564865480547083438264528742405180415021821043a885a682a642a681a621a67495a165806586a4869495646154a4526452605250614251405185415021)) = box36647_5_gram69_run0 := by decide +kernel

private def box36647_5_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram69_run0.bind (run row36647Orientation.signs 8 0x54305397408540759384986495648564865480547083438264528742405180415021821043a885a682a642a681a621a67495a165806586a4869495646154))).map Grid.toRows)
private def box36647_5_gram69_run8 : Option (Grid 11) := box36647_5_gram69_run8Rows.map Grid.ofRows
private theorem box36647_5_gram69_run8_eq : (box36647_5_gram69_run0.bind (run row36647Orientation.signs 8 0x54305397408540759384986495648564865480547083438264528742405180415021821043a885a682a642a681a621a67495a165806586a4869495646154)) = box36647_5_gram69_run8 := by decide +kernel

private def box36647_5_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram69_run8.bind (run row36647Orientation.signs 8 0x54305397408540759384986495648564865480547083438264528742405180415021821043a885a682a642a681a6))).map Grid.toRows)
private def box36647_5_gram69_run16 : Option (Grid 11) := box36647_5_gram69_run16Rows.map Grid.ofRows
private theorem box36647_5_gram69_run16_eq : (box36647_5_gram69_run8.bind (run row36647Orientation.signs 8 0x54305397408540759384986495648564865480547083438264528742405180415021821043a885a682a642a681a6)) = box36647_5_gram69_run16 := by decide +kernel

private def box36647_5_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram69_run16.bind (run row36647Orientation.signs 8 0x543053974085407593849864956485648654805470834382645287424051))).map Grid.toRows)
private def box36647_5_gram69_run24 : Option (Grid 11) := box36647_5_gram69_run24Rows.map Grid.ofRows
private theorem box36647_5_gram69_run24_eq : (box36647_5_gram69_run16.bind (run row36647Orientation.signs 8 0x543053974085407593849864956485648654805470834382645287424051)) = box36647_5_gram69_run24 := by decide +kernel

private def box36647_5_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram69_run24.bind (run row36647Orientation.signs 7 0x5430539740854075938498649564))).map Grid.toRows)
private def box36647_5_gram69_run32 : Option (Grid 11) := box36647_5_gram69_run32Rows.map Grid.ofRows
private theorem box36647_5_gram69_run32_eq : (box36647_5_gram69_run24.bind (run row36647Orientation.signs 7 0x5430539740854075938498649564)) = box36647_5_gram69_run32 := by decide +kernel

private theorem box36647_5_gram69_run : box36647_5_gram68_left.bind (run row36647Orientation.signs 39 0x54305397408540759384986495648564865480547083438264528742405180415021821043a885a682a642a681a621a67495a165806586a4869495646154a4526452605250614251405185415021) = box36647_5_gram69_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x54305397408540759384986495648564865480547083438264528742405180415021821043a885a682a642a681a621a67495a165806586a4869495646154a4526452605250614251405185415021 box36647_5_gram69_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x54305397408540759384986495648564865480547083438264528742405180415021821043a885a682a642a681a621a67495a165806586a4869495646154 box36647_5_gram69_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x54305397408540759384986495648564865480547083438264528742405180415021821043a885a682a642a681a6 box36647_5_gram69_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x543053974085407593849864956485648654805470834382645287424051 box36647_5_gram69_run24_eq (box36647_5_gram69_run32_eq))))

def box36647_5_gram69 : Tree 11 := .close 39 0x54305397408540759384986495648564865480547083438264528742405180415021821043a885a682a642a681a621a67495a165806586a4869495646154a4526452605250614251405185415021
private theorem box36647_5_gram69_checked : box36647_5_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram68_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram69_run (by decide +kernel)

private def box36647_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram68_right.bind (run row36647Orientation.signs 3 0x546265424251))).map Grid.toRows)
private def box36647_5_gram70_run0 : Option (Grid 11) := box36647_5_gram70_run0Rows.map Grid.ofRows
private theorem box36647_5_gram70_run0_eq : (box36647_5_gram68_right.bind (run row36647Orientation.signs 3 0x546265424251)) = box36647_5_gram70_run0 := by decide +kernel

private theorem box36647_5_gram70_run : box36647_5_gram68_right.bind (run row36647Orientation.signs 3 0x546265424251) = box36647_5_gram70_run0 :=
  box36647_5_gram70_run0_eq

def box36647_5_gram70 : Tree 11 := .close 3 0x546265424251
private theorem box36647_5_gram70_checked : box36647_5_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram70_run (by decide +kernel)

def box36647_5_gram68 : Tree 11 := .split 33 0x85a642a681a621a686a48694a45264526052502142a66154a452645242a6a45242a621a6a452645242a6a45242a6a45242a6a45242a6a452a2654265a16561546152 4 5 (56349978900044) box36647_5_gram69 box36647_5_gram70
private theorem box36647_5_gram68_checked : box36647_5_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram64_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram68_run box36647_5_gram68_left_eq box36647_5_gram68_right_eq box36647_5_gram69_checked box36647_5_gram70_checked

def box36647_5_gram64 : Tree 11 := .split 6 0x321031203210312021656154 5 6 (81885787159368) box36647_5_gram65 box36647_5_gram68
private theorem box36647_5_gram64_checked : box36647_5_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram64_run box36647_5_gram64_left_eq box36647_5_gram64_right_eq box36647_5_gram65_checked box36647_5_gram68_checked

def box36647_5_gram58 : Tree 11 := .split 8 0x425121a66194915442a6a49686949564 5 6 (69117883029706) box36647_5_gram59 box36647_5_gram64
private theorem box36647_5_gram58_checked : box36647_5_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram57_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram58_run box36647_5_gram58_left_eq box36647_5_gram58_right_eq box36647_5_gram59_checked box36647_5_gram64_checked

private def box36647_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram57_right.bind (run row36647Orientation.signs 8 0x65212165615454626452615265424251426554626542425142a621a66194))).map Grid.toRows)
private def box36647_5_gram71_run0 : Option (Grid 11) := box36647_5_gram71_run0Rows.map Grid.ofRows
private theorem box36647_5_gram71_run0_eq : (box36647_5_gram57_right.bind (run row36647Orientation.signs 8 0x65212165615454626452615265424251426554626542425142a621a66194)) = box36647_5_gram71_run0 := by decide +kernel

private def box36647_5_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram71_run0.bind (run row36647Orientation.signs 7 0x6521216561545462645261526542))).map Grid.toRows)
private def box36647_5_gram71_run8 : Option (Grid 11) := box36647_5_gram71_run8Rows.map Grid.ofRows
private theorem box36647_5_gram71_run8_eq : (box36647_5_gram71_run0.bind (run row36647Orientation.signs 7 0x6521216561545462645261526542)) = box36647_5_gram71_run8 := by decide +kernel

private theorem box36647_5_gram71_run : box36647_5_gram57_right.bind (run row36647Orientation.signs 15 0x65212165615454626452615265424251426554626542425142a621a66194) = box36647_5_gram71_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x65212165615454626452615265424251426554626542425142a621a66194 box36647_5_gram71_run0_eq (box36647_5_gram71_run8_eq)

def box36647_5_gram71 : Tree 11 := .close 15 0x65212165615454626452615265424251426554626542425142a621a66194
private theorem box36647_5_gram71_checked : box36647_5_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram71_run (by decide +kernel)

def box36647_5_gram57 : Tree 11 := .split 2 0x91549564 4 6 (-171261116067001) box36647_5_gram58 box36647_5_gram71
private theorem box36647_5_gram57_checked : box36647_5_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram57_run box36647_5_gram57_left_eq box36647_5_gram57_right_eq box36647_5_gram58_checked box36647_5_gram71_checked

private theorem box36647_5_gram72_run : box36647_5_gram56_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram56_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram56_right

private def box36647_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram56_right 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram72_left : Option (Grid 11) := box36647_5_gram72_leftRows.map Grid.ofRows
private theorem box36647_5_gram72_left_eq : splitChild? row36647Orientation.signs box36647_5_gram56_right 0 0 4 6 (-171261116067001) false = box36647_5_gram72_left := by decide +kernel

private def box36647_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram56_right 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram72_right : Option (Grid 11) := box36647_5_gram72_rightRows.map Grid.ofRows
private theorem box36647_5_gram72_right_eq : splitChild? row36647Orientation.signs box36647_5_gram56_right 0 0 4 6 (-171261116067001) true = box36647_5_gram72_right := by decide +kernel

private def box36647_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram72_left.bind (run row36647Orientation.signs 5 0x6194a9649154a4969564))).map Grid.toRows)
private def box36647_5_gram73_run0 : Option (Grid 11) := box36647_5_gram73_run0Rows.map Grid.ofRows
private theorem box36647_5_gram73_run0_eq : (box36647_5_gram72_left.bind (run row36647Orientation.signs 5 0x6194a9649154a4969564)) = box36647_5_gram73_run0 := by decide +kernel

private theorem box36647_5_gram73_run : box36647_5_gram72_left.bind (run row36647Orientation.signs 5 0x6194a9649154a4969564) = box36647_5_gram73_run0 :=
  box36647_5_gram73_run0_eq

private def box36647_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram73_run0 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram73_left : Option (Grid 11) := box36647_5_gram73_leftRows.map Grid.ofRows
private theorem box36647_5_gram73_left_eq : splitChild? row36647Orientation.signs box36647_5_gram73_run0 0 0 5 6 (69117883029706) false = box36647_5_gram73_left := by decide +kernel

private def box36647_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram73_run0 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram73_right : Option (Grid 11) := box36647_5_gram73_rightRows.map Grid.ofRows
private theorem box36647_5_gram73_right_eq : splitChild? row36647Orientation.signs box36647_5_gram73_run0 0 0 5 6 (69117883029706) true = box36647_5_gram73_right := by decide +kernel

private def box36647_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram73_left.bind (run row36647Orientation.signs 8 0x3120321031202165615221a6a2656154))).map Grid.toRows)
private def box36647_5_gram74_run0 : Option (Grid 11) := box36647_5_gram74_run0Rows.map Grid.ofRows
private theorem box36647_5_gram74_run0_eq : (box36647_5_gram73_left.bind (run row36647Orientation.signs 8 0x3120321031202165615221a6a2656154)) = box36647_5_gram74_run0 := by decide +kernel

private theorem box36647_5_gram74_run : box36647_5_gram73_left.bind (run row36647Orientation.signs 8 0x3120321031202165615221a6a2656154) = box36647_5_gram74_run0 :=
  box36647_5_gram74_run0_eq

private def box36647_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram74_run0 0 0 4 5 (81885787159368) false).map Grid.toRows)
private def box36647_5_gram74_left : Option (Grid 11) := box36647_5_gram74_leftRows.map Grid.ofRows
private theorem box36647_5_gram74_left_eq : splitChild? row36647Orientation.signs box36647_5_gram74_run0 0 0 4 5 (81885787159368) false = box36647_5_gram74_left := by decide +kernel

private def box36647_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram74_run0 0 0 4 5 (81885787159368) true).map Grid.toRows)
private def box36647_5_gram74_right : Option (Grid 11) := box36647_5_gram74_rightRows.map Grid.ofRows
private theorem box36647_5_gram74_right_eq : splitChild? row36647Orientation.signs box36647_5_gram74_run0 0 0 4 5 (81885787159368) true = box36647_5_gram74_right := by decide +kernel

private def box36647_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram74_left.bind (run row36647Orientation.signs 8 0x72547492725474927254749292a6a961749542659564915461544251))).map Grid.toRows)
private def box36647_5_gram75_run0 : Option (Grid 11) := box36647_5_gram75_run0Rows.map Grid.ofRows
private theorem box36647_5_gram75_run0_eq : (box36647_5_gram74_left.bind (run row36647Orientation.signs 8 0x72547492725474927254749292a6a961749542659564915461544251)) = box36647_5_gram75_run0 := by decide +kernel

private def box36647_5_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram75_run0.bind (run row36647Orientation.signs 6 0x725474927254749272547492))).map Grid.toRows)
private def box36647_5_gram75_run8 : Option (Grid 11) := box36647_5_gram75_run8Rows.map Grid.ofRows
private theorem box36647_5_gram75_run8_eq : (box36647_5_gram75_run0.bind (run row36647Orientation.signs 6 0x725474927254749272547492)) = box36647_5_gram75_run8 := by decide +kernel

private theorem box36647_5_gram75_run : box36647_5_gram74_left.bind (run row36647Orientation.signs 14 0x72547492725474927254749292a6a961749542659564915461544251) = box36647_5_gram75_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x72547492725474927254749292a6a961749542659564915461544251 box36647_5_gram75_run0_eq (box36647_5_gram75_run8_eq)

private def box36647_5_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram75_run8 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram75_left : Option (Grid 11) := box36647_5_gram75_leftRows.map Grid.ofRows
private theorem box36647_5_gram75_left_eq : splitChild? row36647Orientation.signs box36647_5_gram75_run8 0 0 4 6 (-184029020196663) false = box36647_5_gram75_left := by decide +kernel

private def box36647_5_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram75_run8 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram75_right : Option (Grid 11) := box36647_5_gram75_rightRows.map Grid.ofRows
private theorem box36647_5_gram75_right_eq : splitChild? row36647Orientation.signs box36647_5_gram75_run8 0 0 4 6 (-184029020196663) true = box36647_5_gram75_right := by decide +kernel

private def box36647_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram75_left.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a998647254715470547083749287424051804182a681a686a4a9649254504240515021a465216586949564725461547492))).map Grid.toRows)
private def box36647_5_gram76_run0 : Option (Grid 11) := box36647_5_gram76_run0Rows.map Grid.ofRows
private theorem box36647_5_gram76_run0_eq : (box36647_5_gram75_left.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a998647254715470547083749287424051804182a681a686a4a9649254504240515021a465216586949564725461547492)) = box36647_5_gram76_run0 := by decide +kernel

private def box36647_5_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram76_run0.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a998647254715470547083749287424051804182a681a686a4a964925450424051))).map Grid.toRows)
private def box36647_5_gram76_run8 : Option (Grid 11) := box36647_5_gram76_run8Rows.map Grid.ofRows
private theorem box36647_5_gram76_run8_eq : (box36647_5_gram76_run0.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a998647254715470547083749287424051804182a681a686a4a964925450424051)) = box36647_5_gram76_run8 := by decide +kernel

private def box36647_5_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram76_run8.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a998647254715470547083749287424051))).map Grid.toRows)
private def box36647_5_gram76_run16 : Option (Grid 11) := box36647_5_gram76_run16Rows.map Grid.ofRows
private theorem box36647_5_gram76_run16_eq : (box36647_5_gram76_run8.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a998647254715470547083749287424051)) = box36647_5_gram76_run16 := by decide +kernel

private def box36647_5_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram76_run16.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a9))).map Grid.toRows)
private def box36647_5_gram76_run24 : Option (Grid 11) := box36647_5_gram76_run24Rows.map Grid.ofRows
private theorem box36647_5_gram76_run24_eq : (box36647_5_gram76_run16.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a9)) = box36647_5_gram76_run24 := by decide +kernel

private def box36647_5_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram76_run24.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a47531847083))).map Grid.toRows)
private def box36647_5_gram76_run32 : Option (Grid 11) := box36647_5_gram76_run32Rows.map Grid.ofRows
private theorem box36647_5_gram76_run32_eq : (box36647_5_gram76_run24.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a47531847083)) = box36647_5_gram76_run32 := by decide +kernel

private def box36647_5_gram76_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram76_run32.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a2849574765472548273))).map Grid.toRows)
private def box36647_5_gram76_run40 : Option (Grid 11) := box36647_5_gram76_run40Rows.map Grid.ofRows
private theorem box36647_5_gram76_run40_eq : (box36647_5_gram76_run32.bind (run row36647Orientation.signs 8 0x42977496927672a5a76576946594a2849574765472548273)) = box36647_5_gram76_run40 := by decide +kernel

private def box36647_5_gram76_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram76_run40.bind (run row36647Orientation.signs 4 0x42977496927672a5))).map Grid.toRows)
private def box36647_5_gram76_run48 : Option (Grid 11) := box36647_5_gram76_run48Rows.map Grid.ofRows
private theorem box36647_5_gram76_run48_eq : (box36647_5_gram76_run40.bind (run row36647Orientation.signs 4 0x42977496927672a5)) = box36647_5_gram76_run48 := by decide +kernel

private theorem box36647_5_gram76_run : box36647_5_gram75_left.bind (run row36647Orientation.signs 52 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a998647254715470547083749287424051804182a681a686a4a9649254504240515021a465216586949564725461547492) = box36647_5_gram76_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a998647254715470547083749287424051804182a681a686a4a9649254504240515021a465216586949564725461547492 box36647_5_gram76_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a998647254715470547083749287424051804182a681a686a4a964925450424051 box36647_5_gram76_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a998647254715470547083749287424051 box36647_5_gram76_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a9 box36647_5_gram76_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a47531847083 box36647_5_gram76_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x42977496927672a5a76576946594a2849574765472548273 box36647_5_gram76_run40_eq (box36647_5_gram76_run48_eq))))))

def box36647_5_gram76 : Tree 11 := .close 52 0x42977496927672a5a76576946594a284957476547254827387427451823071203210a475318470838073749243728742a7517021327082a998647254715470547083749287424051804182a681a686a4a9649254504240515021a465216586949564725461547492
private theorem box36647_5_gram76_checked : box36647_5_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram75_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram76_run (by decide +kernel)

private def box36647_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram75_right.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_5_gram77_run0 : Option (Grid 11) := box36647_5_gram77_run0Rows.map Grid.ofRows
private theorem box36647_5_gram77_run0_eq : (box36647_5_gram75_right.bind (run row36647Orientation.signs 1 0x5462)) = box36647_5_gram77_run0 := by decide +kernel

private theorem box36647_5_gram77_run : box36647_5_gram75_right.bind (run row36647Orientation.signs 1 0x5462) = box36647_5_gram77_run0 :=
  box36647_5_gram77_run0_eq

def box36647_5_gram77 : Tree 11 := .close 1 0x5462
private theorem box36647_5_gram77_checked : box36647_5_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram75_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram77_run (by decide +kernel)

def box36647_5_gram75 : Tree 11 := .split 14 0x72547492725474927254749292a6a961749542659564915461544251 4 6 (-184029020196663) box36647_5_gram76 box36647_5_gram77
private theorem box36647_5_gram75_checked : box36647_5_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram74_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram75_run box36647_5_gram75_left_eq box36647_5_gram75_right_eq box36647_5_gram76_checked box36647_5_gram77_checked

private def box36647_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram74_right.bind (run row36647Orientation.signs 5 0x74954265956491544251))).map Grid.toRows)
private def box36647_5_gram78_run0 : Option (Grid 11) := box36647_5_gram78_run0Rows.map Grid.ofRows
private theorem box36647_5_gram78_run0_eq : (box36647_5_gram74_right.bind (run row36647Orientation.signs 5 0x74954265956491544251)) = box36647_5_gram78_run0 := by decide +kernel

private theorem box36647_5_gram78_run : box36647_5_gram74_right.bind (run row36647Orientation.signs 5 0x74954265956491544251) = box36647_5_gram78_run0 :=
  box36647_5_gram78_run0_eq

private def box36647_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram78_run0 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram78_left : Option (Grid 11) := box36647_5_gram78_leftRows.map Grid.ofRows
private theorem box36647_5_gram78_left_eq : splitChild? row36647Orientation.signs box36647_5_gram78_run0 0 0 4 6 (-184029020196663) false = box36647_5_gram78_left := by decide +kernel

private def box36647_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram78_run0 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram78_right : Option (Grid 11) := box36647_5_gram78_rightRows.map Grid.ofRows
private theorem box36647_5_gram78_right_eq : splitChild? row36647Orientation.signs box36647_5_gram78_run0 0 0 4 6 (-184029020196663) true = box36647_5_gram78_right := by decide +kernel

private def box36647_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram78_left.bind (run row36647Orientation.signs 8 0x749292a69864a96140515021216586946154))).map Grid.toRows)
private def box36647_5_gram79_run0 : Option (Grid 11) := box36647_5_gram79_run0Rows.map Grid.ofRows
private theorem box36647_5_gram79_run0_eq : (box36647_5_gram78_left.bind (run row36647Orientation.signs 8 0x749292a69864a96140515021216586946154)) = box36647_5_gram79_run0 := by decide +kernel

private def box36647_5_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram79_run0.bind (run row36647Orientation.signs 1 0x7492))).map Grid.toRows)
private def box36647_5_gram79_run8 : Option (Grid 11) := box36647_5_gram79_run8Rows.map Grid.ofRows
private theorem box36647_5_gram79_run8_eq : (box36647_5_gram79_run0.bind (run row36647Orientation.signs 1 0x7492)) = box36647_5_gram79_run8 := by decide +kernel

private theorem box36647_5_gram79_run : box36647_5_gram78_left.bind (run row36647Orientation.signs 9 0x749292a69864a96140515021216586946154) = box36647_5_gram79_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x749292a69864a96140515021216586946154 box36647_5_gram79_run0_eq (box36647_5_gram79_run8_eq)

private def box36647_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram79_run8 0 0 5 6 (56349978900044) false).map Grid.toRows)
private def box36647_5_gram79_left : Option (Grid 11) := box36647_5_gram79_leftRows.map Grid.ofRows
private theorem box36647_5_gram79_left_eq : splitChild? row36647Orientation.signs box36647_5_gram79_run8 0 0 5 6 (56349978900044) false = box36647_5_gram79_left := by decide +kernel

private def box36647_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram79_run8 0 0 5 6 (56349978900044) true).map Grid.toRows)
private def box36647_5_gram79_right : Option (Grid 11) := box36647_5_gram79_rightRows.map Grid.ofRows
private theorem box36647_5_gram79_right_eq : splitChild? row36647Orientation.signs box36647_5_gram79_run8 0 0 5 6 (56349978900044) true = box36647_5_gram79_right := by decide +kernel

private def box36647_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram79_left.bind (run row36647Orientation.signs 8 0xa0848073a462a062605287427042504240518041502182a982a681a6a465a265426521656154))).map Grid.toRows)
private def box36647_5_gram80_run0 : Option (Grid 11) := box36647_5_gram80_run0Rows.map Grid.ofRows
private theorem box36647_5_gram80_run0_eq : (box36647_5_gram79_left.bind (run row36647Orientation.signs 8 0xa0848073a462a062605287427042504240518041502182a982a681a6a465a265426521656154)) = box36647_5_gram80_run0 := by decide +kernel

private def box36647_5_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram80_run0.bind (run row36647Orientation.signs 8 0xa0848073a462a0626052874270425042405180415021))).map Grid.toRows)
private def box36647_5_gram80_run8 : Option (Grid 11) := box36647_5_gram80_run8Rows.map Grid.ofRows
private theorem box36647_5_gram80_run8_eq : (box36647_5_gram80_run0.bind (run row36647Orientation.signs 8 0xa0848073a462a0626052874270425042405180415021)) = box36647_5_gram80_run8 := by decide +kernel

private def box36647_5_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram80_run8.bind (run row36647Orientation.signs 3 0xa0848073a462))).map Grid.toRows)
private def box36647_5_gram80_run16 : Option (Grid 11) := box36647_5_gram80_run16Rows.map Grid.ofRows
private theorem box36647_5_gram80_run16_eq : (box36647_5_gram80_run8.bind (run row36647Orientation.signs 3 0xa0848073a462)) = box36647_5_gram80_run16 := by decide +kernel

private theorem box36647_5_gram80_run : box36647_5_gram79_left.bind (run row36647Orientation.signs 19 0xa0848073a462a062605287427042504240518041502182a982a681a6a465a265426521656154) = box36647_5_gram80_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0xa0848073a462a062605287427042504240518041502182a982a681a6a465a265426521656154 box36647_5_gram80_run0_eq (run_from_eq row36647Orientation.signs 8 3 0xa0848073a462a0626052874270425042405180415021 box36647_5_gram80_run8_eq (box36647_5_gram80_run16_eq))

def box36647_5_gram80 : Tree 11 := .close 19 0xa0848073a462a062605287427042504240518041502182a982a681a6a465a265426521656154
private theorem box36647_5_gram80_checked : box36647_5_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram79_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram80_run (by decide +kernel)

private def box36647_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram79_right.bind (run row36647Orientation.signs 3 0x654161546152))).map Grid.toRows)
private def box36647_5_gram81_run0 : Option (Grid 11) := box36647_5_gram81_run0Rows.map Grid.ofRows
private theorem box36647_5_gram81_run0_eq : (box36647_5_gram79_right.bind (run row36647Orientation.signs 3 0x654161546152)) = box36647_5_gram81_run0 := by decide +kernel

private theorem box36647_5_gram81_run : box36647_5_gram79_right.bind (run row36647Orientation.signs 3 0x654161546152) = box36647_5_gram81_run0 :=
  box36647_5_gram81_run0_eq

def box36647_5_gram81 : Tree 11 := .close 3 0x654161546152
private theorem box36647_5_gram81_checked : box36647_5_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram79_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram81_run (by decide +kernel)

def box36647_5_gram79 : Tree 11 := .split 9 0x749292a69864a96140515021216586946154 5 6 (56349978900044) box36647_5_gram80 box36647_5_gram81
private theorem box36647_5_gram79_checked : box36647_5_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram78_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram79_run box36647_5_gram79_left_eq box36647_5_gram79_right_eq box36647_5_gram80_checked box36647_5_gram81_checked

private def box36647_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram78_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_5_gram82_run0 : Option (Grid 11) := box36647_5_gram82_run0Rows.map Grid.ofRows
private theorem box36647_5_gram82_run0_eq : (box36647_5_gram78_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_5_gram82_run0 := by decide +kernel

private theorem box36647_5_gram82_run : box36647_5_gram78_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_5_gram82_run0 :=
  box36647_5_gram82_run0_eq

def box36647_5_gram82 : Tree 11 := .close 1 0x6541
private theorem box36647_5_gram82_checked : box36647_5_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram78_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram82_run (by decide +kernel)

def box36647_5_gram78 : Tree 11 := .split 5 0x74954265956491544251 4 6 (-184029020196663) box36647_5_gram79 box36647_5_gram82
private theorem box36647_5_gram78_checked : box36647_5_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram74_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram78_run box36647_5_gram78_left_eq box36647_5_gram78_right_eq box36647_5_gram79_checked box36647_5_gram82_checked

def box36647_5_gram74 : Tree 11 := .split 8 0x3120321031202165615221a6a2656154 4 5 (81885787159368) box36647_5_gram75 box36647_5_gram78
private theorem box36647_5_gram74_checked : box36647_5_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram73_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram74_run box36647_5_gram74_left_eq box36647_5_gram74_right_eq box36647_5_gram75_checked box36647_5_gram78_checked

private def box36647_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram73_right.bind (run row36647Orientation.signs 6 0x2154425142a621a6a465a265))).map Grid.toRows)
private def box36647_5_gram83_run0 : Option (Grid 11) := box36647_5_gram83_run0Rows.map Grid.ofRows
private theorem box36647_5_gram83_run0_eq : (box36647_5_gram73_right.bind (run row36647Orientation.signs 6 0x2154425142a621a6a465a265)) = box36647_5_gram83_run0 := by decide +kernel

private theorem box36647_5_gram83_run : box36647_5_gram73_right.bind (run row36647Orientation.signs 6 0x2154425142a621a6a465a265) = box36647_5_gram83_run0 :=
  box36647_5_gram83_run0_eq

private def box36647_5_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram83_run0 0 0 4 5 (81885787159368) false).map Grid.toRows)
private def box36647_5_gram83_left : Option (Grid 11) := box36647_5_gram83_leftRows.map Grid.ofRows
private theorem box36647_5_gram83_left_eq : splitChild? row36647Orientation.signs box36647_5_gram83_run0 0 0 4 5 (81885787159368) false = box36647_5_gram83_left := by decide +kernel

private def box36647_5_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram83_run0 0 0 4 5 (81885787159368) true).map Grid.toRows)
private def box36647_5_gram83_right : Option (Grid 11) := box36647_5_gram83_rightRows.map Grid.ofRows
private theorem box36647_5_gram83_right_eq : splitChild? row36647Orientation.signs box36647_5_gram83_run0 0 0 4 5 (81885787159368) true = box36647_5_gram83_right := by decide +kernel

private def box36647_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram83_left.bind (run row36647Orientation.signs 7 0x5462654242a6a45242a6a4524251))).map Grid.toRows)
private def box36647_5_gram84_run0 : Option (Grid 11) := box36647_5_gram84_run0Rows.map Grid.ofRows
private theorem box36647_5_gram84_run0_eq : (box36647_5_gram83_left.bind (run row36647Orientation.signs 7 0x5462654242a6a45242a6a4524251)) = box36647_5_gram84_run0 := by decide +kernel

private theorem box36647_5_gram84_run : box36647_5_gram83_left.bind (run row36647Orientation.signs 7 0x5462654242a6a45242a6a4524251) = box36647_5_gram84_run0 :=
  box36647_5_gram84_run0_eq

def box36647_5_gram84 : Tree 11 := .close 7 0x5462654242a6a45242a6a4524251
private theorem box36647_5_gram84_checked : box36647_5_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram83_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram84_run (by decide +kernel)

private def box36647_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram83_right.bind (run row36647Orientation.signs 8 0x51646154546264526152654242a6a465a265654242a6a45242a6a465a4524251))).map Grid.toRows)
private def box36647_5_gram85_run0 : Option (Grid 11) := box36647_5_gram85_run0Rows.map Grid.ofRows
private theorem box36647_5_gram85_run0_eq : (box36647_5_gram83_right.bind (run row36647Orientation.signs 8 0x51646154546264526152654242a6a465a265654242a6a45242a6a465a4524251)) = box36647_5_gram85_run0 := by decide +kernel

private def box36647_5_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram85_run0.bind (run row36647Orientation.signs 8 0x51646154546264526152654242a6a465))).map Grid.toRows)
private def box36647_5_gram85_run8 : Option (Grid 11) := box36647_5_gram85_run8Rows.map Grid.ofRows
private theorem box36647_5_gram85_run8_eq : (box36647_5_gram85_run0.bind (run row36647Orientation.signs 8 0x51646154546264526152654242a6a465)) = box36647_5_gram85_run8 := by decide +kernel

private theorem box36647_5_gram85_run : box36647_5_gram83_right.bind (run row36647Orientation.signs 16 0x51646154546264526152654242a6a465a265654242a6a45242a6a465a4524251) = box36647_5_gram85_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x51646154546264526152654242a6a465a265654242a6a45242a6a465a4524251 box36647_5_gram85_run0_eq (box36647_5_gram85_run8_eq)

def box36647_5_gram85 : Tree 11 := .close 16 0x51646154546264526152654242a6a465a265654242a6a45242a6a465a4524251
private theorem box36647_5_gram85_checked : box36647_5_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram83_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram85_run (by decide +kernel)

def box36647_5_gram83 : Tree 11 := .split 6 0x2154425142a621a6a465a265 4 5 (81885787159368) box36647_5_gram84 box36647_5_gram85
private theorem box36647_5_gram83_checked : box36647_5_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram73_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram83_run box36647_5_gram83_left_eq box36647_5_gram83_right_eq box36647_5_gram84_checked box36647_5_gram85_checked

def box36647_5_gram73 : Tree 11 := .split 5 0x6194a9649154a4969564 5 6 (69117883029706) box36647_5_gram74 box36647_5_gram83
private theorem box36647_5_gram73_checked : box36647_5_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram73_run box36647_5_gram73_left_eq box36647_5_gram73_right_eq box36647_5_gram74_checked box36647_5_gram83_checked

private def box36647_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram72_right.bind (run row36647Orientation.signs 8 0x6154546261526542425121a66194915442a69564))).map Grid.toRows)
private def box36647_5_gram86_run0 : Option (Grid 11) := box36647_5_gram86_run0Rows.map Grid.ofRows
private theorem box36647_5_gram86_run0_eq : (box36647_5_gram72_right.bind (run row36647Orientation.signs 8 0x6154546261526542425121a66194915442a69564)) = box36647_5_gram86_run0 := by decide +kernel

private def box36647_5_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram86_run0.bind (run row36647Orientation.signs 2 0x61545462))).map Grid.toRows)
private def box36647_5_gram86_run8 : Option (Grid 11) := box36647_5_gram86_run8Rows.map Grid.ofRows
private theorem box36647_5_gram86_run8_eq : (box36647_5_gram86_run0.bind (run row36647Orientation.signs 2 0x61545462)) = box36647_5_gram86_run8 := by decide +kernel

private theorem box36647_5_gram86_run : box36647_5_gram72_right.bind (run row36647Orientation.signs 10 0x6154546261526542425121a66194915442a69564) = box36647_5_gram86_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6154546261526542425121a66194915442a69564 box36647_5_gram86_run0_eq (box36647_5_gram86_run8_eq)

def box36647_5_gram86 : Tree 11 := .close 10 0x6154546261526542425121a66194915442a69564
private theorem box36647_5_gram86_checked : box36647_5_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram72_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram86_run (by decide +kernel)

def box36647_5_gram72 : Tree 11 := .split 0 0x0 4 6 (-171261116067001) box36647_5_gram73 box36647_5_gram86
private theorem box36647_5_gram72_checked : box36647_5_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram56_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram72_run box36647_5_gram72_left_eq box36647_5_gram72_right_eq box36647_5_gram73_checked box36647_5_gram86_checked

def box36647_5_gram56 : Tree 11 := .split 0 0x0 4 5 (69117883029706) box36647_5_gram57 box36647_5_gram72
private theorem box36647_5_gram56_checked : box36647_5_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram56_run box36647_5_gram56_left_eq box36647_5_gram56_right_eq box36647_5_gram57_checked box36647_5_gram72_checked

def box36647_5_gram48 : Tree 11 := .split 1 0xa496 5 6 (43582074770383) box36647_5_gram49 box36647_5_gram56
theorem box36647_5_gram48_checked : box36647_5_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram47_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram48_run box36647_5_gram48_left_eq box36647_5_gram48_right_eq box36647_5_gram49_checked box36647_5_gram56_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
