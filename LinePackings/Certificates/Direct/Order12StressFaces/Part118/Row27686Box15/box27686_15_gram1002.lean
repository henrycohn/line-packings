module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram988_right.bind (run row27686Orientation.signs 12 0x50414031923043a7a47154719541a93187a375a35471a371))).map Grid.toRows)
private def box27686_15_gram1002_run0 : Option (Grid 12) := box27686_15_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1002_run0_eq : (box27686_15_gram988_right.bind (run row27686Orientation.signs 12 0x50414031923043a7a47154719541a93187a375a35471a371)) = box27686_15_gram1002_run0 := by decide +kernel

private theorem box27686_15_gram1002_run : box27686_15_gram988_right.bind (run row27686Orientation.signs 12 0x50414031923043a7a47154719541a93187a375a35471a371) = box27686_15_gram1002_run0 :=
  box27686_15_gram1002_run0_eq

private def box27686_15_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1002_run0 0 0 1 10 (177059595140137) false).map Grid.toRows)
private def box27686_15_gram1002_left : Option (Grid 12) := box27686_15_gram1002_leftRows.map Grid.ofRows
private theorem box27686_15_gram1002_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1002_run0 0 0 1 10 (177059595140137) false = box27686_15_gram1002_left := by decide +kernel

private def box27686_15_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1002_run0 0 0 1 10 (177059595140137) true).map Grid.toRows)
private def box27686_15_gram1002_right : Option (Grid 12) := box27686_15_gram1002_rightRows.map Grid.ofRows
private theorem box27686_15_gram1002_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1002_run0 0 0 1 10 (177059595140137) true = box27686_15_gram1002_right := by decide +kernel

private def box27686_15_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1002_left.bind (run row27686Orientation.signs 7 0xa34184a743a7a27387a1a471a051))).map Grid.toRows)
private def box27686_15_gram1003_run0 : Option (Grid 12) := box27686_15_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1003_run0_eq : (box27686_15_gram1002_left.bind (run row27686Orientation.signs 7 0xa34184a743a7a27387a1a471a051)) = box27686_15_gram1003_run0 := by decide +kernel

private theorem box27686_15_gram1003_run : box27686_15_gram1002_left.bind (run row27686Orientation.signs 7 0xa34184a743a7a27387a1a471a051) = box27686_15_gram1003_run0 :=
  box27686_15_gram1003_run0_eq

private def box27686_15_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1003_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram1003_left : Option (Grid 12) := box27686_15_gram1003_leftRows.map Grid.ofRows
private theorem box27686_15_gram1003_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1003_run0 0 0 3 7 (27468391284405) false = box27686_15_gram1003_left := by decide +kernel

private def box27686_15_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1003_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram1003_right : Option (Grid 12) := box27686_15_gram1003_rightRows.map Grid.ofRows
private theorem box27686_15_gram1003_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1003_run0 0 0 3 7 (27468391284405) true = box27686_15_gram1003_right := by decide +kernel

private def box27686_15_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1003_left.bind (run row27686Orientation.signs 32 0x76a232a0a273527332a0a940914092a390a3a27332a0a94090a3a273a9406372a341a031403132a043a787a375a3a273a073a34132a0a273a07353714371703132a0))).map Grid.toRows)
private def box27686_15_gram1004_run0 : Option (Grid 12) := box27686_15_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1004_run0_eq : (box27686_15_gram1003_left.bind (run row27686Orientation.signs 32 0x76a232a0a273527332a0a940914092a390a3a27332a0a94090a3a273a9406372a341a031403132a043a787a375a3a273a073a34132a0a273a07353714371703132a0)) = box27686_15_gram1004_run0 := by decide +kernel

private def box27686_15_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1004_run0.bind (run row27686Orientation.signs 1 0x76a2))).map Grid.toRows)
private def box27686_15_gram1004_run32 : Option (Grid 12) := box27686_15_gram1004_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1004_run32_eq : (box27686_15_gram1004_run0.bind (run row27686Orientation.signs 1 0x76a2)) = box27686_15_gram1004_run32 := by decide +kernel

private theorem box27686_15_gram1004_run : box27686_15_gram1003_left.bind (run row27686Orientation.signs 33 0x76a232a0a273527332a0a940914092a390a3a27332a0a94090a3a273a9406372a341a031403132a043a787a375a3a273a073a34132a0a273a07353714371703132a0) = box27686_15_gram1004_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x76a232a0a273527332a0a940914092a390a3a27332a0a94090a3a273a9406372a341a031403132a043a787a375a3a273a073a34132a0a273a07353714371703132a0 box27686_15_gram1004_run0_eq (box27686_15_gram1004_run32_eq)

private def box27686_15_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1004_run32 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram1004_left : Option (Grid 12) := box27686_15_gram1004_leftRows.map Grid.ofRows
private theorem box27686_15_gram1004_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1004_run32 0 0 1 7 (-79518198899638) false = box27686_15_gram1004_left := by decide +kernel

private def box27686_15_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1004_run32 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram1004_right : Option (Grid 12) := box27686_15_gram1004_rightRows.map Grid.ofRows
private theorem box27686_15_gram1004_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1004_run32 0 0 1 7 (-79518198899638) true = box27686_15_gram1004_right := by decide +kernel

private def box27686_15_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1004_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a62186217621974061a5a67575a381a390a39873a27382732173914376929671a3414031a62192a032a0a9409840974043a761a5a67575a32173a0738073a65391436352a47184715371437197417031))).map Grid.toRows)
private def box27686_15_gram1005_run0 : Option (Grid 12) := box27686_15_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1005_run0_eq : (box27686_15_gram1004_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a62186217621974061a5a67575a381a390a39873a27382732173914376929671a3414031a62192a032a0a9409840974043a761a5a67575a32173a0738073a65391436352a47184715371437197417031)) = box27686_15_gram1005_run0 := by decide +kernel

private def box27686_15_gram1005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1005_run0.bind (run row27686Orientation.signs 15 0x8691862186b996b898b661a59671a62186217621974061a5a67575a381a3))).map Grid.toRows)
private def box27686_15_gram1005_run32 : Option (Grid 12) := box27686_15_gram1005_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1005_run32_eq : (box27686_15_gram1005_run0.bind (run row27686Orientation.signs 15 0x8691862186b996b898b661a59671a62186217621974061a5a67575a381a3)) = box27686_15_gram1005_run32 := by decide +kernel

private theorem box27686_15_gram1005_run : box27686_15_gram1004_left.bind (run row27686Orientation.signs 47 0x8691862186b996b898b661a59671a62186217621974061a5a67575a381a390a39873a27382732173914376929671a3414031a62192a032a0a9409840974043a761a5a67575a32173a0738073a65391436352a47184715371437197417031) = box27686_15_gram1005_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x8691862186b996b898b661a59671a62186217621974061a5a67575a381a390a39873a27382732173914376929671a3414031a62192a032a0a9409840974043a761a5a67575a32173a0738073a65391436352a47184715371437197417031 box27686_15_gram1005_run0_eq (box27686_15_gram1005_run32_eq)

def box27686_15_gram1005 : Tree 12 := .close 47 0x8691862186b996b898b661a59671a62186217621974061a5a67575a381a390a39873a27382732173914376929671a3414031a62192a032a0a9409840974043a761a5a67575a32173a0738073a65391436352a47184715371437197417031
private theorem box27686_15_gram1005_checked : box27686_15_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1004_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1005_run (by decide +kernel)

private def box27686_15_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1004_right.bind (run row27686Orientation.signs 32 0x927696a576959675976592659574975475a3a693a953975376929562965263525471537196a092a032a0a94097409540a67597a375a392a390a3a2735273a07395626052a47154715371a341a0315031403192a032a0a94043a775a390a35273a173a073a471537143717031))).map Grid.toRows)
private def box27686_15_gram1006_run0 : Option (Grid 12) := box27686_15_gram1006_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1006_run0_eq : (box27686_15_gram1004_right.bind (run row27686Orientation.signs 32 0x927696a576959675976592659574975475a3a693a953975376929562965263525471537196a092a032a0a94097409540a67597a375a392a390a3a2735273a07395626052a47154715371a341a0315031403192a032a0a94043a775a390a35273a173a073a471537143717031)) = box27686_15_gram1006_run0 := by decide +kernel

private def box27686_15_gram1006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1006_run0.bind (run row27686Orientation.signs 22 0x927696a576959675976592659574975475a3a693a953975376929562965263525471537196a092a032a0a940))).map Grid.toRows)
private def box27686_15_gram1006_run32 : Option (Grid 12) := box27686_15_gram1006_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1006_run32_eq : (box27686_15_gram1006_run0.bind (run row27686Orientation.signs 22 0x927696a576959675976592659574975475a3a693a953975376929562965263525471537196a092a032a0a940)) = box27686_15_gram1006_run32 := by decide +kernel

private theorem box27686_15_gram1006_run : box27686_15_gram1004_right.bind (run row27686Orientation.signs 54 0x927696a576959675976592659574975475a3a693a953975376929562965263525471537196a092a032a0a94097409540a67597a375a392a390a3a2735273a07395626052a47154715371a341a0315031403192a032a0a94043a775a390a35273a173a073a471537143717031) = box27686_15_gram1006_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x927696a576959675976592659574975475a3a693a953975376929562965263525471537196a092a032a0a94097409540a67597a375a392a390a3a2735273a07395626052a47154715371a341a0315031403192a032a0a94043a775a390a35273a173a073a471537143717031 box27686_15_gram1006_run0_eq (box27686_15_gram1006_run32_eq)

def box27686_15_gram1006 : Tree 12 := .close 54 0x927696a576959675976592659574975475a3a693a953975376929562965263525471537196a092a032a0a94097409540a67597a375a392a390a3a2735273a07395626052a47154715371a341a0315031403192a032a0a94043a775a390a35273a173a073a471537143717031
private theorem box27686_15_gram1006_checked : box27686_15_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1004_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1006_run (by decide +kernel)

def box27686_15_gram1004 : Tree 12 := .split 33 0x76a232a0a273527332a0a940914092a390a3a27332a0a94090a3a273a9406372a341a031403132a043a787a375a3a273a073a34132a0a273a07353714371703132a0 1 7 (-79518198899638) box27686_15_gram1005 box27686_15_gram1006
private theorem box27686_15_gram1004_checked : box27686_15_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1003_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1004_run box27686_15_gram1004_left_eq box27686_15_gram1004_right_eq box27686_15_gram1005_checked box27686_15_gram1006_checked

private def box27686_15_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1003_right.bind (run row27686Orientation.signs 25 0xa27332a075a3a2735371a341a03132a043a775a3a273a34132a0a94043a7a273a341403132a043a7a273a341a03132a043a7))).map Grid.toRows)
private def box27686_15_gram1007_run0 : Option (Grid 12) := box27686_15_gram1007_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1007_run0_eq : (box27686_15_gram1003_right.bind (run row27686Orientation.signs 25 0xa27332a075a3a2735371a341a03132a043a775a3a273a34132a0a94043a7a273a341403132a043a7a273a341a03132a043a7)) = box27686_15_gram1007_run0 := by decide +kernel

private theorem box27686_15_gram1007_run : box27686_15_gram1003_right.bind (run row27686Orientation.signs 25 0xa27332a075a3a2735371a341a03132a043a775a3a273a34132a0a94043a7a273a341403132a043a7a273a341a03132a043a7) = box27686_15_gram1007_run0 :=
  box27686_15_gram1007_run0_eq

private def box27686_15_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1007_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram1007_left : Option (Grid 12) := box27686_15_gram1007_leftRows.map Grid.ofRows
private theorem box27686_15_gram1007_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1007_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram1007_left := by decide +kernel

private def box27686_15_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1007_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram1007_right : Option (Grid 12) := box27686_15_gram1007_rightRows.map Grid.ofRows
private theorem box27686_15_gram1007_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1007_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram1007_right := by decide +kernel

private def box27686_15_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1007_left.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914086b961a5a67596a375a381a390a39873827321737692635296715371a62132a0a940974061a5a67597a387a375a3a27352732173914376a24031a62132a0a94043a761a5a2732173a073a65390436352a341403192a03270a940984043a7a67575a392a3527380736372a471847163715371703132a0))).map Grid.toRows)
private def box27686_15_gram1008_run0 : Option (Grid 12) := box27686_15_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1008_run0_eq : (box27686_15_gram1007_left.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914086b961a5a67596a375a381a390a39873827321737692635296715371a62132a0a940974061a5a67597a387a375a3a27352732173914376a24031a62132a0a94043a761a5a2732173a073a65390436352a341403192a03270a940984043a7a67575a392a3527380736372a471847163715371703132a0)) = box27686_15_gram1008_run0 := by decide +kernel

private def box27686_15_gram1008_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1008_run0.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914086b961a5a67596a375a381a390a39873827321737692635296715371a62132a0a940974061a5a67597a387a375a3a273527321739143))).map Grid.toRows)
private def box27686_15_gram1008_run32 : Option (Grid 12) := box27686_15_gram1008_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1008_run32_eq : (box27686_15_gram1008_run0.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914086b961a5a67596a375a381a390a39873827321737692635296715371a62132a0a940974061a5a67597a387a375a3a273527321739143)) = box27686_15_gram1008_run32 := by decide +kernel

private def box27686_15_gram1008_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1008_run32.bind (run row27686Orientation.signs 4 0x86b996b898b69873))).map Grid.toRows)
private def box27686_15_gram1008_run64 : Option (Grid 12) := box27686_15_gram1008_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1008_run64_eq : (box27686_15_gram1008_run32.bind (run row27686Orientation.signs 4 0x86b996b898b69873)) = box27686_15_gram1008_run64 := by decide +kernel

private theorem box27686_15_gram1008_run : box27686_15_gram1007_left.bind (run row27686Orientation.signs 68 0x86b996b898b698739671862176219740914086b961a5a67596a375a381a390a39873827321737692635296715371a62132a0a940974061a5a67597a387a375a3a27352732173914376a24031a62132a0a94043a761a5a2732173a073a65390436352a341403192a03270a940984043a7a67575a392a3527380736372a471847163715371703132a0) = box27686_15_gram1008_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x86b996b898b698739671862176219740914086b961a5a67596a375a381a390a39873827321737692635296715371a62132a0a940974061a5a67597a387a375a3a27352732173914376a24031a62132a0a94043a761a5a2732173a073a65390436352a341403192a03270a940984043a7a67575a392a3527380736372a471847163715371703132a0 box27686_15_gram1008_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x86b996b898b698739671862176219740914086b961a5a67596a375a381a390a39873827321737692635296715371a62132a0a940974061a5a67597a387a375a3a273527321739143 box27686_15_gram1008_run32_eq (box27686_15_gram1008_run64_eq))

def box27686_15_gram1008 : Tree 12 := .close 68 0x86b996b898b698739671862176219740914086b961a5a67596a375a381a390a39873827321737692635296715371a62132a0a940974061a5a67597a387a375a3a27352732173914376a24031a62132a0a94043a761a5a2732173a073a65390436352a341403192a03270a940984043a7a67575a392a3527380736372a471847163715371703132a0
private theorem box27686_15_gram1008_checked : box27686_15_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1007_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1008_run (by decide +kernel)

private def box27686_15_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1007_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762198409740914086b961a5a67597a396a375a390a380a38493987382732173807391437692635287a184715371a051973150314031a62196a092a032a0a94098409740914043a761a5a67597a387a375a381a390a380a3a27352732173a073a653635260525371a051a3415031403132a0a94043a775a390a35273a07380736372a4716371537143717031))).map Grid.toRows)
private def box27686_15_gram1009_run0 : Option (Grid 12) := box27686_15_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1009_run0_eq : (box27686_15_gram1007_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762198409740914086b961a5a67597a396a375a390a380a38493987382732173807391437692635287a184715371a051973150314031a62196a092a032a0a94098409740914043a761a5a67597a387a375a381a390a380a3a27352732173a073a653635260525371a051a3415031403132a0a94043a775a390a35273a07380736372a4716371537143717031)) = box27686_15_gram1009_run0 := by decide +kernel

private def box27686_15_gram1009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1009_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762198409740914086b961a5a67597a396a375a390a380a38493987382732173807391437692635287a184715371a051973150314031a62196a092a032a0a94098409740914043a761a5a675))).map Grid.toRows)
private def box27686_15_gram1009_run32 : Option (Grid 12) := box27686_15_gram1009_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1009_run32_eq : (box27686_15_gram1009_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762198409740914086b961a5a67597a396a375a390a380a38493987382732173807391437692635287a184715371a051973150314031a62196a092a032a0a94098409740914043a761a5a675)) = box27686_15_gram1009_run32 := by decide +kernel

private def box27686_15_gram1009_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1009_run32.bind (run row27686Orientation.signs 12 0x63b8b39898b6637596718621762198409740914086b961a5))).map Grid.toRows)
private def box27686_15_gram1009_run64 : Option (Grid 12) := box27686_15_gram1009_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1009_run64_eq : (box27686_15_gram1009_run32.bind (run row27686Orientation.signs 12 0x63b8b39898b6637596718621762198409740914086b961a5)) = box27686_15_gram1009_run64 := by decide +kernel

private theorem box27686_15_gram1009_run : box27686_15_gram1007_right.bind (run row27686Orientation.signs 76 0x63b8b39898b6637596718621762198409740914086b961a5a67597a396a375a390a380a38493987382732173807391437692635287a184715371a051973150314031a62196a092a032a0a94098409740914043a761a5a67597a387a375a381a390a380a3a27352732173a073a653635260525371a051a3415031403132a0a94043a775a390a35273a07380736372a4716371537143717031) = box27686_15_gram1009_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x63b8b39898b6637596718621762198409740914086b961a5a67597a396a375a390a380a38493987382732173807391437692635287a184715371a051973150314031a62196a092a032a0a94098409740914043a761a5a67597a387a375a381a390a380a3a27352732173a073a653635260525371a051a3415031403132a0a94043a775a390a35273a07380736372a4716371537143717031 box27686_15_gram1009_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x63b8b39898b6637596718621762198409740914086b961a5a67597a396a375a390a380a38493987382732173807391437692635287a184715371a051973150314031a62196a092a032a0a94098409740914043a761a5a675 box27686_15_gram1009_run32_eq (box27686_15_gram1009_run64_eq))

def box27686_15_gram1009 : Tree 12 := .close 76 0x63b8b39898b6637596718621762198409740914086b961a5a67597a396a375a390a380a38493987382732173807391437692635287a184715371a051973150314031a62196a092a032a0a94098409740914043a761a5a67597a387a375a381a390a380a3a27352732173a073a653635260525371a051a3415031403132a0a94043a775a390a35273a07380736372a4716371537143717031
private theorem box27686_15_gram1009_checked : box27686_15_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1007_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1009_run (by decide +kernel)

def box27686_15_gram1007 : Tree 12 := .split 25 0xa27332a075a3a2735371a341a03132a043a775a3a273a34132a0a94043a7a273a341403132a043a7a273a341a03132a043a7 1 7 (-79518198899638) box27686_15_gram1008 box27686_15_gram1009
private theorem box27686_15_gram1007_checked : box27686_15_gram1007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1003_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1007_run box27686_15_gram1007_left_eq box27686_15_gram1007_right_eq box27686_15_gram1008_checked box27686_15_gram1009_checked

def box27686_15_gram1003 : Tree 12 := .split 7 0xa34184a743a7a27387a1a471a051 3 7 (27468391284405) box27686_15_gram1004 box27686_15_gram1007
private theorem box27686_15_gram1003_checked : box27686_15_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1002_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1003_run box27686_15_gram1003_left_eq box27686_15_gram1003_right_eq box27686_15_gram1004_checked box27686_15_gram1007_checked

private def box27686_15_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1002_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_15_gram1010_run0 : Option (Grid 12) := box27686_15_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1010_run0_eq : (box27686_15_gram1002_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_15_gram1010_run0 := by decide +kernel

private theorem box27686_15_gram1010_run : box27686_15_gram1002_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_15_gram1010_run0 :=
  box27686_15_gram1010_run0_eq

def box27686_15_gram1010 : Tree 12 := .close 1 0xa031
private theorem box27686_15_gram1010_checked : box27686_15_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1002_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1010_run (by decide +kernel)

def box27686_15_gram1002 : Tree 12 := .split 12 0x50414031923043a7a47154719541a93187a375a35471a371 1 10 (177059595140137) box27686_15_gram1003 box27686_15_gram1010
theorem box27686_15_gram1002_checked : box27686_15_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram988_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1002_run box27686_15_gram1002_left_eq box27686_15_gram1002_right_eq box27686_15_gram1003_checked box27686_15_gram1010_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
