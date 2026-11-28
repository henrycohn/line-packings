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
private theorem box27686_27_gram745_run : box27686_27_gram744_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram744_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram744_left

private def box27686_27_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram744_left 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram745_left : Option (Grid 12) := box27686_27_gram745_leftRows.map Grid.ofRows
private theorem box27686_27_gram745_left_eq : splitChild? row27686Orientation.signs box27686_27_gram744_left 0 0 3 7 (8754010218727) false = box27686_27_gram745_left := by decide +kernel

private def box27686_27_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram744_left 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram745_right : Option (Grid 12) := box27686_27_gram745_rightRows.map Grid.ofRows
private theorem box27686_27_gram745_right_eq : splitChild? row27686Orientation.signs box27686_27_gram744_left 0 0 3 7 (8754010218727) true = box27686_27_gram745_right := by decide +kernel

private def box27686_27_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram745_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_27_gram746_run0 : Option (Grid 12) := box27686_27_gram746_run0Rows.map Grid.ofRows
private theorem box27686_27_gram746_run0_eq : (box27686_27_gram745_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_27_gram746_run0 := by decide +kernel

private theorem box27686_27_gram746_run : box27686_27_gram745_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_27_gram746_run0 :=
  box27686_27_gram746_run0_eq

private def box27686_27_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram746_run0 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram746_left : Option (Grid 12) := box27686_27_gram746_leftRows.map Grid.ofRows
private theorem box27686_27_gram746_left_eq : splitChild? row27686Orientation.signs box27686_27_gram746_run0 0 0 1 7 (-107299416468304) false = box27686_27_gram746_left := by decide +kernel

private def box27686_27_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram746_run0 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram746_right : Option (Grid 12) := box27686_27_gram746_rightRows.map Grid.ofRows
private theorem box27686_27_gram746_right_eq : splitChild? row27686Orientation.signs box27686_27_gram746_run0 0 0 1 7 (-107299416468304) true = box27686_27_gram746_right := by decide +kernel

private def box27686_27_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram746_left.bind (run row27686Orientation.signs 25 0x849398739840927380918471974084a78793849390738073987197404031327087a39173a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_27_gram747_run0 : Option (Grid 12) := box27686_27_gram747_run0Rows.map Grid.ofRows
private theorem box27686_27_gram747_run0_eq : (box27686_27_gram746_left.bind (run row27686Orientation.signs 25 0x849398739840927380918471974084a78793849390738073987197404031327087a39173a0739143a471a371437197417031)) = box27686_27_gram747_run0 := by decide +kernel

private theorem box27686_27_gram747_run : box27686_27_gram746_left.bind (run row27686Orientation.signs 25 0x849398739840927380918471974084a78793849390738073987197404031327087a39173a0739143a471a371437197417031) = box27686_27_gram747_run0 :=
  box27686_27_gram747_run0_eq

private def box27686_27_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram747_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram747_left : Option (Grid 12) := box27686_27_gram747_leftRows.map Grid.ofRows
private theorem box27686_27_gram747_left_eq : splitChild? row27686Orientation.signs box27686_27_gram747_run0 0 0 1 10 (129705310144092) false = box27686_27_gram747_left := by decide +kernel

private def box27686_27_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram747_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram747_right : Option (Grid 12) := box27686_27_gram747_rightRows.map Grid.ofRows
private theorem box27686_27_gram747_right_eq : splitChild? row27686Orientation.signs box27686_27_gram747_run0 0 0 1 10 (129705310144092) true = box27686_27_gram747_right := by decide +kernel

private def box27686_27_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram747_left.bind (run row27686Orientation.signs 10 0xa41040a880a4a09480a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_27_gram748_run0 : Option (Grid 12) := box27686_27_gram748_run0Rows.map Grid.ofRows
private theorem box27686_27_gram748_run0_eq : (box27686_27_gram747_left.bind (run row27686Orientation.signs 10 0xa41040a880a4a09480a3a983a073a471a371a341)) = box27686_27_gram748_run0 := by decide +kernel

private theorem box27686_27_gram748_run : box27686_27_gram747_left.bind (run row27686Orientation.signs 10 0xa41040a880a4a09480a3a983a073a471a371a341) = box27686_27_gram748_run0 :=
  box27686_27_gram748_run0_eq

def box27686_27_gram748 : Tree 12 := .close 10 0xa41040a880a4a09480a3a983a073a471a371a341
private theorem box27686_27_gram748_checked : box27686_27_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram747_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram748_run (by decide +kernel)

private def box27686_27_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram747_right.bind (run row27686Orientation.signs 32 0xb265b573b792b265b573b792b265b573b792b265b573b792b265b573b792ba81b3a9b198b265b5738173b792a940b265b573b3a9b7a8b7839073ba8192a0a940b1988793b1939740b3a9b39898739073a0515031a940917497a387a392a3a983a273527350735371a341a041a940a98375a1a471a041))).map Grid.toRows)
private def box27686_27_gram749_run0 : Option (Grid 12) := box27686_27_gram749_run0Rows.map Grid.ofRows
private theorem box27686_27_gram749_run0_eq : (box27686_27_gram747_right.bind (run row27686Orientation.signs 32 0xb265b573b792b265b573b792b265b573b792b265b573b792b265b573b792ba81b3a9b198b265b5738173b792a940b265b573b3a9b7a8b7839073ba8192a0a940b1988793b1939740b3a9b39898739073a0515031a940917497a387a392a3a983a273527350735371a341a041a940a98375a1a471a041)) = box27686_27_gram749_run0 := by decide +kernel

private def box27686_27_gram749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram749_run0.bind (run row27686Orientation.signs 27 0xb265b573b792b265b573b792b265b573b792b265b573b792b265b573b792ba81b3a9b198b265b5738173b792a940b265b573b3a9b7a8))).map Grid.toRows)
private def box27686_27_gram749_run32 : Option (Grid 12) := box27686_27_gram749_run32Rows.map Grid.ofRows
private theorem box27686_27_gram749_run32_eq : (box27686_27_gram749_run0.bind (run row27686Orientation.signs 27 0xb265b573b792b265b573b792b265b573b792b265b573b792b265b573b792ba81b3a9b198b265b5738173b792a940b265b573b3a9b7a8)) = box27686_27_gram749_run32 := by decide +kernel

private theorem box27686_27_gram749_run : box27686_27_gram747_right.bind (run row27686Orientation.signs 59 0xb265b573b792b265b573b792b265b573b792b265b573b792b265b573b792ba81b3a9b198b265b5738173b792a940b265b573b3a9b7a8b7839073ba8192a0a940b1988793b1939740b3a9b39898739073a0515031a940917497a387a392a3a983a273527350735371a341a041a940a98375a1a471a041) = box27686_27_gram749_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb265b573b792b265b573b792b265b573b792b265b573b792b265b573b792ba81b3a9b198b265b5738173b792a940b265b573b3a9b7a8b7839073ba8192a0a940b1988793b1939740b3a9b39898739073a0515031a940917497a387a392a3a983a273527350735371a341a041a940a98375a1a471a041 box27686_27_gram749_run0_eq (box27686_27_gram749_run32_eq)

private def box27686_27_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram749_run32 0 0 3 7 (2865599171173) false).map Grid.toRows)
private def box27686_27_gram749_left : Option (Grid 12) := box27686_27_gram749_leftRows.map Grid.ofRows
private theorem box27686_27_gram749_left_eq : splitChild? row27686Orientation.signs box27686_27_gram749_run32 0 0 3 7 (2865599171173) false = box27686_27_gram749_left := by decide +kernel

private def box27686_27_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram749_run32 0 0 3 7 (2865599171173) true).map Grid.toRows)
private def box27686_27_gram749_right : Option (Grid 12) := box27686_27_gram749_rightRows.map Grid.ofRows
private theorem box27686_27_gram749_right_eq : splitChild? row27686Orientation.signs box27686_27_gram749_run32 0 0 3 7 (2865599171173) true = box27686_27_gram749_right := by decide +kernel

private def box27686_27_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram749_left.bind (run row27686Orientation.signs 21 0x52b6b265b573b2735273b7323270b3a9b7a8b26587a38793a983ba73b5735273b732a371537170313270))).map Grid.toRows)
private def box27686_27_gram750_run0 : Option (Grid 12) := box27686_27_gram750_run0Rows.map Grid.ofRows
private theorem box27686_27_gram750_run0_eq : (box27686_27_gram749_left.bind (run row27686Orientation.signs 21 0x52b6b265b573b2735273b7323270b3a9b7a8b26587a38793a983ba73b5735273b732a371537170313270)) = box27686_27_gram750_run0 := by decide +kernel

private theorem box27686_27_gram750_run : box27686_27_gram749_left.bind (run row27686Orientation.signs 21 0x52b6b265b573b2735273b7323270b3a9b7a8b26587a38793a983ba73b5735273b732a371537170313270) = box27686_27_gram750_run0 :=
  box27686_27_gram750_run0_eq

def box27686_27_gram750 : Tree 12 := .close 21 0x52b6b265b573b2735273b7323270b3a9b7a8b26587a38793a983ba73b5735273b732a371537170313270
private theorem box27686_27_gram750_checked : box27686_27_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram749_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram750_run (by decide +kernel)

private def box27686_27_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram749_right.bind (run row27686Orientation.signs 19 0x7352753252b6b573b2735273b7323270b3a9b7a8b26587a38793a9835273a371537170313270))).map Grid.toRows)
private def box27686_27_gram751_run0 : Option (Grid 12) := box27686_27_gram751_run0Rows.map Grid.ofRows
private theorem box27686_27_gram751_run0_eq : (box27686_27_gram749_right.bind (run row27686Orientation.signs 19 0x7352753252b6b573b2735273b7323270b3a9b7a8b26587a38793a9835273a371537170313270)) = box27686_27_gram751_run0 := by decide +kernel

private theorem box27686_27_gram751_run : box27686_27_gram749_right.bind (run row27686Orientation.signs 19 0x7352753252b6b573b2735273b7323270b3a9b7a8b26587a38793a9835273a371537170313270) = box27686_27_gram751_run0 :=
  box27686_27_gram751_run0_eq

def box27686_27_gram751 : Tree 12 := .close 19 0x7352753252b6b573b2735273b7323270b3a9b7a8b26587a38793a9835273a371537170313270
private theorem box27686_27_gram751_checked : box27686_27_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram749_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram751_run (by decide +kernel)

def box27686_27_gram749 : Tree 12 := .split 59 0xb265b573b792b265b573b792b265b573b792b265b573b792b265b573b792ba81b3a9b198b265b5738173b792a940b265b573b3a9b7a8b7839073ba8192a0a940b1988793b1939740b3a9b39898739073a0515031a940917497a387a392a3a983a273527350735371a341a041a940a98375a1a471a041 3 7 (2865599171173) box27686_27_gram750 box27686_27_gram751
private theorem box27686_27_gram749_checked : box27686_27_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram747_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram749_run box27686_27_gram749_left_eq box27686_27_gram749_right_eq box27686_27_gram750_checked box27686_27_gram751_checked

def box27686_27_gram747 : Tree 12 := .split 25 0x849398739840927380918471974084a78793849390738073987197404031327087a39173a0739143a471a371437197417031 1 10 (129705310144092) box27686_27_gram748 box27686_27_gram749
private theorem box27686_27_gram747_checked : box27686_27_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram746_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram747_run box27686_27_gram747_left_eq box27686_27_gram747_right_eq box27686_27_gram748_checked box27686_27_gram749_checked

private def box27686_27_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram746_right.bind (run row27686Orientation.signs 8 0x92739731403132709143a37143717031))).map Grid.toRows)
private def box27686_27_gram752_run0 : Option (Grid 12) := box27686_27_gram752_run0Rows.map Grid.ofRows
private theorem box27686_27_gram752_run0_eq : (box27686_27_gram746_right.bind (run row27686Orientation.signs 8 0x92739731403132709143a37143717031)) = box27686_27_gram752_run0 := by decide +kernel

private theorem box27686_27_gram752_run : box27686_27_gram746_right.bind (run row27686Orientation.signs 8 0x92739731403132709143a37143717031) = box27686_27_gram752_run0 :=
  box27686_27_gram752_run0_eq

private def box27686_27_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram752_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram752_left : Option (Grid 12) := box27686_27_gram752_leftRows.map Grid.ofRows
private theorem box27686_27_gram752_left_eq : splitChild? row27686Orientation.signs box27686_27_gram752_run0 0 0 1 10 (129705310144092) false = box27686_27_gram752_left := by decide +kernel

private def box27686_27_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram752_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram752_right : Option (Grid 12) := box27686_27_gram752_rightRows.map Grid.ofRows
private theorem box27686_27_gram752_right_eq : splitChild? row27686Orientation.signs box27686_27_gram752_run0 0 0 1 10 (129705310144092) true = box27686_27_gram752_right := by decide +kernel

private def box27686_27_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram752_left.bind (run row27686Orientation.signs 32 0xb562b28152b6b1a5ba73b573b2738273b732b7818741b7a8b398b198b26598a3b57352738173217384a1ba81b7818741a341a4903270a940b398b198917498a390a3b19397838173a0738471a05170515031a940b398b79487a387938493a98397839873a073507398715371a341974087a375a1a471a371))).map Grid.toRows)
private def box27686_27_gram753_run0 : Option (Grid 12) := box27686_27_gram753_run0Rows.map Grid.ofRows
private theorem box27686_27_gram753_run0_eq : (box27686_27_gram752_left.bind (run row27686Orientation.signs 32 0xb562b28152b6b1a5ba73b573b2738273b732b7818741b7a8b398b198b26598a3b57352738173217384a1ba81b7818741a341a4903270a940b398b198917498a390a3b19397838173a0738471a05170515031a940b398b79487a387938493a98397839873a073507398715371a341974087a375a1a471a371)) = box27686_27_gram753_run0 := by decide +kernel

private def box27686_27_gram753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram753_run0.bind (run row27686Orientation.signs 28 0xb562b28152b6b1a5ba73b573b2738273b732b7818741b7a8b398b198b26598a3b57352738173217384a1ba81b7818741a341a4903270a940))).map Grid.toRows)
private def box27686_27_gram753_run32 : Option (Grid 12) := box27686_27_gram753_run32Rows.map Grid.ofRows
private theorem box27686_27_gram753_run32_eq : (box27686_27_gram753_run0.bind (run row27686Orientation.signs 28 0xb562b28152b6b1a5ba73b573b2738273b732b7818741b7a8b398b198b26598a3b57352738173217384a1ba81b7818741a341a4903270a940)) = box27686_27_gram753_run32 := by decide +kernel

private theorem box27686_27_gram753_run : box27686_27_gram752_left.bind (run row27686Orientation.signs 60 0xb562b28152b6b1a5ba73b573b2738273b732b7818741b7a8b398b198b26598a3b57352738173217384a1ba81b7818741a341a4903270a940b398b198917498a390a3b19397838173a0738471a05170515031a940b398b79487a387938493a98397839873a073507398715371a341974087a375a1a471a371) = box27686_27_gram753_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb562b28152b6b1a5ba73b573b2738273b732b7818741b7a8b398b198b26598a3b57352738173217384a1ba81b7818741a341a4903270a940b398b198917498a390a3b19397838173a0738471a05170515031a940b398b79487a387938493a98397839873a073507398715371a341974087a375a1a471a371 box27686_27_gram753_run0_eq (box27686_27_gram753_run32_eq)

def box27686_27_gram753 : Tree 12 := .close 60 0xb562b28152b6b1a5ba73b573b2738273b732b7818741b7a8b398b198b26598a3b57352738173217384a1ba81b7818741a341a4903270a940b398b198917498a390a3b19397838173a0738471a05170515031a940b398b79487a387938493a98397839873a073507398715371a341974087a375a1a471a371
private theorem box27686_27_gram753_checked : box27686_27_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram752_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram753_run (by decide +kernel)

private def box27686_27_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram752_right.bind (run row27686Orientation.signs 17 0xa940a983984080738471a05184a787a384939871a341a041974087a387a175a1a471))).map Grid.toRows)
private def box27686_27_gram754_run0 : Option (Grid 12) := box27686_27_gram754_run0Rows.map Grid.ofRows
private theorem box27686_27_gram754_run0_eq : (box27686_27_gram752_right.bind (run row27686Orientation.signs 17 0xa940a983984080738471a05184a787a384939871a341a041974087a387a175a1a471)) = box27686_27_gram754_run0 := by decide +kernel

private theorem box27686_27_gram754_run : box27686_27_gram752_right.bind (run row27686Orientation.signs 17 0xa940a983984080738471a05184a787a384939871a341a041974087a387a175a1a471) = box27686_27_gram754_run0 :=
  box27686_27_gram754_run0_eq

private def box27686_27_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram754_run0 0 0 3 7 (2865599171173) false).map Grid.toRows)
private def box27686_27_gram754_left : Option (Grid 12) := box27686_27_gram754_leftRows.map Grid.ofRows
private theorem box27686_27_gram754_left_eq : splitChild? row27686Orientation.signs box27686_27_gram754_run0 0 0 3 7 (2865599171173) false = box27686_27_gram754_left := by decide +kernel

private def box27686_27_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram754_run0 0 0 3 7 (2865599171173) true).map Grid.toRows)
private def box27686_27_gram754_right : Option (Grid 12) := box27686_27_gram754_rightRows.map Grid.ofRows
private theorem box27686_27_gram754_right_eq : splitChild? row27686Orientation.signs box27686_27_gram754_run0 0 0 3 7 (2865599171173) true = box27686_27_gram754_right := by decide +kernel

private def box27686_27_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram754_left.bind (run row27686Orientation.signs 32 0x52b6b573b7a8b3a8b2a8ba93b375b732b375b265b573b792b265b5738273b398b783987392a0a9409740b398b79497a387a392a390a38793a9839873a2735273a073a34140313270a940974087a390a3a983a073a371537143717031))).map Grid.toRows)
private def box27686_27_gram755_run0 : Option (Grid 12) := box27686_27_gram755_run0Rows.map Grid.ofRows
private theorem box27686_27_gram755_run0_eq : (box27686_27_gram754_left.bind (run row27686Orientation.signs 32 0x52b6b573b7a8b3a8b2a8ba93b375b732b375b265b573b792b265b5738273b398b783987392a0a9409740b398b79497a387a392a390a38793a9839873a2735273a073a34140313270a940974087a390a3a983a073a371537143717031)) = box27686_27_gram755_run0 := by decide +kernel

private def box27686_27_gram755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram755_run0.bind (run row27686Orientation.signs 14 0x52b6b573b7a8b3a8b2a8ba93b375b732b375b265b573b792b265b573))).map Grid.toRows)
private def box27686_27_gram755_run32 : Option (Grid 12) := box27686_27_gram755_run32Rows.map Grid.ofRows
private theorem box27686_27_gram755_run32_eq : (box27686_27_gram755_run0.bind (run row27686Orientation.signs 14 0x52b6b573b7a8b3a8b2a8ba93b375b732b375b265b573b792b265b573)) = box27686_27_gram755_run32 := by decide +kernel

private theorem box27686_27_gram755_run : box27686_27_gram754_left.bind (run row27686Orientation.signs 46 0x52b6b573b7a8b3a8b2a8ba93b375b732b375b265b573b792b265b5738273b398b783987392a0a9409740b398b79497a387a392a390a38793a9839873a2735273a073a34140313270a940974087a390a3a983a073a371537143717031) = box27686_27_gram755_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b573b7a8b3a8b2a8ba93b375b732b375b265b573b792b265b5738273b398b783987392a0a9409740b398b79497a387a392a390a38793a9839873a2735273a073a34140313270a940974087a390a3a983a073a371537143717031 box27686_27_gram755_run0_eq (box27686_27_gram755_run32_eq)

def box27686_27_gram755 : Tree 12 := .close 46 0x52b6b573b7a8b3a8b2a8ba93b375b732b375b265b573b792b265b5738273b398b783987392a0a9409740b398b79497a387a392a390a38793a9839873a2735273a073a34140313270a940974087a390a3a983a073a371537143717031
private theorem box27686_27_gram755_checked : box27686_27_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram754_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram755_run (by decide +kernel)

private def box27686_27_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram754_right.bind (run row27686Orientation.signs 30 0x52b6b573b273b732b7a8b265b573ba81b781b398b198b7948793b1939873917381739740b3989783987352734031327087a38793a371537143717031))).map Grid.toRows)
private def box27686_27_gram756_run0 : Option (Grid 12) := box27686_27_gram756_run0Rows.map Grid.ofRows
private theorem box27686_27_gram756_run0_eq : (box27686_27_gram754_right.bind (run row27686Orientation.signs 30 0x52b6b573b273b732b7a8b265b573ba81b781b398b198b7948793b1939873917381739740b3989783987352734031327087a38793a371537143717031)) = box27686_27_gram756_run0 := by decide +kernel

private theorem box27686_27_gram756_run : box27686_27_gram754_right.bind (run row27686Orientation.signs 30 0x52b6b573b273b732b7a8b265b573ba81b781b398b198b7948793b1939873917381739740b3989783987352734031327087a38793a371537143717031) = box27686_27_gram756_run0 :=
  box27686_27_gram756_run0_eq

def box27686_27_gram756 : Tree 12 := .close 30 0x52b6b573b273b732b7a8b265b573ba81b781b398b198b7948793b1939873917381739740b3989783987352734031327087a38793a371537143717031
private theorem box27686_27_gram756_checked : box27686_27_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram754_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram756_run (by decide +kernel)

def box27686_27_gram754 : Tree 12 := .split 17 0xa940a983984080738471a05184a787a384939871a341a041974087a387a175a1a471 3 7 (2865599171173) box27686_27_gram755 box27686_27_gram756
private theorem box27686_27_gram754_checked : box27686_27_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram752_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram754_run box27686_27_gram754_left_eq box27686_27_gram754_right_eq box27686_27_gram755_checked box27686_27_gram756_checked

def box27686_27_gram752 : Tree 12 := .split 8 0x92739731403132709143a37143717031 1 10 (129705310144092) box27686_27_gram753 box27686_27_gram754
private theorem box27686_27_gram752_checked : box27686_27_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram746_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram752_run box27686_27_gram752_left_eq box27686_27_gram752_right_eq box27686_27_gram753_checked box27686_27_gram754_checked

def box27686_27_gram746 : Tree 12 := .split 2 0x91434371 1 7 (-107299416468304) box27686_27_gram747 box27686_27_gram752
private theorem box27686_27_gram746_checked : box27686_27_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram745_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram746_run box27686_27_gram746_left_eq box27686_27_gram746_right_eq box27686_27_gram747_checked box27686_27_gram752_checked

private theorem box27686_27_gram757_run : box27686_27_gram745_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram745_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram745_right

private def box27686_27_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram745_right 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram757_left : Option (Grid 12) := box27686_27_gram757_leftRows.map Grid.ofRows
private theorem box27686_27_gram757_left_eq : splitChild? row27686Orientation.signs box27686_27_gram745_right 0 0 1 7 (-107299416468304) false = box27686_27_gram757_left := by decide +kernel

private def box27686_27_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram745_right 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram757_right : Option (Grid 12) := box27686_27_gram757_rightRows.map Grid.ofRows
private theorem box27686_27_gram757_right_eq : splitChild? row27686Orientation.signs box27686_27_gram745_right 0 0 1 7 (-107299416468304) true = box27686_27_gram757_right := by decide +kernel

private def box27686_27_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram757_left.bind (run row27686Orientation.signs 26 0x97409073974097a3a983a940984084a787938493a9839073807398719740914087a3a0735073a34140319143a471437197417031))).map Grid.toRows)
private def box27686_27_gram758_run0 : Option (Grid 12) := box27686_27_gram758_run0Rows.map Grid.ofRows
private theorem box27686_27_gram758_run0_eq : (box27686_27_gram757_left.bind (run row27686Orientation.signs 26 0x97409073974097a3a983a940984084a787938493a9839073807398719740914087a3a0735073a34140319143a471437197417031)) = box27686_27_gram758_run0 := by decide +kernel

private theorem box27686_27_gram758_run : box27686_27_gram757_left.bind (run row27686Orientation.signs 26 0x97409073974097a3a983a940984084a787938493a9839073807398719740914087a3a0735073a34140319143a471437197417031) = box27686_27_gram758_run0 :=
  box27686_27_gram758_run0_eq

private def box27686_27_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram758_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram758_left : Option (Grid 12) := box27686_27_gram758_leftRows.map Grid.ofRows
private theorem box27686_27_gram758_left_eq : splitChild? row27686Orientation.signs box27686_27_gram758_run0 0 0 1 10 (129705310144092) false = box27686_27_gram758_left := by decide +kernel

private def box27686_27_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram758_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram758_right : Option (Grid 12) := box27686_27_gram758_rightRows.map Grid.ofRows
private theorem box27686_27_gram758_right_eq : splitChild? row27686Orientation.signs box27686_27_gram758_run0 0 0 1 10 (129705310144092) true = box27686_27_gram758_right := by decide +kernel

private def box27686_27_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram758_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341))).map Grid.toRows)
private def box27686_27_gram759_run0 : Option (Grid 12) := box27686_27_gram759_run0Rows.map Grid.ofRows
private theorem box27686_27_gram759_run0_eq : (box27686_27_gram758_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341)) = box27686_27_gram759_run0 := by decide +kernel

private theorem box27686_27_gram759_run : box27686_27_gram758_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341) = box27686_27_gram759_run0 :=
  box27686_27_gram759_run0_eq

def box27686_27_gram759 : Tree 12 := .close 4 0xa094a983a471a341
private theorem box27686_27_gram759_checked : box27686_27_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram758_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram759_run (by decide +kernel)

private def box27686_27_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram758_right.bind (run row27686Orientation.signs 15 0xa09790a4a09497a390a3a983a073a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_27_gram760_run0 : Option (Grid 12) := box27686_27_gram760_run0Rows.map Grid.ofRows
private theorem box27686_27_gram760_run0_eq : (box27686_27_gram758_right.bind (run row27686Orientation.signs 15 0xa09790a4a09497a390a3a983a073a341a490a940a983a073a471a051a341)) = box27686_27_gram760_run0 := by decide +kernel

private theorem box27686_27_gram760_run : box27686_27_gram758_right.bind (run row27686Orientation.signs 15 0xa09790a4a09497a390a3a983a073a341a490a940a983a073a471a051a341) = box27686_27_gram760_run0 :=
  box27686_27_gram760_run0_eq

def box27686_27_gram760 : Tree 12 := .close 15 0xa09790a4a09497a390a3a983a073a341a490a940a983a073a471a051a341
private theorem box27686_27_gram760_checked : box27686_27_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram758_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram760_run (by decide +kernel)

def box27686_27_gram758 : Tree 12 := .split 26 0x97409073974097a3a983a940984084a787938493a9839073807398719740914087a3a0735073a34140319143a471437197417031 1 10 (129705310144092) box27686_27_gram759 box27686_27_gram760
private theorem box27686_27_gram758_checked : box27686_27_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram757_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram758_run box27686_27_gram758_left_eq box27686_27_gram758_right_eq box27686_27_gram759_checked box27686_27_gram760_checked

private def box27686_27_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram757_right.bind (run row27686Orientation.signs 22 0x84939840847184a78793849392739073807398719740914087a3a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_27_gram761_run0 : Option (Grid 12) := box27686_27_gram761_run0Rows.map Grid.ofRows
private theorem box27686_27_gram761_run0_eq : (box27686_27_gram757_right.bind (run row27686Orientation.signs 22 0x84939840847184a78793849392739073807398719740914087a3a3419731403132709143a471a37143717031)) = box27686_27_gram761_run0 := by decide +kernel

private theorem box27686_27_gram761_run : box27686_27_gram757_right.bind (run row27686Orientation.signs 22 0x84939840847184a78793849392739073807398719740914087a3a3419731403132709143a471a37143717031) = box27686_27_gram761_run0 :=
  box27686_27_gram761_run0_eq

private def box27686_27_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram761_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram761_left : Option (Grid 12) := box27686_27_gram761_leftRows.map Grid.ofRows
private theorem box27686_27_gram761_left_eq : splitChild? row27686Orientation.signs box27686_27_gram761_run0 0 0 1 10 (129705310144092) false = box27686_27_gram761_left := by decide +kernel

private def box27686_27_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram761_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram761_right : Option (Grid 12) := box27686_27_gram761_rightRows.map Grid.ofRows
private theorem box27686_27_gram761_right_eq : splitChild? row27686Orientation.signs box27686_27_gram761_run0 0 0 1 10 (129705310144092) true = box27686_27_gram761_right := by decide +kernel

private def box27686_27_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram761_left.bind (run row27686Orientation.signs 16 0x40a880a4a09490a3a9838073a341a490a940984087a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_27_gram762_run0 : Option (Grid 12) := box27686_27_gram762_run0Rows.map Grid.ofRows
private theorem box27686_27_gram762_run0_eq : (box27686_27_gram761_left.bind (run row27686Orientation.signs 16 0x40a880a4a09490a3a9838073a341a490a940984087a3a983a073a471a371a341)) = box27686_27_gram762_run0 := by decide +kernel

private theorem box27686_27_gram762_run : box27686_27_gram761_left.bind (run row27686Orientation.signs 16 0x40a880a4a09490a3a9838073a341a490a940984087a3a983a073a471a371a341) = box27686_27_gram762_run0 :=
  box27686_27_gram762_run0_eq

def box27686_27_gram762 : Tree 12 := .close 16 0x40a880a4a09490a3a9838073a341a490a940984087a3a983a073a471a371a341
private theorem box27686_27_gram762_checked : box27686_27_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram762_run (by decide +kernel)

private def box27686_27_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram761_right.bind (run row27686Orientation.signs 14 0xb783b39887939873b79497a387a3a341a940a983a07375a1a471a341))).map Grid.toRows)
private def box27686_27_gram763_run0 : Option (Grid 12) := box27686_27_gram763_run0Rows.map Grid.ofRows
private theorem box27686_27_gram763_run0_eq : (box27686_27_gram761_right.bind (run row27686Orientation.signs 14 0xb783b39887939873b79497a387a3a341a940a983a07375a1a471a341)) = box27686_27_gram763_run0 := by decide +kernel

private theorem box27686_27_gram763_run : box27686_27_gram761_right.bind (run row27686Orientation.signs 14 0xb783b39887939873b79497a387a3a341a940a983a07375a1a471a341) = box27686_27_gram763_run0 :=
  box27686_27_gram763_run0_eq

private def box27686_27_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram763_run0 0 0 3 7 (14642421266281) false).map Grid.toRows)
private def box27686_27_gram763_left : Option (Grid 12) := box27686_27_gram763_leftRows.map Grid.ofRows
private theorem box27686_27_gram763_left_eq : splitChild? row27686Orientation.signs box27686_27_gram763_run0 0 0 3 7 (14642421266281) false = box27686_27_gram763_left := by decide +kernel

private def box27686_27_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram763_run0 0 0 3 7 (14642421266281) true).map Grid.toRows)
private def box27686_27_gram763_right : Option (Grid 12) := box27686_27_gram763_rightRows.map Grid.ofRows
private theorem box27686_27_gram763_right_eq : splitChild? row27686Orientation.signs box27686_27_gram763_run0 0 0 3 7 (14642421266281) true = box27686_27_gram763_right := by decide +kernel

private def box27686_27_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram763_left.bind (run row27686Orientation.signs 32 0x735252b6b2a3b573ba32b732b781b398b198b265b794b19397839873b573a273527391738173b792a34192a03270a9409740b398b265b79497a387a392a390a38793a9839873b573a2735273a073a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram764_run0 : Option (Grid 12) := box27686_27_gram764_run0Rows.map Grid.ofRows
private theorem box27686_27_gram764_run0_eq : (box27686_27_gram763_left.bind (run row27686Orientation.signs 32 0x735252b6b2a3b573ba32b732b781b398b198b265b794b19397839873b573a273527391738173b792a34192a03270a9409740b398b265b79497a387a392a390a38793a9839873b573a2735273a073a3715371437170313270)) = box27686_27_gram764_run0 := by decide +kernel

private def box27686_27_gram764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram764_run0.bind (run row27686Orientation.signs 12 0x735252b6b2a3b573ba32b732b781b398b198b265b794b193))).map Grid.toRows)
private def box27686_27_gram764_run32 : Option (Grid 12) := box27686_27_gram764_run32Rows.map Grid.ofRows
private theorem box27686_27_gram764_run32_eq : (box27686_27_gram764_run0.bind (run row27686Orientation.signs 12 0x735252b6b2a3b573ba32b732b781b398b198b265b794b193)) = box27686_27_gram764_run32 := by decide +kernel

private theorem box27686_27_gram764_run : box27686_27_gram763_left.bind (run row27686Orientation.signs 44 0x735252b6b2a3b573ba32b732b781b398b198b265b794b19397839873b573a273527391738173b792a34192a03270a9409740b398b265b79497a387a392a390a38793a9839873b573a2735273a073a3715371437170313270) = box27686_27_gram764_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x735252b6b2a3b573ba32b732b781b398b198b265b794b19397839873b573a273527391738173b792a34192a03270a9409740b398b265b79497a387a392a390a38793a9839873b573a2735273a073a3715371437170313270 box27686_27_gram764_run0_eq (box27686_27_gram764_run32_eq)

def box27686_27_gram764 : Tree 12 := .close 44 0x735252b6b2a3b573ba32b732b781b398b198b265b794b19397839873b573a273527391738173b792a34192a03270a9409740b398b265b79497a387a392a390a38793a9839873b573a2735273a073a3715371437170313270
private theorem box27686_27_gram764_checked : box27686_27_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram763_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram764_run (by decide +kernel)

private def box27686_27_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram763_right.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b281b57182b9b7a8b2a8b398b19852b6b1a5b2659174b2a392a3879397839873b573a27382738173ba81b781a34192a0a490a9409740b398b198b794917498a387a390a38793b193a983978398735273817321738741a34140313270a940974084a787a390a38493a9838173a073a371537143717031))).map Grid.toRows)
private def box27686_27_gram765_run0 : Option (Grid 12) := box27686_27_gram765_run0Rows.map Grid.ofRows
private theorem box27686_27_gram765_run0_eq : (box27686_27_gram763_right.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b281b57182b9b7a8b2a8b398b19852b6b1a5b2659174b2a392a3879397839873b573a27382738173ba81b781a34192a0a490a9409740b398b198b794917498a387a390a38793b193a983978398735273817321738741a34140313270a940974084a787a390a38493a9838173a073a371537143717031)) = box27686_27_gram765_run0 := by decide +kernel

private def box27686_27_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram765_run0.bind (run row27686Orientation.signs 31 0xb25353b2b562b352b281b57182b9b7a8b2a8b398b19852b6b1a5b2659174b2a392a3879397839873b573a27382738173ba81b781a34192a0a490a9409740))).map Grid.toRows)
private def box27686_27_gram765_run32 : Option (Grid 12) := box27686_27_gram765_run32Rows.map Grid.ofRows
private theorem box27686_27_gram765_run32_eq : (box27686_27_gram765_run0.bind (run row27686Orientation.signs 31 0xb25353b2b562b352b281b57182b9b7a8b2a8b398b19852b6b1a5b2659174b2a392a3879397839873b573a27382738173ba81b781a34192a0a490a9409740)) = box27686_27_gram765_run32 := by decide +kernel

private theorem box27686_27_gram765_run : box27686_27_gram763_right.bind (run row27686Orientation.signs 63 0xb25353b2b562b352b281b57182b9b7a8b2a8b398b19852b6b1a5b2659174b2a392a3879397839873b573a27382738173ba81b781a34192a0a490a9409740b398b198b794917498a387a390a38793b193a983978398735273817321738741a34140313270a940974084a787a390a38493a9838173a073a371537143717031) = box27686_27_gram765_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb25353b2b562b352b281b57182b9b7a8b2a8b398b19852b6b1a5b2659174b2a392a3879397839873b573a27382738173ba81b781a34192a0a490a9409740b398b198b794917498a387a390a38793b193a983978398735273817321738741a34140313270a940974084a787a390a38493a9838173a073a371537143717031 box27686_27_gram765_run0_eq (box27686_27_gram765_run32_eq)

def box27686_27_gram765 : Tree 12 := .close 63 0xb25353b2b562b352b281b57182b9b7a8b2a8b398b19852b6b1a5b2659174b2a392a3879397839873b573a27382738173ba81b781a34192a0a490a9409740b398b198b794917498a387a390a38793b193a983978398735273817321738741a34140313270a940974084a787a390a38493a9838173a073a371537143717031
private theorem box27686_27_gram765_checked : box27686_27_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram763_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram765_run (by decide +kernel)

def box27686_27_gram763 : Tree 12 := .split 14 0xb783b39887939873b79497a387a3a341a940a983a07375a1a471a341 3 7 (14642421266281) box27686_27_gram764 box27686_27_gram765
private theorem box27686_27_gram763_checked : box27686_27_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram761_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram763_run box27686_27_gram763_left_eq box27686_27_gram763_right_eq box27686_27_gram764_checked box27686_27_gram765_checked

def box27686_27_gram761 : Tree 12 := .split 22 0x84939840847184a78793849392739073807398719740914087a3a3419731403132709143a471a37143717031 1 10 (129705310144092) box27686_27_gram762 box27686_27_gram763
private theorem box27686_27_gram761_checked : box27686_27_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram757_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram761_run box27686_27_gram761_left_eq box27686_27_gram761_right_eq box27686_27_gram762_checked box27686_27_gram763_checked

def box27686_27_gram757 : Tree 12 := .split 0 0x0 1 7 (-107299416468304) box27686_27_gram758 box27686_27_gram761
private theorem box27686_27_gram757_checked : box27686_27_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram745_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram757_run box27686_27_gram757_left_eq box27686_27_gram757_right_eq box27686_27_gram758_checked box27686_27_gram761_checked

def box27686_27_gram745 : Tree 12 := .split 0 0x0 3 7 (8754010218727) box27686_27_gram746 box27686_27_gram757
theorem box27686_27_gram745_checked : box27686_27_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram744_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram745_run box27686_27_gram745_left_eq box27686_27_gram745_right_eq box27686_27_gram746_checked box27686_27_gram757_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
