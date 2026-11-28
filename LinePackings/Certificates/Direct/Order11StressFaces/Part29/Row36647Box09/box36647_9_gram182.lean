module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram181_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_9_gram182_run0 : Option (Grid 11) := box36647_9_gram182_run0Rows.map Grid.ofRows
private theorem box36647_9_gram182_run0_eq : (box36647_9_gram181_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_9_gram182_run0 := by decide +kernel

private theorem box36647_9_gram182_run : box36647_9_gram181_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_9_gram182_run0 :=
  box36647_9_gram182_run0_eq

private def box36647_9_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram182_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram182_left : Option (Grid 11) := box36647_9_gram182_leftRows.map Grid.ofRows
private theorem box36647_9_gram182_left_eq : splitChild? row36647Orientation.signs box36647_9_gram182_run0 0 0 4 5 (22478031068008) false = box36647_9_gram182_left := by decide +kernel

private def box36647_9_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram182_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram182_right : Option (Grid 11) := box36647_9_gram182_rightRows.map Grid.ofRows
private theorem box36647_9_gram182_right_eq : splitChild? row36647Orientation.signs box36647_9_gram182_run0 0 0 4 5 (22478031068008) true = box36647_9_gram182_right := by decide +kernel

private def box36647_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram182_left.bind (run row36647Orientation.signs 8 0x615243a8a4652165a452615242a621a6426561949154a451))).map Grid.toRows)
private def box36647_9_gram183_run0 : Option (Grid 11) := box36647_9_gram183_run0Rows.map Grid.ofRows
private theorem box36647_9_gram183_run0_eq : (box36647_9_gram182_left.bind (run row36647Orientation.signs 8 0x615243a8a4652165a452615242a621a6426561949154a451)) = box36647_9_gram183_run0 := by decide +kernel

private def box36647_9_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram183_run0.bind (run row36647Orientation.signs 4 0x615243a8a4652165))).map Grid.toRows)
private def box36647_9_gram183_run8 : Option (Grid 11) := box36647_9_gram183_run8Rows.map Grid.ofRows
private theorem box36647_9_gram183_run8_eq : (box36647_9_gram183_run0.bind (run row36647Orientation.signs 4 0x615243a8a4652165)) = box36647_9_gram183_run8 := by decide +kernel

private theorem box36647_9_gram183_run : box36647_9_gram182_left.bind (run row36647Orientation.signs 12 0x615243a8a4652165a452615242a621a6426561949154a451) = box36647_9_gram183_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x615243a8a4652165a452615242a621a6426561949154a451 box36647_9_gram183_run0_eq (box36647_9_gram183_run8_eq)

private def box36647_9_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram183_run8 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram183_left : Option (Grid 11) := box36647_9_gram183_leftRows.map Grid.ofRows
private theorem box36647_9_gram183_left_eq : splitChild? row36647Orientation.signs box36647_9_gram183_run8 0 0 4 6 (-173368048372835) false = box36647_9_gram183_left := by decide +kernel

private def box36647_9_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram183_run8 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram183_right : Option (Grid 11) := box36647_9_gram183_rightRows.map Grid.ofRows
private theorem box36647_9_gram183_right_eq : splitChild? row36647Orientation.signs box36647_9_gram183_run8 0 0 4 6 (-173368048372835) true = box36647_9_gram183_right := by decide +kernel

private def box36647_9_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram183_left.bind (run row36647Orientation.signs 5 0x86a46194915486949564))).map Grid.toRows)
private def box36647_9_gram184_run0 : Option (Grid 11) := box36647_9_gram184_run0Rows.map Grid.ofRows
private theorem box36647_9_gram184_run0_eq : (box36647_9_gram183_left.bind (run row36647Orientation.signs 5 0x86a46194915486949564)) = box36647_9_gram184_run0 := by decide +kernel

private theorem box36647_9_gram184_run : box36647_9_gram183_left.bind (run row36647Orientation.signs 5 0x86a46194915486949564) = box36647_9_gram184_run0 :=
  box36647_9_gram184_run0_eq

private def box36647_9_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram184_run0 0 0 5 6 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram184_left : Option (Grid 11) := box36647_9_gram184_leftRows.map Grid.ofRows
private theorem box36647_9_gram184_left_eq : splitChild? row36647Orientation.signs box36647_9_gram184_run0 0 0 5 6 (110497207829156) false = box36647_9_gram184_left := by decide +kernel

private def box36647_9_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram184_run0 0 0 5 6 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram184_right : Option (Grid 11) := box36647_9_gram184_rightRows.map Grid.ofRows
private theorem box36647_9_gram184_right_eq : splitChild? row36647Orientation.signs box36647_9_gram184_run0 0 0 5 6 (110497207829156) true = box36647_9_gram184_right := by decide +kernel

private def box36647_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram184_left.bind (run row36647Orientation.signs 8 0x85a69586865485a69864865485a6865460525061502185a6a26521656152))).map Grid.toRows)
private def box36647_9_gram185_run0 : Option (Grid 11) := box36647_9_gram185_run0Rows.map Grid.ofRows
private theorem box36647_9_gram185_run0_eq : (box36647_9_gram184_left.bind (run row36647Orientation.signs 8 0x85a69586865485a69864865485a6865460525061502185a6a26521656152)) = box36647_9_gram185_run0 := by decide +kernel

private def box36647_9_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram185_run0.bind (run row36647Orientation.signs 7 0x85a69586865485a69864865485a6))).map Grid.toRows)
private def box36647_9_gram185_run8 : Option (Grid 11) := box36647_9_gram185_run8Rows.map Grid.ofRows
private theorem box36647_9_gram185_run8_eq : (box36647_9_gram185_run0.bind (run row36647Orientation.signs 7 0x85a69586865485a69864865485a6)) = box36647_9_gram185_run8 := by decide +kernel

private theorem box36647_9_gram185_run : box36647_9_gram184_left.bind (run row36647Orientation.signs 15 0x85a69586865485a69864865485a6865460525061502185a6a26521656152) = box36647_9_gram185_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a69586865485a69864865485a6865460525061502185a6a26521656152 box36647_9_gram185_run0_eq (box36647_9_gram185_run8_eq)

private def box36647_9_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram185_run8 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram185_left : Option (Grid 11) := box36647_9_gram185_leftRows.map Grid.ofRows
private theorem box36647_9_gram185_left_eq : splitChild? row36647Orientation.signs box36647_9_gram185_run8 0 0 4 5 (9903862959273) false = box36647_9_gram185_left := by decide +kernel

private def box36647_9_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram185_run8 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram185_right : Option (Grid 11) := box36647_9_gram185_rightRows.map Grid.ofRows
private theorem box36647_9_gram185_right_eq : splitChild? row36647Orientation.signs box36647_9_gram185_run8 0 0 4 5 (9903862959273) true = box36647_9_gram185_right := by decide +kernel

private def box36647_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram185_left.bind (run row36647Orientation.signs 8 0x40814051502121808120821082a681658065819485648654915460525041))).map Grid.toRows)
private def box36647_9_gram186_run0 : Option (Grid 11) := box36647_9_gram186_run0Rows.map Grid.ofRows
private theorem box36647_9_gram186_run0_eq : (box36647_9_gram185_left.bind (run row36647Orientation.signs 8 0x40814051502121808120821082a681658065819485648654915460525041)) = box36647_9_gram186_run0 := by decide +kernel

private def box36647_9_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram186_run0.bind (run row36647Orientation.signs 7 0x40814051502121808120821082a6))).map Grid.toRows)
private def box36647_9_gram186_run8 : Option (Grid 11) := box36647_9_gram186_run8Rows.map Grid.ofRows
private theorem box36647_9_gram186_run8_eq : (box36647_9_gram186_run0.bind (run row36647Orientation.signs 7 0x40814051502121808120821082a6)) = box36647_9_gram186_run8 := by decide +kernel

private theorem box36647_9_gram186_run : box36647_9_gram185_left.bind (run row36647Orientation.signs 15 0x40814051502121808120821082a681658065819485648654915460525041) = box36647_9_gram186_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x40814051502121808120821082a681658065819485648654915460525041 box36647_9_gram186_run0_eq (box36647_9_gram186_run8_eq)

def box36647_9_gram186 : Tree 11 := .close 15 0x40814051502121808120821082a681658065819485648654915460525041
private theorem box36647_9_gram186_checked : box36647_9_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram185_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram186_run (by decide +kernel)

private def box36647_9_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram185_right.bind (run row36647Orientation.signs 8 0x8230325443823210539793823120821092a682a6958681658194a9849864865491548054405150219586a46542652165806585946154))).map Grid.toRows)
private def box36647_9_gram187_run0 : Option (Grid 11) := box36647_9_gram187_run0Rows.map Grid.ofRows
private theorem box36647_9_gram187_run0_eq : (box36647_9_gram185_right.bind (run row36647Orientation.signs 8 0x8230325443823210539793823120821092a682a6958681658194a9849864865491548054405150219586a46542652165806585946154)) = box36647_9_gram187_run0 := by decide +kernel

private def box36647_9_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram187_run0.bind (run row36647Orientation.signs 8 0x8230325443823210539793823120821092a682a6958681658194a98498648654915480544051))).map Grid.toRows)
private def box36647_9_gram187_run8 : Option (Grid 11) := box36647_9_gram187_run8Rows.map Grid.ofRows
private theorem box36647_9_gram187_run8_eq : (box36647_9_gram187_run0.bind (run row36647Orientation.signs 8 0x8230325443823210539793823120821092a682a6958681658194a98498648654915480544051)) = box36647_9_gram187_run8 := by decide +kernel

private def box36647_9_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram187_run8.bind (run row36647Orientation.signs 8 0x8230325443823210539793823120821092a682a69586))).map Grid.toRows)
private def box36647_9_gram187_run16 : Option (Grid 11) := box36647_9_gram187_run16Rows.map Grid.ofRows
private theorem box36647_9_gram187_run16_eq : (box36647_9_gram187_run8.bind (run row36647Orientation.signs 8 0x8230325443823210539793823120821092a682a69586)) = box36647_9_gram187_run16 := by decide +kernel

private def box36647_9_gram187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram187_run16.bind (run row36647Orientation.signs 3 0x823032544382))).map Grid.toRows)
private def box36647_9_gram187_run24 : Option (Grid 11) := box36647_9_gram187_run24Rows.map Grid.ofRows
private theorem box36647_9_gram187_run24_eq : (box36647_9_gram187_run16.bind (run row36647Orientation.signs 3 0x823032544382)) = box36647_9_gram187_run24 := by decide +kernel

private theorem box36647_9_gram187_run : box36647_9_gram185_right.bind (run row36647Orientation.signs 27 0x8230325443823210539793823120821092a682a6958681658194a9849864865491548054405150219586a46542652165806585946154) = box36647_9_gram187_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x8230325443823210539793823120821092a682a6958681658194a9849864865491548054405150219586a46542652165806585946154 box36647_9_gram187_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x8230325443823210539793823120821092a682a6958681658194a98498648654915480544051 box36647_9_gram187_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x8230325443823210539793823120821092a682a69586 box36647_9_gram187_run16_eq (box36647_9_gram187_run24_eq)))

def box36647_9_gram187 : Tree 11 := .close 27 0x8230325443823210539793823120821092a682a6958681658194a9849864865491548054405150219586a46542652165806585946154
private theorem box36647_9_gram187_checked : box36647_9_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram185_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram187_run (by decide +kernel)

def box36647_9_gram185 : Tree 11 := .split 15 0x85a69586865485a69864865485a6865460525061502185a6a26521656152 4 5 (9903862959273) box36647_9_gram186 box36647_9_gram187
private theorem box36647_9_gram185_checked : box36647_9_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram184_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram185_run box36647_9_gram185_left_eq box36647_9_gram185_right_eq box36647_9_gram186_checked box36647_9_gram187_checked

private def box36647_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram184_right.bind (run row36647Orientation.signs 8 0x85a6865485a69586865485a69864865485a6865485a6865460525061502185a6a26521656152))).map Grid.toRows)
private def box36647_9_gram188_run0 : Option (Grid 11) := box36647_9_gram188_run0Rows.map Grid.ofRows
private theorem box36647_9_gram188_run0_eq : (box36647_9_gram184_right.bind (run row36647Orientation.signs 8 0x85a6865485a69586865485a69864865485a6865485a6865460525061502185a6a26521656152)) = box36647_9_gram188_run0 := by decide +kernel

private def box36647_9_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram188_run0.bind (run row36647Orientation.signs 8 0x85a6865485a69586865485a69864865485a6865485a6))).map Grid.toRows)
private def box36647_9_gram188_run8 : Option (Grid 11) := box36647_9_gram188_run8Rows.map Grid.ofRows
private theorem box36647_9_gram188_run8_eq : (box36647_9_gram188_run0.bind (run row36647Orientation.signs 8 0x85a6865485a69586865485a69864865485a6865485a6)) = box36647_9_gram188_run8 := by decide +kernel

private def box36647_9_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram188_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_9_gram188_run16 : Option (Grid 11) := box36647_9_gram188_run16Rows.map Grid.ofRows
private theorem box36647_9_gram188_run16_eq : (box36647_9_gram188_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_9_gram188_run16 := by decide +kernel

private theorem box36647_9_gram188_run : box36647_9_gram184_right.bind (run row36647Orientation.signs 19 0x85a6865485a69586865485a69864865485a6865485a6865460525061502185a6a26521656152) = box36647_9_gram188_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x85a6865485a69586865485a69864865485a6865485a6865460525061502185a6a26521656152 box36647_9_gram188_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865485a69586865485a69864865485a6865485a6 box36647_9_gram188_run8_eq (box36647_9_gram188_run16_eq))

private def box36647_9_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram188_run16 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram188_left : Option (Grid 11) := box36647_9_gram188_leftRows.map Grid.ofRows
private theorem box36647_9_gram188_left_eq : splitChild? row36647Orientation.signs box36647_9_gram188_run16 0 0 4 5 (9903862959273) false = box36647_9_gram188_left := by decide +kernel

private def box36647_9_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram188_run16 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram188_right : Option (Grid 11) := box36647_9_gram188_rightRows.map Grid.ofRows
private theorem box36647_9_gram188_right_eq : splitChild? row36647Orientation.signs box36647_9_gram188_run16 0 0 4 5 (9903862959273) true = box36647_9_gram188_right := by decide +kernel

private def box36647_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram188_left.bind (run row36647Orientation.signs 8 0x5210508686a560855084865440828652805260524052854250212180821085a682a6508642658165806585948194986495648654915460525041))).map Grid.toRows)
private def box36647_9_gram189_run0 : Option (Grid 11) := box36647_9_gram189_run0Rows.map Grid.ofRows
private theorem box36647_9_gram189_run0_eq : (box36647_9_gram188_left.bind (run row36647Orientation.signs 8 0x5210508686a560855084865440828652805260524052854250212180821085a682a6508642658165806585948194986495648654915460525041)) = box36647_9_gram189_run0 := by decide +kernel

private def box36647_9_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram189_run0.bind (run row36647Orientation.signs 8 0x5210508686a560855084865440828652805260524052854250212180821085a682a65086426581658065))).map Grid.toRows)
private def box36647_9_gram189_run8 : Option (Grid 11) := box36647_9_gram189_run8Rows.map Grid.ofRows
private theorem box36647_9_gram189_run8_eq : (box36647_9_gram189_run0.bind (run row36647Orientation.signs 8 0x5210508686a560855084865440828652805260524052854250212180821085a682a65086426581658065)) = box36647_9_gram189_run8 := by decide +kernel

private def box36647_9_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram189_run8.bind (run row36647Orientation.signs 8 0x5210508686a56085508486544082865280526052405285425021))).map Grid.toRows)
private def box36647_9_gram189_run16 : Option (Grid 11) := box36647_9_gram189_run16Rows.map Grid.ofRows
private theorem box36647_9_gram189_run16_eq : (box36647_9_gram189_run8.bind (run row36647Orientation.signs 8 0x5210508686a56085508486544082865280526052405285425021)) = box36647_9_gram189_run16 := by decide +kernel

private def box36647_9_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram189_run16.bind (run row36647Orientation.signs 5 0x5210508686a560855084))).map Grid.toRows)
private def box36647_9_gram189_run24 : Option (Grid 11) := box36647_9_gram189_run24Rows.map Grid.ofRows
private theorem box36647_9_gram189_run24_eq : (box36647_9_gram189_run16.bind (run row36647Orientation.signs 5 0x5210508686a560855084)) = box36647_9_gram189_run24 := by decide +kernel

private theorem box36647_9_gram189_run : box36647_9_gram188_left.bind (run row36647Orientation.signs 29 0x5210508686a560855084865440828652805260524052854250212180821085a682a6508642658165806585948194986495648654915460525041) = box36647_9_gram189_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x5210508686a560855084865440828652805260524052854250212180821085a682a6508642658165806585948194986495648654915460525041 box36647_9_gram189_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x5210508686a560855084865440828652805260524052854250212180821085a682a65086426581658065 box36647_9_gram189_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x5210508686a56085508486544082865280526052405285425021 box36647_9_gram189_run16_eq (box36647_9_gram189_run24_eq)))

def box36647_9_gram189 : Tree 11 := .close 29 0x5210508686a560855084865440828652805260524052854250212180821085a682a6508642658165806585948194986495648654915460525041
private theorem box36647_9_gram189_checked : box36647_9_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram188_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram189_run (by decide +kernel)

private theorem box36647_9_gram190_run : box36647_9_gram188_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram188_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram188_right

private def box36647_9_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram188_right 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram190_left : Option (Grid 11) := box36647_9_gram190_leftRows.map Grid.ofRows
private theorem box36647_9_gram190_left_eq : splitChild? row36647Orientation.signs box36647_9_gram188_right 0 0 4 6 (-185942216481570) false = box36647_9_gram190_left := by decide +kernel

private def box36647_9_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram188_right 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram190_right : Option (Grid 11) := box36647_9_gram190_rightRows.map Grid.ofRows
private theorem box36647_9_gram190_right_eq : splitChild? row36647Orientation.signs box36647_9_gram188_right 0 0 4 6 (-185942216481570) true = box36647_9_gram190_right := by decide +kernel

private def box36647_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram190_left.bind (run row36647Orientation.signs 8 0x821082a6806581948654915460525061502185a681652165869495646154))).map Grid.toRows)
private def box36647_9_gram191_run0 : Option (Grid 11) := box36647_9_gram191_run0Rows.map Grid.ofRows
private theorem box36647_9_gram191_run0_eq : (box36647_9_gram190_left.bind (run row36647Orientation.signs 8 0x821082a6806581948654915460525061502185a681652165869495646154)) = box36647_9_gram191_run0 := by decide +kernel

private def box36647_9_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram191_run0.bind (run row36647Orientation.signs 7 0x821082a680658194865491546052))).map Grid.toRows)
private def box36647_9_gram191_run8 : Option (Grid 11) := box36647_9_gram191_run8Rows.map Grid.ofRows
private theorem box36647_9_gram191_run8_eq : (box36647_9_gram191_run0.bind (run row36647Orientation.signs 7 0x821082a680658194865491546052)) = box36647_9_gram191_run8 := by decide +kernel

private theorem box36647_9_gram191_run : box36647_9_gram190_left.bind (run row36647Orientation.signs 15 0x821082a6806581948654915460525061502185a681652165869495646154) = box36647_9_gram191_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x821082a6806581948654915460525061502185a681652165869495646154 box36647_9_gram191_run0_eq (box36647_9_gram191_run8_eq)

def box36647_9_gram191 : Tree 11 := .close 15 0x821082a6806581948654915460525061502185a681652165869495646154
private theorem box36647_9_gram191_checked : box36647_9_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram190_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram191_run (by decide +kernel)

private def box36647_9_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram190_right.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a6749542658165806595648564816486546154))).map Grid.toRows)
private def box36647_9_gram192_run0 : Option (Grid 11) := box36647_9_gram192_run0Rows.map Grid.ofRows
private theorem box36647_9_gram192_run0_eq : (box36647_9_gram190_right.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a6749542658165806595648564816486546154)) = box36647_9_gram192_run0 := by decide +kernel

private def box36647_9_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram192_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a67495))).map Grid.toRows)
private def box36647_9_gram192_run8 : Option (Grid 11) := box36647_9_gram192_run8Rows.map Grid.ofRows
private theorem box36647_9_gram192_run8_eq : (box36647_9_gram192_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a67495)) = box36647_9_gram192_run8 := by decide +kernel

private def box36647_9_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram192_run8.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_9_gram192_run16 : Option (Grid 11) := box36647_9_gram192_run16Rows.map Grid.ofRows
private theorem box36647_9_gram192_run16_eq : (box36647_9_gram192_run8.bind (run row36647Orientation.signs 1 0x8073)) = box36647_9_gram192_run16 := by decide +kernel

private theorem box36647_9_gram192_run : box36647_9_gram190_right.bind (run row36647Orientation.signs 17 0x807387427042408180618120821082a6749542658165806595648564816486546154) = box36647_9_gram192_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x807387427042408180618120821082a6749542658165806595648564816486546154 box36647_9_gram192_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x807387427042408180618120821082a67495 box36647_9_gram192_run8_eq (box36647_9_gram192_run16_eq))

def box36647_9_gram192 : Tree 11 := .close 17 0x807387427042408180618120821082a6749542658165806595648564816486546154
private theorem box36647_9_gram192_checked : box36647_9_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram190_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram192_run (by decide +kernel)

def box36647_9_gram190 : Tree 11 := .split 0 0x0 4 6 (-185942216481570) box36647_9_gram191 box36647_9_gram192
private theorem box36647_9_gram190_checked : box36647_9_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram188_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram190_run box36647_9_gram190_left_eq box36647_9_gram190_right_eq box36647_9_gram191_checked box36647_9_gram192_checked

def box36647_9_gram188 : Tree 11 := .split 19 0x85a6865485a69586865485a69864865485a6865485a6865460525061502185a6a26521656152 4 5 (9903862959273) box36647_9_gram189 box36647_9_gram190
private theorem box36647_9_gram188_checked : box36647_9_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram184_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram188_run box36647_9_gram188_left_eq box36647_9_gram188_right_eq box36647_9_gram189_checked box36647_9_gram190_checked

def box36647_9_gram184 : Tree 11 := .split 5 0x86a46194915486949564 5 6 (110497207829156) box36647_9_gram185 box36647_9_gram188
private theorem box36647_9_gram184_checked : box36647_9_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram183_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram184_run box36647_9_gram184_left_eq box36647_9_gram184_right_eq box36647_9_gram185_checked box36647_9_gram188_checked

private def box36647_9_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram183_right.bind (run row36647Orientation.signs 5 0xa0525061502121656194))).map Grid.toRows)
private def box36647_9_gram193_run0 : Option (Grid 11) := box36647_9_gram193_run0Rows.map Grid.ofRows
private theorem box36647_9_gram193_run0_eq : (box36647_9_gram183_right.bind (run row36647Orientation.signs 5 0xa0525061502121656194)) = box36647_9_gram193_run0 := by decide +kernel

private theorem box36647_9_gram193_run : box36647_9_gram183_right.bind (run row36647Orientation.signs 5 0xa0525061502121656194) = box36647_9_gram193_run0 :=
  box36647_9_gram193_run0_eq

private def box36647_9_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram193_run0 0 0 4 6 (-160793880264100) false).map Grid.toRows)
private def box36647_9_gram193_left : Option (Grid 11) := box36647_9_gram193_leftRows.map Grid.ofRows
private theorem box36647_9_gram193_left_eq : splitChild? row36647Orientation.signs box36647_9_gram193_run0 0 0 4 6 (-160793880264100) false = box36647_9_gram193_left := by decide +kernel

private def box36647_9_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram193_run0 0 0 4 6 (-160793880264100) true).map Grid.toRows)
private def box36647_9_gram193_right : Option (Grid 11) := box36647_9_gram193_rightRows.map Grid.ofRows
private theorem box36647_9_gram193_right_eq : splitChild? row36647Orientation.signs box36647_9_gram193_run0 0 0 4 6 (-160793880264100) true = box36647_9_gram193_right := by decide +kernel

private def box36647_9_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram193_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654321085a63120321085649254605286a15021312042a6216586a4869481946194a964986495649164))).map Grid.toRows)
private def box36647_9_gram194_run0 : Option (Grid 11) := box36647_9_gram194_run0Rows.map Grid.ofRows
private theorem box36647_9_gram194_run0_eq : (box36647_9_gram193_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654321085a63120321085649254605286a15021312042a6216586a4869481946194a964986495649164)) = box36647_9_gram194_run0 := by decide +kernel

private def box36647_9_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram194_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654321085a63120321085649254605286a15021312042a62165))).map Grid.toRows)
private def box36647_9_gram194_run8 : Option (Grid 11) := box36647_9_gram194_run8Rows.map Grid.ofRows
private theorem box36647_9_gram194_run8_eq : (box36647_9_gram194_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654321085a63120321085649254605286a15021312042a62165)) = box36647_9_gram194_run8 := by decide +kernel

private def box36647_9_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram194_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654321085a631203210))).map Grid.toRows)
private def box36647_9_gram194_run16 : Option (Grid 11) := box36647_9_gram194_run16Rows.map Grid.ofRows
private theorem box36647_9_gram194_run16_eq : (box36647_9_gram194_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654321085a631203210)) = box36647_9_gram194_run16 := by decide +kernel

private def box36647_9_gram194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram194_run16.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_9_gram194_run24 : Option (Grid 11) := box36647_9_gram194_run24Rows.map Grid.ofRows
private theorem box36647_9_gram194_run24_eq : (box36647_9_gram194_run16.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_9_gram194_run24 := by decide +kernel

private theorem box36647_9_gram194_run : box36647_9_gram193_left.bind (run row36647Orientation.signs 30 0x85a6865485a6865485a6865485a6865485a68654321085a63120321085649254605286a15021312042a6216586a4869481946194a964986495649164) = box36647_9_gram194_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x85a6865485a6865485a6865485a6865485a68654321085a63120321085649254605286a15021312042a6216586a4869481946194a964986495649164 box36647_9_gram194_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x85a6865485a6865485a6865485a6865485a68654321085a63120321085649254605286a15021312042a62165 box36647_9_gram194_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a6865485a68654321085a631203210 box36647_9_gram194_run16_eq (box36647_9_gram194_run24_eq)))

private def box36647_9_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram194_run24 0 0 5 6 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram194_left : Option (Grid 11) := box36647_9_gram194_leftRows.map Grid.ofRows
private theorem box36647_9_gram194_left_eq : splitChild? row36647Orientation.signs box36647_9_gram194_run24 0 0 5 6 (110497207829156) false = box36647_9_gram194_left := by decide +kernel

private def box36647_9_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram194_run24 0 0 5 6 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram194_right : Option (Grid 11) := box36647_9_gram194_rightRows.map Grid.ofRows
private theorem box36647_9_gram194_right_eq : splitChild? row36647Orientation.signs box36647_9_gram194_run24 0 0 5 6 (110497207829156) true = box36647_9_gram194_right := by decide +kernel

private def box36647_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram194_left.bind (run row36647Orientation.signs 8 0x823032103254315443825342821082a9539792a68065a984a9649864865493825021821085a682a642a681a6a465a2654265a16521658065819498649564856491648654615260525061))).map Grid.toRows)
private def box36647_9_gram195_run0 : Option (Grid 11) := box36647_9_gram195_run0Rows.map Grid.ofRows
private theorem box36647_9_gram195_run0_eq : (box36647_9_gram194_left.bind (run row36647Orientation.signs 8 0x823032103254315443825342821082a9539792a68065a984a9649864865493825021821085a682a642a681a6a465a2654265a16521658065819498649564856491648654615260525061)) = box36647_9_gram195_run0 := by decide +kernel

private def box36647_9_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram195_run0.bind (run row36647Orientation.signs 8 0x823032103254315443825342821082a9539792a68065a984a9649864865493825021821085a682a642a681a6a465a2654265a165216580658194))).map Grid.toRows)
private def box36647_9_gram195_run8 : Option (Grid 11) := box36647_9_gram195_run8Rows.map Grid.ofRows
private theorem box36647_9_gram195_run8_eq : (box36647_9_gram195_run0.bind (run row36647Orientation.signs 8 0x823032103254315443825342821082a9539792a68065a984a9649864865493825021821085a682a642a681a6a465a2654265a165216580658194)) = box36647_9_gram195_run8 := by decide +kernel

private def box36647_9_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram195_run8.bind (run row36647Orientation.signs 8 0x823032103254315443825342821082a9539792a68065a984a9649864865493825021821085a682a642a6))).map Grid.toRows)
private def box36647_9_gram195_run16 : Option (Grid 11) := box36647_9_gram195_run16Rows.map Grid.ofRows
private theorem box36647_9_gram195_run16_eq : (box36647_9_gram195_run8.bind (run row36647Orientation.signs 8 0x823032103254315443825342821082a9539792a68065a984a9649864865493825021821085a682a642a6)) = box36647_9_gram195_run16 := by decide +kernel

private def box36647_9_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram195_run16.bind (run row36647Orientation.signs 8 0x823032103254315443825342821082a9539792a68065a984a964))).map Grid.toRows)
private def box36647_9_gram195_run24 : Option (Grid 11) := box36647_9_gram195_run24Rows.map Grid.ofRows
private theorem box36647_9_gram195_run24_eq : (box36647_9_gram195_run16.bind (run row36647Orientation.signs 8 0x823032103254315443825342821082a9539792a68065a984a964)) = box36647_9_gram195_run24 := by decide +kernel

private def box36647_9_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram195_run24.bind (run row36647Orientation.signs 5 0x82303210325431544382))).map Grid.toRows)
private def box36647_9_gram195_run32 : Option (Grid 11) := box36647_9_gram195_run32Rows.map Grid.ofRows
private theorem box36647_9_gram195_run32_eq : (box36647_9_gram195_run24.bind (run row36647Orientation.signs 5 0x82303210325431544382)) = box36647_9_gram195_run32 := by decide +kernel

private theorem box36647_9_gram195_run : box36647_9_gram194_left.bind (run row36647Orientation.signs 37 0x823032103254315443825342821082a9539792a68065a984a9649864865493825021821085a682a642a681a6a465a2654265a16521658065819498649564856491648654615260525061) = box36647_9_gram195_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x823032103254315443825342821082a9539792a68065a984a9649864865493825021821085a682a642a681a6a465a2654265a16521658065819498649564856491648654615260525061 box36647_9_gram195_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x823032103254315443825342821082a9539792a68065a984a9649864865493825021821085a682a642a681a6a465a2654265a165216580658194 box36647_9_gram195_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x823032103254315443825342821082a9539792a68065a984a9649864865493825021821085a682a642a6 box36647_9_gram195_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x823032103254315443825342821082a9539792a68065a984a964 box36647_9_gram195_run24_eq (box36647_9_gram195_run32_eq))))

def box36647_9_gram195 : Tree 11 := .close 37 0x823032103254315443825342821082a9539792a68065a984a9649864865493825021821085a682a642a681a6a465a2654265a16521658065819498649564856491648654615260525061
private theorem box36647_9_gram195_checked : box36647_9_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram194_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram195_run (by decide +kernel)

private def box36647_9_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram194_right.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061506140515021821085a692a682a642a681a67495a465a2654265a1652165806581949864956491648654615260525061))).map Grid.toRows)
private def box36647_9_gram196_run0 : Option (Grid 11) := box36647_9_gram196_run0Rows.map Grid.ofRows
private theorem box36647_9_gram196_run0_eq : (box36647_9_gram194_right.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061506140515021821085a692a682a642a681a67495a465a2654265a1652165806581949864956491648654615260525061)) = box36647_9_gram196_run0 := by decide +kernel

private def box36647_9_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram196_run0.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061506140515021821085a692a682a642a681a67495a465a2654265a16521658065))).map Grid.toRows)
private def box36647_9_gram196_run8 : Option (Grid 11) := box36647_9_gram196_run8Rows.map Grid.ofRows
private theorem box36647_9_gram196_run8_eq : (box36647_9_gram196_run0.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061506140515021821085a692a682a642a681a67495a465a2654265a16521658065)) = box36647_9_gram196_run8 := by decide +kernel

private def box36647_9_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram196_run8.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061506140515021821085a692a682a642a6))).map Grid.toRows)
private def box36647_9_gram196_run16 : Option (Grid 11) := box36647_9_gram196_run16Rows.map Grid.ofRows
private theorem box36647_9_gram196_run16_eq : (box36647_9_gram196_run8.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061506140515021821085a692a682a642a6)) = box36647_9_gram196_run16 := by decide +kernel

private def box36647_9_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram196_run16.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061))).map Grid.toRows)
private def box36647_9_gram196_run24 : Option (Grid 11) := box36647_9_gram196_run24Rows.map Grid.ofRows
private theorem box36647_9_gram196_run24_eq : (box36647_9_gram196_run16.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061)) = box36647_9_gram196_run24 := by decide +kernel

private def box36647_9_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram196_run24.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a9649864))).map Grid.toRows)
private def box36647_9_gram196_run32 : Option (Grid 11) := box36647_9_gram196_run32Rows.map Grid.ofRows
private theorem box36647_9_gram196_run32_eq : (box36647_9_gram196_run24.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a9649864)) = box36647_9_gram196_run32 := by decide +kernel

private def box36647_9_gram196_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram196_run32.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9))).map Grid.toRows)
private def box36647_9_gram196_run40 : Option (Grid 11) := box36647_9_gram196_run40Rows.map Grid.ofRows
private theorem box36647_9_gram196_run40_eq : (box36647_9_gram196_run32.bind (run row36647Orientation.signs 8 0xa120a098806598648654508380739072605285425342a061506190418720821082a9)) = box36647_9_gram196_run40 := by decide +kernel

private def box36647_9_gram196_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram196_run40.bind (run row36647Orientation.signs 8 0xa120a0988065986486545083807390726052))).map Grid.toRows)
private def box36647_9_gram196_run48 : Option (Grid 11) := box36647_9_gram196_run48Rows.map Grid.ofRows
private theorem box36647_9_gram196_run48_eq : (box36647_9_gram196_run40.bind (run row36647Orientation.signs 8 0xa120a0988065986486545083807390726052)) = box36647_9_gram196_run48 := by decide +kernel

private def box36647_9_gram196_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram196_run48.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_9_gram196_run56 : Option (Grid 11) := box36647_9_gram196_run56Rows.map Grid.ofRows
private theorem box36647_9_gram196_run56_eq : (box36647_9_gram196_run48.bind (run row36647Orientation.signs 1 0xa120)) = box36647_9_gram196_run56 := by decide +kernel

private theorem box36647_9_gram196_run : box36647_9_gram194_right.bind (run row36647Orientation.signs 57 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061506140515021821085a692a682a642a681a67495a465a2654265a1652165806581949864956491648654615260525061) = box36647_9_gram196_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061506140515021821085a692a682a642a681a67495a465a2654265a1652165806581949864956491648654615260525061 box36647_9_gram196_run0_eq (run_from_eq row36647Orientation.signs 8 41 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061506140515021821085a692a682a642a681a67495a465a2654265a16521658065 box36647_9_gram196_run8_eq (run_from_eq row36647Orientation.signs 8 33 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061506140515021821085a692a682a642a6 box36647_9_gram196_run16_eq (run_from_eq row36647Orientation.signs 8 25 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061 box36647_9_gram196_run24_eq (run_from_eq row36647Orientation.signs 8 17 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a9649864 box36647_9_gram196_run32_eq (run_from_eq row36647Orientation.signs 8 9 0xa120a098806598648654508380739072605285425342a061506190418720821082a9 box36647_9_gram196_run40_eq (run_from_eq row36647Orientation.signs 8 1 0xa120a0988065986486545083807390726052 box36647_9_gram196_run48_eq (box36647_9_gram196_run56_eq)))))))

def box36647_9_gram196 : Tree 11 := .close 57 0xa120a098806598648654508380739072605285425342a061506190418720821082a9539785a692a681a68065a984a964986470839382438260528742854286a18061506140515021821085a692a682a642a681a67495a465a2654265a1652165806581949864956491648654615260525061
private theorem box36647_9_gram196_checked : box36647_9_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram194_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram196_run (by decide +kernel)

def box36647_9_gram194 : Tree 11 := .split 30 0x85a6865485a6865485a6865485a6865485a68654321085a63120321085649254605286a15021312042a6216586a4869481946194a964986495649164 5 6 (110497207829156) box36647_9_gram195 box36647_9_gram196
private theorem box36647_9_gram194_checked : box36647_9_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram193_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram194_run box36647_9_gram194_left_eq box36647_9_gram194_right_eq box36647_9_gram195_checked box36647_9_gram196_checked

private def box36647_9_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram193_right.bind (run row36647Orientation.signs 8 0x604182a69864605286a140515021216586a48194619498649164))).map Grid.toRows)
private def box36647_9_gram197_run0 : Option (Grid 11) := box36647_9_gram197_run0Rows.map Grid.ofRows
private theorem box36647_9_gram197_run0_eq : (box36647_9_gram193_right.bind (run row36647Orientation.signs 8 0x604182a69864605286a140515021216586a48194619498649164)) = box36647_9_gram197_run0 := by decide +kernel

private def box36647_9_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram197_run0.bind (run row36647Orientation.signs 5 0x604182a69864605286a1))).map Grid.toRows)
private def box36647_9_gram197_run8 : Option (Grid 11) := box36647_9_gram197_run8Rows.map Grid.ofRows
private theorem box36647_9_gram197_run8_eq : (box36647_9_gram197_run0.bind (run row36647Orientation.signs 5 0x604182a69864605286a1)) = box36647_9_gram197_run8 := by decide +kernel

private theorem box36647_9_gram197_run : box36647_9_gram193_right.bind (run row36647Orientation.signs 13 0x604182a69864605286a140515021216586a48194619498649164) = box36647_9_gram197_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x604182a69864605286a140515021216586a48194619498649164 box36647_9_gram197_run0_eq (box36647_9_gram197_run8_eq)

private def box36647_9_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram197_run8 0 0 5 6 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram197_left : Option (Grid 11) := box36647_9_gram197_leftRows.map Grid.ofRows
private theorem box36647_9_gram197_left_eq : splitChild? row36647Orientation.signs box36647_9_gram197_run8 0 0 5 6 (110497207829156) false = box36647_9_gram197_left := by decide +kernel

private def box36647_9_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram197_run8 0 0 5 6 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram197_right : Option (Grid 11) := box36647_9_gram197_rightRows.map Grid.ofRows
private theorem box36647_9_gram197_right_eq : splitChild? row36647Orientation.signs box36647_9_gram197_run8 0 0 5 6 (110497207829156) true = box36647_9_gram197_right := by decide +kernel

private def box36647_9_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram197_left.bind (run row36647Orientation.signs 8 0xa120a098907598647083874286a1506190418290821080a992a680658194a9649864816486a190a1a061405190416041a02150217495a465a2654265a16521658194956491646152))).map Grid.toRows)
private def box36647_9_gram198_run0 : Option (Grid 11) := box36647_9_gram198_run0Rows.map Grid.ofRows
private theorem box36647_9_gram198_run0_eq : (box36647_9_gram197_left.bind (run row36647Orientation.signs 8 0xa120a098907598647083874286a1506190418290821080a992a680658194a9649864816486a190a1a061405190416041a02150217495a465a2654265a16521658194956491646152)) = box36647_9_gram198_run0 := by decide +kernel

private def box36647_9_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram198_run0.bind (run row36647Orientation.signs 8 0xa120a098907598647083874286a1506190418290821080a992a680658194a9649864816486a190a1a061405190416041a02150217495a465))).map Grid.toRows)
private def box36647_9_gram198_run8 : Option (Grid 11) := box36647_9_gram198_run8Rows.map Grid.ofRows
private theorem box36647_9_gram198_run8_eq : (box36647_9_gram198_run0.bind (run row36647Orientation.signs 8 0xa120a098907598647083874286a1506190418290821080a992a680658194a9649864816486a190a1a061405190416041a02150217495a465)) = box36647_9_gram198_run8 := by decide +kernel

private def box36647_9_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram198_run8.bind (run row36647Orientation.signs 8 0xa120a098907598647083874286a1506190418290821080a992a680658194a9649864816486a190a1))).map Grid.toRows)
private def box36647_9_gram198_run16 : Option (Grid 11) := box36647_9_gram198_run16Rows.map Grid.ofRows
private theorem box36647_9_gram198_run16_eq : (box36647_9_gram198_run8.bind (run row36647Orientation.signs 8 0xa120a098907598647083874286a1506190418290821080a992a680658194a9649864816486a190a1)) = box36647_9_gram198_run16 := by decide +kernel

private def box36647_9_gram198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram198_run16.bind (run row36647Orientation.signs 8 0xa120a098907598647083874286a1506190418290821080a9))).map Grid.toRows)
private def box36647_9_gram198_run24 : Option (Grid 11) := box36647_9_gram198_run24Rows.map Grid.ofRows
private theorem box36647_9_gram198_run24_eq : (box36647_9_gram198_run16.bind (run row36647Orientation.signs 8 0xa120a098907598647083874286a1506190418290821080a9)) = box36647_9_gram198_run24 := by decide +kernel

private def box36647_9_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram198_run24.bind (run row36647Orientation.signs 4 0xa120a09890759864))).map Grid.toRows)
private def box36647_9_gram198_run32 : Option (Grid 11) := box36647_9_gram198_run32Rows.map Grid.ofRows
private theorem box36647_9_gram198_run32_eq : (box36647_9_gram198_run24.bind (run row36647Orientation.signs 4 0xa120a09890759864)) = box36647_9_gram198_run32 := by decide +kernel

private theorem box36647_9_gram198_run : box36647_9_gram197_left.bind (run row36647Orientation.signs 36 0xa120a098907598647083874286a1506190418290821080a992a680658194a9649864816486a190a1a061405190416041a02150217495a465a2654265a16521658194956491646152) = box36647_9_gram198_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa120a098907598647083874286a1506190418290821080a992a680658194a9649864816486a190a1a061405190416041a02150217495a465a2654265a16521658194956491646152 box36647_9_gram198_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa120a098907598647083874286a1506190418290821080a992a680658194a9649864816486a190a1a061405190416041a02150217495a465 box36647_9_gram198_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a098907598647083874286a1506190418290821080a992a680658194a9649864816486a190a1 box36647_9_gram198_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a098907598647083874286a1506190418290821080a9 box36647_9_gram198_run24_eq (box36647_9_gram198_run32_eq))))

def box36647_9_gram198 : Tree 11 := .close 36 0xa120a098907598647083874286a1506190418290821080a992a680658194a9649864816486a190a1a061405190416041a02150217495a465a2654265a16521658194956491646152
private theorem box36647_9_gram198_checked : box36647_9_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram197_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram198_run (by decide +kernel)

private def box36647_9_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram197_right.bind (run row36647Orientation.signs 8 0xa210a09880969086a9649864605286a1a061506190416041a0214021421042a6a465a265a1652165406581949164615260525061))).map Grid.toRows)
private def box36647_9_gram199_run0 : Option (Grid 11) := box36647_9_gram199_run0Rows.map Grid.ofRows
private theorem box36647_9_gram199_run0_eq : (box36647_9_gram197_right.bind (run row36647Orientation.signs 8 0xa210a09880969086a9649864605286a1a061506190416041a0214021421042a6a465a265a1652165406581949164615260525061)) = box36647_9_gram199_run0 := by decide +kernel

private def box36647_9_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram199_run0.bind (run row36647Orientation.signs 8 0xa210a09880969086a9649864605286a1a061506190416041a0214021421042a6a465a265))).map Grid.toRows)
private def box36647_9_gram199_run8 : Option (Grid 11) := box36647_9_gram199_run8Rows.map Grid.ofRows
private theorem box36647_9_gram199_run8_eq : (box36647_9_gram199_run0.bind (run row36647Orientation.signs 8 0xa210a09880969086a9649864605286a1a061506190416041a0214021421042a6a465a265)) = box36647_9_gram199_run8 := by decide +kernel

private def box36647_9_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram199_run8.bind (run row36647Orientation.signs 8 0xa210a09880969086a9649864605286a1a0615061))).map Grid.toRows)
private def box36647_9_gram199_run16 : Option (Grid 11) := box36647_9_gram199_run16Rows.map Grid.ofRows
private theorem box36647_9_gram199_run16_eq : (box36647_9_gram199_run8.bind (run row36647Orientation.signs 8 0xa210a09880969086a9649864605286a1a0615061)) = box36647_9_gram199_run16 := by decide +kernel

private def box36647_9_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram199_run16.bind (run row36647Orientation.signs 2 0xa210a098))).map Grid.toRows)
private def box36647_9_gram199_run24 : Option (Grid 11) := box36647_9_gram199_run24Rows.map Grid.ofRows
private theorem box36647_9_gram199_run24_eq : (box36647_9_gram199_run16.bind (run row36647Orientation.signs 2 0xa210a098)) = box36647_9_gram199_run24 := by decide +kernel

private theorem box36647_9_gram199_run : box36647_9_gram197_right.bind (run row36647Orientation.signs 26 0xa210a09880969086a9649864605286a1a061506190416041a0214021421042a6a465a265a1652165406581949164615260525061) = box36647_9_gram199_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa210a09880969086a9649864605286a1a061506190416041a0214021421042a6a465a265a1652165406581949164615260525061 box36647_9_gram199_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa210a09880969086a9649864605286a1a061506190416041a0214021421042a6a465a265 box36647_9_gram199_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa210a09880969086a9649864605286a1a0615061 box36647_9_gram199_run16_eq (box36647_9_gram199_run24_eq)))

def box36647_9_gram199 : Tree 11 := .close 26 0xa210a09880969086a9649864605286a1a061506190416041a0214021421042a6a465a265a1652165406581949164615260525061
private theorem box36647_9_gram199_checked : box36647_9_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram197_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram199_run (by decide +kernel)

def box36647_9_gram197 : Tree 11 := .split 13 0x604182a69864605286a140515021216586a48194619498649164 5 6 (110497207829156) box36647_9_gram198 box36647_9_gram199
private theorem box36647_9_gram197_checked : box36647_9_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram193_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram197_run box36647_9_gram197_left_eq box36647_9_gram197_right_eq box36647_9_gram198_checked box36647_9_gram199_checked

def box36647_9_gram193 : Tree 11 := .split 5 0xa0525061502121656194 4 6 (-160793880264100) box36647_9_gram194 box36647_9_gram197
private theorem box36647_9_gram193_checked : box36647_9_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram183_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram193_run box36647_9_gram193_left_eq box36647_9_gram193_right_eq box36647_9_gram194_checked box36647_9_gram197_checked

def box36647_9_gram183 : Tree 11 := .split 12 0x615243a8a4652165a452615242a621a6426561949154a451 4 6 (-173368048372835) box36647_9_gram184 box36647_9_gram193
private theorem box36647_9_gram183_checked : box36647_9_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram182_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram183_run box36647_9_gram183_left_eq box36647_9_gram183_right_eq box36647_9_gram184_checked box36647_9_gram193_checked

private def box36647_9_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram182_right.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_9_gram200_run0 : Option (Grid 11) := box36647_9_gram200_run0Rows.map Grid.ofRows
private theorem box36647_9_gram200_run0_eq : (box36647_9_gram182_right.bind (run row36647Orientation.signs 1 0x9154)) = box36647_9_gram200_run0 := by decide +kernel

private theorem box36647_9_gram200_run : box36647_9_gram182_right.bind (run row36647Orientation.signs 1 0x9154) = box36647_9_gram200_run0 :=
  box36647_9_gram200_run0_eq

private def box36647_9_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram200_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram200_left : Option (Grid 11) := box36647_9_gram200_leftRows.map Grid.ofRows
private theorem box36647_9_gram200_left_eq : splitChild? row36647Orientation.signs box36647_9_gram200_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram200_left := by decide +kernel

private def box36647_9_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram200_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram200_right : Option (Grid 11) := box36647_9_gram200_rightRows.map Grid.ofRows
private theorem box36647_9_gram200_right_eq : splitChild? row36647Orientation.signs box36647_9_gram200_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram200_right := by decide +kernel

private def box36647_9_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram200_left.bind (run row36647Orientation.signs 8 0x2165615242a621a6619498649154a49686949564))).map Grid.toRows)
private def box36647_9_gram201_run0 : Option (Grid 11) := box36647_9_gram201_run0Rows.map Grid.ofRows
private theorem box36647_9_gram201_run0_eq : (box36647_9_gram200_left.bind (run row36647Orientation.signs 8 0x2165615242a621a6619498649154a49686949564)) = box36647_9_gram201_run0 := by decide +kernel

private def box36647_9_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram201_run0.bind (run row36647Orientation.signs 2 0x21656152))).map Grid.toRows)
private def box36647_9_gram201_run8 : Option (Grid 11) := box36647_9_gram201_run8Rows.map Grid.ofRows
private theorem box36647_9_gram201_run8_eq : (box36647_9_gram201_run0.bind (run row36647Orientation.signs 2 0x21656152)) = box36647_9_gram201_run8 := by decide +kernel

private theorem box36647_9_gram201_run : box36647_9_gram200_left.bind (run row36647Orientation.signs 10 0x2165615242a621a6619498649154a49686949564) = box36647_9_gram201_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x2165615242a621a6619498649154a49686949564 box36647_9_gram201_run0_eq (box36647_9_gram201_run8_eq)

private def box36647_9_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram201_run8 0 0 4 5 (35052199176743) false).map Grid.toRows)
private def box36647_9_gram201_left : Option (Grid 11) := box36647_9_gram201_leftRows.map Grid.ofRows
private theorem box36647_9_gram201_left_eq : splitChild? row36647Orientation.signs box36647_9_gram201_run8 0 0 4 5 (35052199176743) false = box36647_9_gram201_left := by decide +kernel

private def box36647_9_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram201_run8 0 0 4 5 (35052199176743) true).map Grid.toRows)
private def box36647_9_gram201_right : Option (Grid 11) := box36647_9_gram201_rightRows.map Grid.ofRows
private theorem box36647_9_gram201_right_eq : splitChild? row36647Orientation.signs box36647_9_gram201_run8 0 0 4 5 (35052199176743) true = box36647_9_gram201_right := by decide +kernel

private def box36647_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram201_left.bind (run row36647Orientation.signs 8 0x3210312086a4215442a6a4652165619491544251))).map Grid.toRows)
private def box36647_9_gram202_run0 : Option (Grid 11) := box36647_9_gram202_run0Rows.map Grid.ofRows
private theorem box36647_9_gram202_run0_eq : (box36647_9_gram201_left.bind (run row36647Orientation.signs 8 0x3210312086a4215442a6a4652165619491544251)) = box36647_9_gram202_run0 := by decide +kernel

private def box36647_9_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram202_run0.bind (run row36647Orientation.signs 2 0x32103120))).map Grid.toRows)
private def box36647_9_gram202_run8 : Option (Grid 11) := box36647_9_gram202_run8Rows.map Grid.ofRows
private theorem box36647_9_gram202_run8_eq : (box36647_9_gram202_run0.bind (run row36647Orientation.signs 2 0x32103120)) = box36647_9_gram202_run8 := by decide +kernel

private theorem box36647_9_gram202_run : box36647_9_gram201_left.bind (run row36647Orientation.signs 10 0x3210312086a4215442a6a4652165619491544251) = box36647_9_gram202_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x3210312086a4215442a6a4652165619491544251 box36647_9_gram202_run0_eq (box36647_9_gram202_run8_eq)

private def box36647_9_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram202_run8 0 0 5 6 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram202_left : Option (Grid 11) := box36647_9_gram202_leftRows.map Grid.ofRows
private theorem box36647_9_gram202_left_eq : splitChild? row36647Orientation.signs box36647_9_gram202_run8 0 0 5 6 (110497207829156) false = box36647_9_gram202_left := by decide +kernel

private def box36647_9_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram202_run8 0 0 5 6 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram202_right : Option (Grid 11) := box36647_9_gram202_rightRows.map Grid.ofRows
private theorem box36647_9_gram202_right_eq : splitChild? row36647Orientation.signs box36647_9_gram202_run8 0 0 5 6 (110497207829156) true = box36647_9_gram202_right := by decide +kernel

private def box36647_9_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram202_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052506185a686546052502185a6a265216561546152))).map Grid.toRows)
private def box36647_9_gram203_run0 : Option (Grid 11) := box36647_9_gram203_run0Rows.map Grid.ofRows
private theorem box36647_9_gram203_run0_eq : (box36647_9_gram202_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052506185a686546052502185a6a265216561546152)) = box36647_9_gram203_run0 := by decide +kernel

private def box36647_9_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram203_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052506185a6))).map Grid.toRows)
private def box36647_9_gram203_run8 : Option (Grid 11) := box36647_9_gram203_run8Rows.map Grid.ofRows
private theorem box36647_9_gram203_run8_eq : (box36647_9_gram203_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052506185a6)) = box36647_9_gram203_run8 := by decide +kernel

private def box36647_9_gram203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram203_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_9_gram203_run16 : Option (Grid 11) := box36647_9_gram203_run16Rows.map Grid.ofRows
private theorem box36647_9_gram203_run16_eq : (box36647_9_gram203_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_9_gram203_run16 := by decide +kernel

private theorem box36647_9_gram203_run : box36647_9_gram202_left.bind (run row36647Orientation.signs 17 0x85a6865485a6865485a686546052506185a686546052502185a6a265216561546152) = box36647_9_gram203_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a6865485a6865485a686546052506185a686546052502185a6a265216561546152 box36647_9_gram203_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a6865485a686546052506185a6 box36647_9_gram203_run8_eq (box36647_9_gram203_run16_eq))

private def box36647_9_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram203_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram203_left : Option (Grid 11) := box36647_9_gram203_leftRows.map Grid.ofRows
private theorem box36647_9_gram203_left_eq : splitChild? row36647Orientation.signs box36647_9_gram203_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram203_left := by decide +kernel

private def box36647_9_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram203_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram203_right : Option (Grid 11) := box36647_9_gram203_rightRows.map Grid.ofRows
private theorem box36647_9_gram203_right_eq : splitChild? row36647Orientation.signs box36647_9_gram203_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram203_right := by decide +kernel

private def box36647_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram203_left.bind (run row36647Orientation.signs 8 0x407370434382408243727042408180418120821082a642a6a486806581948564865472549154708387424051502185a682a681a67495a465216580658694956486546154))).map Grid.toRows)
private def box36647_9_gram204_run0 : Option (Grid 11) := box36647_9_gram204_run0Rows.map Grid.ofRows
private theorem box36647_9_gram204_run0_eq : (box36647_9_gram203_left.bind (run row36647Orientation.signs 8 0x407370434382408243727042408180418120821082a642a6a486806581948564865472549154708387424051502185a682a681a67495a465216580658694956486546154)) = box36647_9_gram204_run0 := by decide +kernel

private def box36647_9_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram204_run0.bind (run row36647Orientation.signs 8 0x407370434382408243727042408180418120821082a642a6a486806581948564865472549154708387424051502185a682a681a6))).map Grid.toRows)
private def box36647_9_gram204_run8 : Option (Grid 11) := box36647_9_gram204_run8Rows.map Grid.ofRows
private theorem box36647_9_gram204_run8_eq : (box36647_9_gram204_run0.bind (run row36647Orientation.signs 8 0x407370434382408243727042408180418120821082a642a6a486806581948564865472549154708387424051502185a682a681a6)) = box36647_9_gram204_run8 := by decide +kernel

private def box36647_9_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram204_run8.bind (run row36647Orientation.signs 8 0x407370434382408243727042408180418120821082a642a6a48680658194856486547254))).map Grid.toRows)
private def box36647_9_gram204_run16 : Option (Grid 11) := box36647_9_gram204_run16Rows.map Grid.ofRows
private theorem box36647_9_gram204_run16_eq : (box36647_9_gram204_run8.bind (run row36647Orientation.signs 8 0x407370434382408243727042408180418120821082a642a6a48680658194856486547254)) = box36647_9_gram204_run16 := by decide +kernel

private def box36647_9_gram204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram204_run16.bind (run row36647Orientation.signs 8 0x4073704343824082437270424081804181208210))).map Grid.toRows)
private def box36647_9_gram204_run24 : Option (Grid 11) := box36647_9_gram204_run24Rows.map Grid.ofRows
private theorem box36647_9_gram204_run24_eq : (box36647_9_gram204_run16.bind (run row36647Orientation.signs 8 0x4073704343824082437270424081804181208210)) = box36647_9_gram204_run24 := by decide +kernel

private def box36647_9_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram204_run24.bind (run row36647Orientation.signs 2 0x40737043))).map Grid.toRows)
private def box36647_9_gram204_run32 : Option (Grid 11) := box36647_9_gram204_run32Rows.map Grid.ofRows
private theorem box36647_9_gram204_run32_eq : (box36647_9_gram204_run24.bind (run row36647Orientation.signs 2 0x40737043)) = box36647_9_gram204_run32 := by decide +kernel

private theorem box36647_9_gram204_run : box36647_9_gram203_left.bind (run row36647Orientation.signs 34 0x407370434382408243727042408180418120821082a642a6a486806581948564865472549154708387424051502185a682a681a67495a465216580658694956486546154) = box36647_9_gram204_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x407370434382408243727042408180418120821082a642a6a486806581948564865472549154708387424051502185a682a681a67495a465216580658694956486546154 box36647_9_gram204_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x407370434382408243727042408180418120821082a642a6a486806581948564865472549154708387424051502185a682a681a6 box36647_9_gram204_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x407370434382408243727042408180418120821082a642a6a48680658194856486547254 box36647_9_gram204_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x4073704343824082437270424081804181208210 box36647_9_gram204_run24_eq (box36647_9_gram204_run32_eq))))

def box36647_9_gram204 : Tree 11 := .close 34 0x407370434382408243727042408180418120821082a642a6a486806581948564865472549154708387424051502185a682a681a67495a465216580658694956486546154
private theorem box36647_9_gram204_checked : box36647_9_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram203_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram204_run (by decide +kernel)

private def box36647_9_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram203_right.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a674954265a165806581949564856491648654))).map Grid.toRows)
private def box36647_9_gram205_run0 : Option (Grid 11) := box36647_9_gram205_run0Rows.map Grid.ofRows
private theorem box36647_9_gram205_run0_eq : (box36647_9_gram203_right.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a674954265a165806581949564856491648654)) = box36647_9_gram205_run0 := by decide +kernel

private def box36647_9_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram205_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495))).map Grid.toRows)
private def box36647_9_gram205_run8 : Option (Grid 11) := box36647_9_gram205_run8Rows.map Grid.ofRows
private theorem box36647_9_gram205_run8_eq : (box36647_9_gram205_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495)) = box36647_9_gram205_run8 := by decide +kernel

private def box36647_9_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram205_run8.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_9_gram205_run16 : Option (Grid 11) := box36647_9_gram205_run16Rows.map Grid.ofRows
private theorem box36647_9_gram205_run16_eq : (box36647_9_gram205_run8.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_9_gram205_run16 := by decide +kernel

private theorem box36647_9_gram205_run : box36647_9_gram203_right.bind (run row36647Orientation.signs 18 0x807387427042408180618120821082a681a674954265a165806581949564856491648654) = box36647_9_gram205_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x807387427042408180618120821082a681a674954265a165806581949564856491648654 box36647_9_gram205_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x807387427042408180618120821082a681a67495 box36647_9_gram205_run8_eq (box36647_9_gram205_run16_eq))

def box36647_9_gram205 : Tree 11 := .close 18 0x807387427042408180618120821082a681a674954265a165806581949564856491648654
private theorem box36647_9_gram205_checked : box36647_9_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram203_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram205_run (by decide +kernel)

def box36647_9_gram203 : Tree 11 := .split 17 0x85a6865485a6865485a686546052506185a686546052502185a6a265216561546152 4 6 (-185942216481570) box36647_9_gram204 box36647_9_gram205
private theorem box36647_9_gram203_checked : box36647_9_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram202_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram203_run box36647_9_gram203_left_eq box36647_9_gram203_right_eq box36647_9_gram204_checked box36647_9_gram205_checked

private def box36647_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram202_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865460525061502185a6a2654265216561546152))).map Grid.toRows)
private def box36647_9_gram206_run0 : Option (Grid 11) := box36647_9_gram206_run0Rows.map Grid.ofRows
private theorem box36647_9_gram206_run0_eq : (box36647_9_gram202_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865460525061502185a6a2654265216561546152)) = box36647_9_gram206_run0 := by decide +kernel

private def box36647_9_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram206_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a686546052))).map Grid.toRows)
private def box36647_9_gram206_run8 : Option (Grid 11) := box36647_9_gram206_run8Rows.map Grid.ofRows
private theorem box36647_9_gram206_run8_eq : (box36647_9_gram206_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a686546052)) = box36647_9_gram206_run8 := by decide +kernel

private theorem box36647_9_gram206_run : box36647_9_gram202_right.bind (run row36647Orientation.signs 15 0x85a6865485a6865485a6865460525061502185a6a2654265216561546152) = box36647_9_gram206_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865460525061502185a6a2654265216561546152 box36647_9_gram206_run0_eq (box36647_9_gram206_run8_eq)

private def box36647_9_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram206_run8 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram206_left : Option (Grid 11) := box36647_9_gram206_leftRows.map Grid.ofRows
private theorem box36647_9_gram206_left_eq : splitChild? row36647Orientation.signs box36647_9_gram206_run8 0 0 4 6 (-185942216481570) false = box36647_9_gram206_left := by decide +kernel

private def box36647_9_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram206_run8 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram206_right : Option (Grid 11) := box36647_9_gram206_rightRows.map Grid.ofRows
private theorem box36647_9_gram206_right_eq : splitChild? row36647Orientation.signs box36647_9_gram206_run8 0 0 4 6 (-185942216481570) true = box36647_9_gram206_right := by decide +kernel

private def box36647_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram206_left.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a68065819485648654915460525061405185a681a6749586949564))).map Grid.toRows)
private def box36647_9_gram207_run0 : Option (Grid 11) := box36647_9_gram207_run0Rows.map Grid.ofRows
private theorem box36647_9_gram207_run0_eq : (box36647_9_gram206_left.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a68065819485648654915460525061405185a681a6749586949564)) = box36647_9_gram207_run0 := by decide +kernel

private def box36647_9_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram207_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a680658194856486549154))).map Grid.toRows)
private def box36647_9_gram207_run8 : Option (Grid 11) := box36647_9_gram207_run8Rows.map Grid.ofRows
private theorem box36647_9_gram207_run8_eq : (box36647_9_gram207_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a680658194856486549154)) = box36647_9_gram207_run8 := by decide +kernel

private def box36647_9_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram207_run8.bind (run row36647Orientation.signs 5 0x80738742704240818041))).map Grid.toRows)
private def box36647_9_gram207_run16 : Option (Grid 11) := box36647_9_gram207_run16Rows.map Grid.ofRows
private theorem box36647_9_gram207_run16_eq : (box36647_9_gram207_run8.bind (run row36647Orientation.signs 5 0x80738742704240818041)) = box36647_9_gram207_run16 := by decide +kernel

private theorem box36647_9_gram207_run : box36647_9_gram206_left.bind (run row36647Orientation.signs 21 0x807387427042408180418120821082a68065819485648654915460525061405185a681a6749586949564) = box36647_9_gram207_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x807387427042408180418120821082a68065819485648654915460525061405185a681a6749586949564 box36647_9_gram207_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x807387427042408180418120821082a680658194856486549154 box36647_9_gram207_run8_eq (box36647_9_gram207_run16_eq))

def box36647_9_gram207 : Tree 11 := .close 21 0x807387427042408180418120821082a68065819485648654915460525061405185a681a6749586949564
private theorem box36647_9_gram207_checked : box36647_9_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram206_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram207_run (by decide +kernel)

private def box36647_9_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram206_right.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a6749542658065819495648564916486546154))).map Grid.toRows)
private def box36647_9_gram208_run0 : Option (Grid 11) := box36647_9_gram208_run0Rows.map Grid.ofRows
private theorem box36647_9_gram208_run0_eq : (box36647_9_gram206_right.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a6749542658065819495648564916486546154)) = box36647_9_gram208_run0 := by decide +kernel

private def box36647_9_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram208_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495))).map Grid.toRows)
private def box36647_9_gram208_run8 : Option (Grid 11) := box36647_9_gram208_run8Rows.map Grid.ofRows
private theorem box36647_9_gram208_run8_eq : (box36647_9_gram208_run0.bind (run row36647Orientation.signs 8 0x807387427042408180618120821082a681a67495)) = box36647_9_gram208_run8 := by decide +kernel

private def box36647_9_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram208_run8.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_9_gram208_run16 : Option (Grid 11) := box36647_9_gram208_run16Rows.map Grid.ofRows
private theorem box36647_9_gram208_run16_eq : (box36647_9_gram208_run8.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_9_gram208_run16 := by decide +kernel

private theorem box36647_9_gram208_run : box36647_9_gram206_right.bind (run row36647Orientation.signs 18 0x807387427042408180618120821082a681a6749542658065819495648564916486546154) = box36647_9_gram208_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x807387427042408180618120821082a681a6749542658065819495648564916486546154 box36647_9_gram208_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x807387427042408180618120821082a681a67495 box36647_9_gram208_run8_eq (box36647_9_gram208_run16_eq))

def box36647_9_gram208 : Tree 11 := .close 18 0x807387427042408180618120821082a681a6749542658065819495648564916486546154
private theorem box36647_9_gram208_checked : box36647_9_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram206_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram208_run (by decide +kernel)

def box36647_9_gram206 : Tree 11 := .split 15 0x85a6865485a6865485a6865460525061502185a6a2654265216561546152 4 6 (-185942216481570) box36647_9_gram207 box36647_9_gram208
private theorem box36647_9_gram206_checked : box36647_9_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram202_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram206_run box36647_9_gram206_left_eq box36647_9_gram206_right_eq box36647_9_gram207_checked box36647_9_gram208_checked

def box36647_9_gram202 : Tree 11 := .split 10 0x3210312086a4215442a6a4652165619491544251 5 6 (110497207829156) box36647_9_gram203 box36647_9_gram206
private theorem box36647_9_gram202_checked : box36647_9_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram201_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram202_run box36647_9_gram202_left_eq box36647_9_gram202_right_eq box36647_9_gram203_checked box36647_9_gram206_checked

private def box36647_9_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram201_right.bind (run row36647Orientation.signs 7 0x3210312032103120215442654251))).map Grid.toRows)
private def box36647_9_gram209_run0 : Option (Grid 11) := box36647_9_gram209_run0Rows.map Grid.ofRows
private theorem box36647_9_gram209_run0_eq : (box36647_9_gram201_right.bind (run row36647Orientation.signs 7 0x3210312032103120215442654251)) = box36647_9_gram209_run0 := by decide +kernel

private theorem box36647_9_gram209_run : box36647_9_gram201_right.bind (run row36647Orientation.signs 7 0x3210312032103120215442654251) = box36647_9_gram209_run0 :=
  box36647_9_gram209_run0_eq

private def box36647_9_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram209_run0 0 0 5 6 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram209_left : Option (Grid 11) := box36647_9_gram209_leftRows.map Grid.ofRows
private theorem box36647_9_gram209_left_eq : splitChild? row36647Orientation.signs box36647_9_gram209_run0 0 0 5 6 (110497207829156) false = box36647_9_gram209_left := by decide +kernel

private def box36647_9_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram209_run0 0 0 5 6 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram209_right : Option (Grid 11) := box36647_9_gram209_rightRows.map Grid.ofRows
private theorem box36647_9_gram209_right_eq : splitChild? row36647Orientation.signs box36647_9_gram209_run0 0 0 5 6 (110497207829156) true = box36647_9_gram209_right := by decide +kernel

private def box36647_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram209_left.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68654506185a686a4a45260525021a2654265216561546152))).map Grid.toRows)
private def box36647_9_gram210_run0 : Option (Grid 11) := box36647_9_gram210_run0Rows.map Grid.ofRows
private theorem box36647_9_gram210_run0_eq : (box36647_9_gram209_left.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68654506185a686a4a45260525021a2654265216561546152)) = box36647_9_gram210_run0 := by decide +kernel

private def box36647_9_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram210_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68654506185a686a4))).map Grid.toRows)
private def box36647_9_gram210_run8 : Option (Grid 11) := box36647_9_gram210_run8Rows.map Grid.ofRows
private theorem box36647_9_gram210_run8_eq : (box36647_9_gram210_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68654506185a686a4)) = box36647_9_gram210_run8 := by decide +kernel

private def box36647_9_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram210_run8.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_9_gram210_run16 : Option (Grid 11) := box36647_9_gram210_run16Rows.map Grid.ofRows
private theorem box36647_9_gram210_run16_eq : (box36647_9_gram210_run8.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_9_gram210_run16 := by decide +kernel

private theorem box36647_9_gram210_run : box36647_9_gram209_left.bind (run row36647Orientation.signs 18 0x85a6865485a68654405185a68654506185a686a4a45260525021a2654265216561546152) = box36647_9_gram210_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6865485a68654405185a68654506185a686a4a45260525021a2654265216561546152 box36647_9_gram210_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a68654405185a68654506185a686a4 box36647_9_gram210_run8_eq (box36647_9_gram210_run16_eq))

private def box36647_9_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram210_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram210_left : Option (Grid 11) := box36647_9_gram210_leftRows.map Grid.ofRows
private theorem box36647_9_gram210_left_eq : splitChild? row36647Orientation.signs box36647_9_gram210_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram210_left := by decide +kernel

private def box36647_9_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram210_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram210_right : Option (Grid 11) := box36647_9_gram210_rightRows.map Grid.ofRows
private theorem box36647_9_gram210_right_eq : splitChild? row36647Orientation.signs box36647_9_gram210_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram210_right := by decide +kernel

private def box36647_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram210_left.bind (run row36647Orientation.signs 8 0x21757165769472838273745187207120821082a687548654708387428041821085a642a6865472548154a45240518041502185a642a681a67495a465a16521658694956486546154))).map Grid.toRows)
private def box36647_9_gram211_run0 : Option (Grid 11) := box36647_9_gram211_run0Rows.map Grid.ofRows
private theorem box36647_9_gram211_run0_eq : (box36647_9_gram210_left.bind (run row36647Orientation.signs 8 0x21757165769472838273745187207120821082a687548654708387428041821085a642a6865472548154a45240518041502185a642a681a67495a465a16521658694956486546154)) = box36647_9_gram211_run0 := by decide +kernel

private def box36647_9_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram211_run0.bind (run row36647Orientation.signs 8 0x21757165769472838273745187207120821082a687548654708387428041821085a642a6865472548154a45240518041502185a642a681a6))).map Grid.toRows)
private def box36647_9_gram211_run8 : Option (Grid 11) := box36647_9_gram211_run8Rows.map Grid.ofRows
private theorem box36647_9_gram211_run8_eq : (box36647_9_gram211_run0.bind (run row36647Orientation.signs 8 0x21757165769472838273745187207120821082a687548654708387428041821085a642a6865472548154a45240518041502185a642a681a6)) = box36647_9_gram211_run8 := by decide +kernel

private def box36647_9_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram211_run8.bind (run row36647Orientation.signs 8 0x21757165769472838273745187207120821082a687548654708387428041821085a642a686547254))).map Grid.toRows)
private def box36647_9_gram211_run16 : Option (Grid 11) := box36647_9_gram211_run16Rows.map Grid.ofRows
private theorem box36647_9_gram211_run16_eq : (box36647_9_gram211_run8.bind (run row36647Orientation.signs 8 0x21757165769472838273745187207120821082a687548654708387428041821085a642a686547254)) = box36647_9_gram211_run16 := by decide +kernel

private def box36647_9_gram211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram211_run16.bind (run row36647Orientation.signs 8 0x21757165769472838273745187207120821082a687548654))).map Grid.toRows)
private def box36647_9_gram211_run24 : Option (Grid 11) := box36647_9_gram211_run24Rows.map Grid.ofRows
private theorem box36647_9_gram211_run24_eq : (box36647_9_gram211_run16.bind (run row36647Orientation.signs 8 0x21757165769472838273745187207120821082a687548654)) = box36647_9_gram211_run24 := by decide +kernel

private def box36647_9_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram211_run24.bind (run row36647Orientation.signs 4 0x2175716576947283))).map Grid.toRows)
private def box36647_9_gram211_run32 : Option (Grid 11) := box36647_9_gram211_run32Rows.map Grid.ofRows
private theorem box36647_9_gram211_run32_eq : (box36647_9_gram211_run24.bind (run row36647Orientation.signs 4 0x2175716576947283)) = box36647_9_gram211_run32 := by decide +kernel

private theorem box36647_9_gram211_run : box36647_9_gram210_left.bind (run row36647Orientation.signs 36 0x21757165769472838273745187207120821082a687548654708387428041821085a642a6865472548154a45240518041502185a642a681a67495a465a16521658694956486546154) = box36647_9_gram211_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x21757165769472838273745187207120821082a687548654708387428041821085a642a6865472548154a45240518041502185a642a681a67495a465a16521658694956486546154 box36647_9_gram211_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x21757165769472838273745187207120821082a687548654708387428041821085a642a6865472548154a45240518041502185a642a681a6 box36647_9_gram211_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x21757165769472838273745187207120821082a687548654708387428041821085a642a686547254 box36647_9_gram211_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x21757165769472838273745187207120821082a687548654 box36647_9_gram211_run24_eq (box36647_9_gram211_run32_eq))))

def box36647_9_gram211 : Tree 11 := .close 36 0x21757165769472838273745187207120821082a687548654708387428041821085a642a6865472548154a45240518041502185a642a681a67495a465a16521658694956486546154
private theorem box36647_9_gram211_checked : box36647_9_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram210_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram211_run (by decide +kernel)

private def box36647_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram210_right.bind (run row36647Orientation.signs 8 0x1082804282a1408140515021821082a681a621a6a2654265a1658065869481949164865461546452615260526541))).map Grid.toRows)
private def box36647_9_gram212_run0 : Option (Grid 11) := box36647_9_gram212_run0Rows.map Grid.ofRows
private theorem box36647_9_gram212_run0_eq : (box36647_9_gram210_right.bind (run row36647Orientation.signs 8 0x1082804282a1408140515021821082a681a621a6a2654265a1658065869481949164865461546452615260526541)) = box36647_9_gram212_run0 := by decide +kernel

private def box36647_9_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram212_run0.bind (run row36647Orientation.signs 8 0x1082804282a1408140515021821082a681a621a6a2654265a16580658694))).map Grid.toRows)
private def box36647_9_gram212_run8 : Option (Grid 11) := box36647_9_gram212_run8Rows.map Grid.ofRows
private theorem box36647_9_gram212_run8_eq : (box36647_9_gram212_run0.bind (run row36647Orientation.signs 8 0x1082804282a1408140515021821082a681a621a6a2654265a16580658694)) = box36647_9_gram212_run8 := by decide +kernel

private def box36647_9_gram212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram212_run8.bind (run row36647Orientation.signs 7 0x1082804282a14081405150218210))).map Grid.toRows)
private def box36647_9_gram212_run16 : Option (Grid 11) := box36647_9_gram212_run16Rows.map Grid.ofRows
private theorem box36647_9_gram212_run16_eq : (box36647_9_gram212_run8.bind (run row36647Orientation.signs 7 0x1082804282a14081405150218210)) = box36647_9_gram212_run16 := by decide +kernel

private theorem box36647_9_gram212_run : box36647_9_gram210_right.bind (run row36647Orientation.signs 23 0x1082804282a1408140515021821082a681a621a6a2654265a1658065869481949164865461546452615260526541) = box36647_9_gram212_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x1082804282a1408140515021821082a681a621a6a2654265a1658065869481949164865461546452615260526541 box36647_9_gram212_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x1082804282a1408140515021821082a681a621a6a2654265a16580658694 box36647_9_gram212_run8_eq (box36647_9_gram212_run16_eq))

def box36647_9_gram212 : Tree 11 := .close 23 0x1082804282a1408140515021821082a681a621a6a2654265a1658065869481949164865461546452615260526541
private theorem box36647_9_gram212_checked : box36647_9_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram210_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram212_run (by decide +kernel)

def box36647_9_gram210 : Tree 11 := .split 18 0x85a6865485a68654405185a68654506185a686a4a45260525021a2654265216561546152 4 6 (-185942216481570) box36647_9_gram211 box36647_9_gram212
private theorem box36647_9_gram210_checked : box36647_9_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram209_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram210_run box36647_9_gram210_left_eq box36647_9_gram210_right_eq box36647_9_gram211_checked box36647_9_gram212_checked

private def box36647_9_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram209_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686a48694a452645240515021a465a2654265216561546152))).map Grid.toRows)
private def box36647_9_gram213_run0 : Option (Grid 11) := box36647_9_gram213_run0Rows.map Grid.ofRows
private theorem box36647_9_gram213_run0_eq : (box36647_9_gram209_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686a48694a452645240515021a465a2654265216561546152)) = box36647_9_gram213_run0 := by decide +kernel

private def box36647_9_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram213_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686a48694a4526452))).map Grid.toRows)
private def box36647_9_gram213_run8 : Option (Grid 11) := box36647_9_gram213_run8Rows.map Grid.ofRows
private theorem box36647_9_gram213_run8_eq : (box36647_9_gram213_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686a48694a4526452)) = box36647_9_gram213_run8 := by decide +kernel

private def box36647_9_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram213_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_9_gram213_run16 : Option (Grid 11) := box36647_9_gram213_run16Rows.map Grid.ofRows
private theorem box36647_9_gram213_run16_eq : (box36647_9_gram213_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_9_gram213_run16 := by decide +kernel

private theorem box36647_9_gram213_run : box36647_9_gram209_right.bind (run row36647Orientation.signs 19 0x85a6865485a6865485a6865485a686a48694a452645240515021a465a2654265216561546152) = box36647_9_gram213_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x85a6865485a6865485a6865485a686a48694a452645240515021a465a2654265216561546152 box36647_9_gram213_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865485a686a48694a4526452 box36647_9_gram213_run8_eq (box36647_9_gram213_run16_eq))

private def box36647_9_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram213_run16 0 0 4 6 (-186522054713293) false).map Grid.toRows)
private def box36647_9_gram213_left : Option (Grid 11) := box36647_9_gram213_leftRows.map Grid.ofRows
private theorem box36647_9_gram213_left_eq : splitChild? row36647Orientation.signs box36647_9_gram213_run16 0 0 4 6 (-186522054713293) false = box36647_9_gram213_left := by decide +kernel

private def box36647_9_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram213_run16 0 0 4 6 (-186522054713293) true).map Grid.toRows)
private def box36647_9_gram213_right : Option (Grid 11) := box36647_9_gram213_rightRows.map Grid.ofRows
private theorem box36647_9_gram213_right_eq : splitChild? row36647Orientation.signs box36647_9_gram213_run16 0 0 4 6 (-186522054713293) true = box36647_9_gram213_right := by decide +kernel

private def box36647_9_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram213_left.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a45260525061821085a682a642a692769854865476548154605240518041502185a681a67495a465a16521658694956486546154))).map Grid.toRows)
private def box36647_9_gram214_run0 : Option (Grid 11) := box36647_9_gram214_run0Rows.map Grid.ofRows
private theorem box36647_9_gram214_run0_eq : (box36647_9_gram213_left.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a45260525061821085a682a642a692769854865476548154605240518041502185a681a67495a465a16521658694956486546154)) = box36647_9_gram214_run0 := by decide +kernel

private def box36647_9_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram214_run0.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a45260525061821085a682a642a692769854865476548154605240518041502185a681a6))).map Grid.toRows)
private def box36647_9_gram214_run8 : Option (Grid 11) := box36647_9_gram214_run8Rows.map Grid.ofRows
private theorem box36647_9_gram214_run8_eq : (box36647_9_gram214_run0.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a45260525061821085a682a642a692769854865476548154605240518041502185a681a6)) = box36647_9_gram214_run8 := by decide +kernel

private def box36647_9_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram214_run8.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a45260525061821085a682a642a6927698548654))).map Grid.toRows)
private def box36647_9_gram214_run16 : Option (Grid 11) := box36647_9_gram214_run16Rows.map Grid.ofRows
private theorem box36647_9_gram214_run16_eq : (box36647_9_gram214_run8.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a45260525061821085a682a642a6927698548654)) = box36647_9_gram214_run16 := by decide +kernel

private def box36647_9_gram214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram214_run16.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a4526052))).map Grid.toRows)
private def box36647_9_gram214_run24 : Option (Grid 11) := box36647_9_gram214_run24Rows.map Grid.ofRows
private theorem box36647_9_gram214_run24_eq : (box36647_9_gram214_run16.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a4526052)) = box36647_9_gram214_run24 := by decide +kernel

private def box36647_9_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram214_run24.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a6))).map Grid.toRows)
private def box36647_9_gram214_run32 : Option (Grid 11) := box36647_9_gram214_run32Rows.map Grid.ofRows
private theorem box36647_9_gram214_run32_eq : (box36647_9_gram214_run24.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a6)) = box36647_9_gram214_run32 := by decide +kernel

private def box36647_9_gram214_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram214_run32.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154))).map Grid.toRows)
private def box36647_9_gram214_run40 : Option (Grid 11) := box36647_9_gram214_run40Rows.map Grid.ofRows
private theorem box36647_9_gram214_run40_eq : (box36647_9_gram214_run32.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154)) = box36647_9_gram214_run40 := by decide +kernel

private def box36647_9_gram214_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram214_run40.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a68654325443823160))).map Grid.toRows)
private def box36647_9_gram214_run48 : Option (Grid 11) := box36647_9_gram214_run48Rows.map Grid.ofRows
private theorem box36647_9_gram214_run48_eq : (box36647_9_gram214_run40.bind (run row36647Orientation.signs 8 0xa85285428230321085a682a68654325443823160)) = box36647_9_gram214_run48 := by decide +kernel

private def box36647_9_gram214_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram214_run48.bind (run row36647Orientation.signs 2 0xa8528542))).map Grid.toRows)
private def box36647_9_gram214_run56 : Option (Grid 11) := box36647_9_gram214_run56Rows.map Grid.ofRows
private theorem box36647_9_gram214_run56_eq : (box36647_9_gram214_run48.bind (run row36647Orientation.signs 2 0xa8528542)) = box36647_9_gram214_run56 := by decide +kernel

private theorem box36647_9_gram214_run : box36647_9_gram213_left.bind (run row36647Orientation.signs 58 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a45260525061821085a682a642a692769854865476548154605240518041502185a681a67495a465a16521658694956486546154) = box36647_9_gram214_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a45260525061821085a682a642a692769854865476548154605240518041502185a681a67495a465a16521658694956486546154 box36647_9_gram214_run0_eq (run_from_eq row36647Orientation.signs 8 42 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a45260525061821085a682a642a692769854865476548154605240518041502185a681a6 box36647_9_gram214_run8_eq (run_from_eq row36647Orientation.signs 8 34 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a45260525061821085a682a642a6927698548654 box36647_9_gram214_run16_eq (run_from_eq row36647Orientation.signs 8 26 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a4526052 box36647_9_gram214_run24_eq (run_from_eq row36647Orientation.signs 8 18 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a6 box36647_9_gram214_run32_eq (run_from_eq row36647Orientation.signs 8 10 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154 box36647_9_gram214_run40_eq (run_from_eq row36647Orientation.signs 8 2 0xa85285428230321085a682a68654325443823160 box36647_9_gram214_run48_eq (box36647_9_gram214_run56_eq)))))))

def box36647_9_gram214 : Tree 11 := .close 58 0xa85285428230321085a682a686543254438231608210539785a682a66384865493548154438263728041821043a8539785a682a642a680658654725481549382a45260525061821085a682a642a692769854865476548154605240518041502185a681a67495a465a16521658694956486546154
private theorem box36647_9_gram214_checked : box36647_9_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram213_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram214_run (by decide +kernel)

private def box36647_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram213_right.bind (run row36647Orientation.signs 5 0x54626452654142656154))).map Grid.toRows)
private def box36647_9_gram215_run0 : Option (Grid 11) := box36647_9_gram215_run0Rows.map Grid.ofRows
private theorem box36647_9_gram215_run0_eq : (box36647_9_gram213_right.bind (run row36647Orientation.signs 5 0x54626452654142656154)) = box36647_9_gram215_run0 := by decide +kernel

private theorem box36647_9_gram215_run : box36647_9_gram213_right.bind (run row36647Orientation.signs 5 0x54626452654142656154) = box36647_9_gram215_run0 :=
  box36647_9_gram215_run0_eq

def box36647_9_gram215 : Tree 11 := .close 5 0x54626452654142656154
private theorem box36647_9_gram215_checked : box36647_9_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram213_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram215_run (by decide +kernel)

def box36647_9_gram213 : Tree 11 := .split 19 0x85a6865485a6865485a6865485a686a48694a452645240515021a465a2654265216561546152 4 6 (-186522054713293) box36647_9_gram214 box36647_9_gram215
private theorem box36647_9_gram213_checked : box36647_9_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram209_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram213_run box36647_9_gram213_left_eq box36647_9_gram213_right_eq box36647_9_gram214_checked box36647_9_gram215_checked

def box36647_9_gram209 : Tree 11 := .split 7 0x3210312032103120215442654251 5 6 (110497207829156) box36647_9_gram210 box36647_9_gram213
private theorem box36647_9_gram209_checked : box36647_9_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram201_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram209_run box36647_9_gram209_left_eq box36647_9_gram209_right_eq box36647_9_gram210_checked box36647_9_gram213_checked

def box36647_9_gram201 : Tree 11 := .split 10 0x2165615242a621a6619498649154a49686949564 4 5 (35052199176743) box36647_9_gram202 box36647_9_gram209
private theorem box36647_9_gram201_checked : box36647_9_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram200_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram201_run box36647_9_gram201_left_eq box36647_9_gram201_right_eq box36647_9_gram202_checked box36647_9_gram209_checked

private def box36647_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram200_right.bind (run row36647Orientation.signs 8 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a154615061654150214265a16521658694819498649164615464526152654242514265216561949154615242a621a661949564))).map Grid.toRows)
private def box36647_9_gram216_run0 : Option (Grid 11) := box36647_9_gram216_run0Rows.map Grid.ofRows
private theorem box36647_9_gram216_run0_eq : (box36647_9_gram200_right.bind (run row36647Orientation.signs 8 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a154615061654150214265a16521658694819498649164615464526152654242514265216561949154615242a621a661949564)) = box36647_9_gram216_run0 := by decide +kernel

private def box36647_9_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram216_run0.bind (run row36647Orientation.signs 8 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a154615061654150214265a16521658694819498649164615464526152654242514265))).map Grid.toRows)
private def box36647_9_gram216_run8 : Option (Grid 11) := box36647_9_gram216_run8Rows.map Grid.ofRows
private theorem box36647_9_gram216_run8_eq : (box36647_9_gram216_run0.bind (run row36647Orientation.signs 8 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a154615061654150214265a16521658694819498649164615464526152654242514265)) = box36647_9_gram216_run8 := by decide +kernel

private def box36647_9_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram216_run8.bind (run row36647Orientation.signs 8 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a154615061654150214265a165216586948194))).map Grid.toRows)
private def box36647_9_gram216_run16 : Option (Grid 11) := box36647_9_gram216_run16Rows.map Grid.ofRows
private theorem box36647_9_gram216_run16_eq : (box36647_9_gram216_run8.bind (run row36647Orientation.signs 8 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a154615061654150214265a165216586948194)) = box36647_9_gram216_run16 := by decide +kernel

private def box36647_9_gram216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram216_run16.bind (run row36647Orientation.signs 8 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a15461))).map Grid.toRows)
private def box36647_9_gram216_run24 : Option (Grid 11) := box36647_9_gram216_run24Rows.map Grid.ofRows
private theorem box36647_9_gram216_run24_eq : (box36647_9_gram216_run16.bind (run row36647Orientation.signs 8 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a15461)) = box36647_9_gram216_run24 := by decide +kernel

private def box36647_9_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram216_run24.bind (run row36647Orientation.signs 8 0x108280218120821082a681a621a6a265a1658065869481949864))).map Grid.toRows)
private def box36647_9_gram216_run32 : Option (Grid 11) := box36647_9_gram216_run32Rows.map Grid.ofRows
private theorem box36647_9_gram216_run32_eq : (box36647_9_gram216_run24.bind (run row36647Orientation.signs 8 0x108280218120821082a681a621a6a265a1658065869481949864)) = box36647_9_gram216_run32 := by decide +kernel

private def box36647_9_gram216_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram216_run32.bind (run row36647Orientation.signs 5 0x108280218120821082a6))).map Grid.toRows)
private def box36647_9_gram216_run40 : Option (Grid 11) := box36647_9_gram216_run40Rows.map Grid.ofRows
private theorem box36647_9_gram216_run40_eq : (box36647_9_gram216_run32.bind (run row36647Orientation.signs 5 0x108280218120821082a6)) = box36647_9_gram216_run40 := by decide +kernel

private theorem box36647_9_gram216_run : box36647_9_gram200_right.bind (run row36647Orientation.signs 45 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a154615061654150214265a16521658694819498649164615464526152654242514265216561949154615242a621a661949564) = box36647_9_gram216_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a154615061654150214265a16521658694819498649164615464526152654242514265216561949154615242a621a661949564 box36647_9_gram216_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a154615061654150214265a16521658694819498649164615464526152654242514265 box36647_9_gram216_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a154615061654150214265a165216586948194 box36647_9_gram216_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a15461 box36647_9_gram216_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x108280218120821082a681a621a6a265a1658065869481949864 box36647_9_gram216_run32_eq (box36647_9_gram216_run40_eq)))))

def box36647_9_gram216 : Tree 11 := .close 45 0x108280218120821082a681a621a6a265a165806586948194986485649164615464526152605286a154615061654150214265a16521658694819498649164615464526152654242514265216561949154615242a621a661949564
private theorem box36647_9_gram216_checked : box36647_9_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram200_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram216_run (by decide +kernel)

def box36647_9_gram200 : Tree 11 := .split 1 0x9154 4 6 (-173368048372835) box36647_9_gram201 box36647_9_gram216
private theorem box36647_9_gram200_checked : box36647_9_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram182_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram200_run box36647_9_gram200_left_eq box36647_9_gram200_right_eq box36647_9_gram201_checked box36647_9_gram216_checked

def box36647_9_gram182 : Tree 11 := .split 1 0xa265 4 5 (22478031068008) box36647_9_gram183 box36647_9_gram200
theorem box36647_9_gram182_checked : box36647_9_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram181_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram182_run box36647_9_gram182_left_eq box36647_9_gram182_right_eq box36647_9_gram183_checked box36647_9_gram200_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
