module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.Bounds

/-! # Gram checks for row 19921 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram14_left.bind (run row19921Orientation.signs 6 0x42b1a05170b8a1b7b451b051))).map Grid.toRows)
private def box19921_14_gram15_run0 : Option (Grid 12) := box19921_14_gram15_run0Rows.map Grid.ofRows
private theorem box19921_14_gram15_run0_eq : (box19921_14_gram14_left.bind (run row19921Orientation.signs 6 0x42b1a05170b8a1b7b451b051)) = box19921_14_gram15_run0 := by decide +kernel

private theorem box19921_14_gram15_run : box19921_14_gram14_left.bind (run row19921Orientation.signs 6 0x42b1a05170b8a1b7b451b051) = box19921_14_gram15_run0 :=
  box19921_14_gram15_run0_eq

private def box19921_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram15_run0 0 0 3 11 (-97803126840255) false).map Grid.toRows)
private def box19921_14_gram15_left : Option (Grid 12) := box19921_14_gram15_leftRows.map Grid.ofRows
private theorem box19921_14_gram15_left_eq : splitChild? row19921Orientation.signs box19921_14_gram15_run0 0 0 3 11 (-97803126840255) false = box19921_14_gram15_left := by decide +kernel

private def box19921_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram15_run0 0 0 3 11 (-97803126840255) true).map Grid.toRows)
private def box19921_14_gram15_right : Option (Grid 12) := box19921_14_gram15_rightRows.map Grid.ofRows
private theorem box19921_14_gram15_right_eq : splitChild? row19921Orientation.signs box19921_14_gram15_run0 0 0 3 11 (-97803126840255) true = box19921_14_gram15_right := by decide +kernel

private def box19921_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram15_left.bind (run row19921Orientation.signs 27 0xa3b7b3a761a464b0b480a3b7b3a7605250b1a3b7b3a7a1b5a5b3b073807363a8a3b7b3a7615221303210a3b721b587b370b3b073b253))).map Grid.toRows)
private def box19921_14_gram16_run0 : Option (Grid 12) := box19921_14_gram16_run0Rows.map Grid.ofRows
private theorem box19921_14_gram16_run0_eq : (box19921_14_gram15_left.bind (run row19921Orientation.signs 27 0xa3b7b3a761a464b0b480a3b7b3a7605250b1a3b7b3a7a1b5a5b3b073807363a8a3b7b3a7615221303210a3b721b587b370b3b073b253)) = box19921_14_gram16_run0 := by decide +kernel

private theorem box19921_14_gram16_run : box19921_14_gram15_left.bind (run row19921Orientation.signs 27 0xa3b7b3a761a464b0b480a3b7b3a7605250b1a3b7b3a7a1b5a5b3b073807363a8a3b7b3a7615221303210a3b721b587b370b3b073b253) = box19921_14_gram16_run0 :=
  box19921_14_gram16_run0_eq

private def box19921_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram16_run0 0 0 1 11 (99061108965030) false).map Grid.toRows)
private def box19921_14_gram16_left : Option (Grid 12) := box19921_14_gram16_leftRows.map Grid.ofRows
private theorem box19921_14_gram16_left_eq : splitChild? row19921Orientation.signs box19921_14_gram16_run0 0 0 1 11 (99061108965030) false = box19921_14_gram16_left := by decide +kernel

private def box19921_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram16_run0 0 0 1 11 (99061108965030) true).map Grid.toRows)
private def box19921_14_gram16_right : Option (Grid 12) := box19921_14_gram16_rightRows.map Grid.ofRows
private theorem box19921_14_gram16_right_eq : splitChild? row19921Orientation.signs box19921_14_gram16_run0 0 0 1 11 (99061108965030) true = box19921_14_gram16_right := by decide +kernel

private def box19921_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram16_left.bind (run row19921Orientation.signs 3 0x605260b150b1))).map Grid.toRows)
private def box19921_14_gram17_run0 : Option (Grid 12) := box19921_14_gram17_run0Rows.map Grid.ofRows
private theorem box19921_14_gram17_run0_eq : (box19921_14_gram16_left.bind (run row19921Orientation.signs 3 0x605260b150b1)) = box19921_14_gram17_run0 := by decide +kernel

private theorem box19921_14_gram17_run : box19921_14_gram16_left.bind (run row19921Orientation.signs 3 0x605260b150b1) = box19921_14_gram17_run0 :=
  box19921_14_gram17_run0_eq

private def box19921_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram17_run0 0 0 3 11 (-101199666968447) false).map Grid.toRows)
private def box19921_14_gram17_left : Option (Grid 12) := box19921_14_gram17_leftRows.map Grid.ofRows
private theorem box19921_14_gram17_left_eq : splitChild? row19921Orientation.signs box19921_14_gram17_run0 0 0 3 11 (-101199666968447) false = box19921_14_gram17_left := by decide +kernel

private def box19921_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram17_run0 0 0 3 11 (-101199666968447) true).map Grid.toRows)
private def box19921_14_gram17_right : Option (Grid 12) := box19921_14_gram17_rightRows.map Grid.ofRows
private theorem box19921_14_gram17_right_eq : splitChild? row19921Orientation.signs box19921_14_gram17_run0 0 0 3 11 (-101199666968447) true = box19921_14_gram17_right := by decide +kernel

private def box19921_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram17_left.bind (run row19921Orientation.signs 32 0x42a6a263a25343a260b1423121306320321042a621b561a4a263b253a25364b160b161b0b48021306320321021b561a4a5b3a1b3b073b253605264b160b150b1847163b061b0b48021303210a1b7b3a743a721b561a4a1b381b371b38173b0738073b25364b153b121303210a3b7b3a721b561a487b361b0a3b7a1b7b3a7a1b371b3a3b7))).map Grid.toRows)
private def box19921_14_gram18_run0 : Option (Grid 12) := box19921_14_gram18_run0Rows.map Grid.ofRows
private theorem box19921_14_gram18_run0_eq : (box19921_14_gram17_left.bind (run row19921Orientation.signs 32 0x42a6a263a25343a260b1423121306320321042a621b561a4a263b253a25364b160b161b0b48021306320321021b561a4a5b3a1b3b073b253605264b160b150b1847163b061b0b48021303210a1b7b3a743a721b561a4a1b381b371b38173b0738073b25364b153b121303210a3b7b3a721b561a487b361b0a3b7a1b7b3a7a1b371b3a3b7)) = box19921_14_gram18_run0 := by decide +kernel

private def box19921_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram18_run0.bind (run row19921Orientation.signs 32 0x42a6a263a25343a260b1423121306320321042a621b561a4a263b253a25364b160b161b0b48021306320321021b561a4a5b3a1b3b073b253605264b160b150b1847163b0))).map Grid.toRows)
private def box19921_14_gram18_run32 : Option (Grid 12) := box19921_14_gram18_run32Rows.map Grid.ofRows
private theorem box19921_14_gram18_run32_eq : (box19921_14_gram18_run0.bind (run row19921Orientation.signs 32 0x42a6a263a25343a260b1423121306320321042a621b561a4a263b253a25364b160b161b0b48021306320321021b561a4a5b3a1b3b073b253605264b160b150b1847163b0)) = box19921_14_gram18_run32 := by decide +kernel

private def box19921_14_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram18_run32.bind (run row19921Orientation.signs 2 0x42a6a263))).map Grid.toRows)
private def box19921_14_gram18_run64 : Option (Grid 12) := box19921_14_gram18_run64Rows.map Grid.ofRows
private theorem box19921_14_gram18_run64_eq : (box19921_14_gram18_run32.bind (run row19921Orientation.signs 2 0x42a6a263)) = box19921_14_gram18_run64 := by decide +kernel

private theorem box19921_14_gram18_run : box19921_14_gram17_left.bind (run row19921Orientation.signs 66 0x42a6a263a25343a260b1423121306320321042a621b561a4a263b253a25364b160b161b0b48021306320321021b561a4a5b3a1b3b073b253605264b160b150b1847163b061b0b48021303210a1b7b3a743a721b561a4a1b381b371b38173b0738073b25364b153b121303210a3b7b3a721b561a487b361b0a3b7a1b7b3a7a1b371b3a3b7) = box19921_14_gram18_run64 :=
  run_from_eq row19921Orientation.signs 32 34 0x42a6a263a25343a260b1423121306320321042a621b561a4a263b253a25364b160b161b0b48021306320321021b561a4a5b3a1b3b073b253605264b160b150b1847163b061b0b48021303210a1b7b3a743a721b561a4a1b381b371b38173b0738073b25364b153b121303210a3b7b3a721b561a487b361b0a3b7a1b7b3a7a1b371b3a3b7 box19921_14_gram18_run0_eq (run_from_eq row19921Orientation.signs 32 2 0x42a6a263a25343a260b1423121306320321042a621b561a4a263b253a25364b160b161b0b48021306320321021b561a4a5b3a1b3b073b253605264b160b150b1847163b0 box19921_14_gram18_run32_eq (box19921_14_gram18_run64_eq))

private def box19921_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram18_run64 0 0 1 11 (96357926399402) false).map Grid.toRows)
private def box19921_14_gram18_left : Option (Grid 12) := box19921_14_gram18_leftRows.map Grid.ofRows
private theorem box19921_14_gram18_left_eq : splitChild? row19921Orientation.signs box19921_14_gram18_run64 0 0 1 11 (96357926399402) false = box19921_14_gram18_left := by decide +kernel

private def box19921_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram18_run64 0 0 1 11 (96357926399402) true).map Grid.toRows)
private def box19921_14_gram18_right : Option (Grid 12) := box19921_14_gram18_rightRows.map Grid.ofRows
private theorem box19921_14_gram18_right_eq : splitChild? row19921Orientation.signs box19921_14_gram18_run64 0 0 1 11 (96357926399402) true = box19921_14_gram18_right := by decide +kernel

private def box19921_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram18_left.bind (run row19921Orientation.signs 32 0xa043a062604264b1b4a142314031b42143212130321042a621a4a263a25343a2a1322130321042a621a4a263a2532130321042a621a4a263423121306320321042a6a263a25343a260b1423121306320321042a621b561a4a263b253a25343a260b1213063203210a1b721b561a4a5b3a1b371b3a0b353b160b1b051))).map Grid.toRows)
private def box19921_14_gram19_run0 : Option (Grid 12) := box19921_14_gram19_run0Rows.map Grid.ofRows
private theorem box19921_14_gram19_run0_eq : (box19921_14_gram18_left.bind (run row19921Orientation.signs 32 0xa043a062604264b1b4a142314031b42143212130321042a621a4a263a25343a2a1322130321042a621a4a263a2532130321042a621a4a263423121306320321042a6a263a25343a260b1423121306320321042a621b561a4a263b253a25343a260b1213063203210a1b721b561a4a5b3a1b371b3a0b353b160b1b051)) = box19921_14_gram19_run0 := by decide +kernel

private def box19921_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram19_run0.bind (run row19921Orientation.signs 30 0xa043a062604264b1b4a142314031b42143212130321042a621a4a263a25343a2a1322130321042a621a4a263a2532130321042a621a4a26342312130))).map Grid.toRows)
private def box19921_14_gram19_run32 : Option (Grid 12) := box19921_14_gram19_run32Rows.map Grid.ofRows
private theorem box19921_14_gram19_run32_eq : (box19921_14_gram19_run0.bind (run row19921Orientation.signs 30 0xa043a062604264b1b4a142314031b42143212130321042a621a4a263a25343a2a1322130321042a621a4a263a2532130321042a621a4a26342312130)) = box19921_14_gram19_run32 := by decide +kernel

private theorem box19921_14_gram19_run : box19921_14_gram18_left.bind (run row19921Orientation.signs 62 0xa043a062604264b1b4a142314031b42143212130321042a621a4a263a25343a2a1322130321042a621a4a263a2532130321042a621a4a263423121306320321042a6a263a25343a260b1423121306320321042a621b561a4a263b253a25343a260b1213063203210a1b721b561a4a5b3a1b371b3a0b353b160b1b051) = box19921_14_gram19_run32 :=
  run_from_eq row19921Orientation.signs 32 30 0xa043a062604264b1b4a142314031b42143212130321042a621a4a263a25343a2a1322130321042a621a4a263a2532130321042a621a4a263423121306320321042a6a263a25343a260b1423121306320321042a621b561a4a263b253a25343a260b1213063203210a1b721b561a4a5b3a1b371b3a0b353b160b1b051 box19921_14_gram19_run0_eq (box19921_14_gram19_run32_eq)

def box19921_14_gram19 : Tree 12 := .close 62 0xa043a062604264b1b4a142314031b42143212130321042a621a4a263a25343a2a1322130321042a621a4a263a2532130321042a621a4a263423121306320321042a6a263a25343a260b1423121306320321042a621b561a4a263b253a25343a260b1213063203210a1b721b561a4a5b3a1b371b3a0b353b160b1b051
private theorem box19921_14_gram19_checked : box19921_14_gram19.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram19_run (by decide +kernel)

private def box19921_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram18_right.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a2423121306320321042a621b5a263b253a25343a260b1423163b021306320321042a621b561a4a5b3a1b3a263b253a25343a253b160b1b051423163203210))).map Grid.toRows)
private def box19921_14_gram20_run0 : Option (Grid 12) := box19921_14_gram20_run0Rows.map Grid.ofRows
private theorem box19921_14_gram20_run0_eq : (box19921_14_gram18_right.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a2423121306320321042a621b5a263b253a25343a260b1423163b021306320321042a621b561a4a5b3a1b3a263b253a25343a253b160b1b051423163203210)) = box19921_14_gram20_run0 := by decide +kernel

private def box19921_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram20_run0.bind (run row19921Orientation.signs 17 0xa342423143212130321042a621a4a263a25343a242312130321042a621a4a263a253))).map Grid.toRows)
private def box19921_14_gram20_run32 : Option (Grid 12) := box19921_14_gram20_run32Rows.map Grid.ofRows
private theorem box19921_14_gram20_run32_eq : (box19921_14_gram20_run0.bind (run row19921Orientation.signs 17 0xa342423143212130321042a621a4a263a25343a242312130321042a621a4a263a253)) = box19921_14_gram20_run32 := by decide +kernel

private theorem box19921_14_gram20_run : box19921_14_gram18_right.bind (run row19921Orientation.signs 49 0xa342423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a2423121306320321042a621b5a263b253a25343a260b1423163b021306320321042a621b561a4a5b3a1b3a263b253a25343a253b160b1b051423163203210) = box19921_14_gram20_run32 :=
  run_from_eq row19921Orientation.signs 32 17 0xa342423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a2423121306320321042a621b5a263b253a25343a260b1423163b021306320321042a621b561a4a5b3a1b3a263b253a25343a253b160b1b051423163203210 box19921_14_gram20_run0_eq (box19921_14_gram20_run32_eq)

def box19921_14_gram20 : Tree 12 := .close 49 0xa342423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a2423121306320321042a621b5a263b253a25343a260b1423163b021306320321042a621b561a4a5b3a1b3a263b253a25343a253b160b1b051423163203210
private theorem box19921_14_gram20_checked : box19921_14_gram20.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram20_run (by decide +kernel)

def box19921_14_gram18 : Tree 12 := .split 66 0x42a6a263a25343a260b1423121306320321042a621b561a4a263b253a25364b160b161b0b48021306320321021b561a4a5b3a1b3b073b253605264b160b150b1847163b061b0b48021303210a1b7b3a743a721b561a4a1b381b371b38173b0738073b25364b153b121303210a3b7b3a721b561a487b361b0a3b7a1b7b3a7a1b371b3a3b7 1 11 (96357926399402) box19921_14_gram19 box19921_14_gram20
private theorem box19921_14_gram18_checked : box19921_14_gram18.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram18_run box19921_14_gram18_left_eq box19921_14_gram18_right_eq box19921_14_gram19_checked box19921_14_gram20_checked

private def box19921_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram17_right.bind (run row19921Orientation.signs 32 0x43a24231a26343a22130321042a6a26321b5b253a253427121306320321060b12130321043a721b561a4b253725364b1b4a161b021303210a3b7a1b7a1b521b561a4a5b372b3a1b371b3b073b25363b0))).map Grid.toRows)
private def box19921_14_gram21_run0 : Option (Grid 12) := box19921_14_gram21_run0Rows.map Grid.ofRows
private theorem box19921_14_gram21_run0_eq : (box19921_14_gram17_right.bind (run row19921Orientation.signs 32 0x43a24231a26343a22130321042a6a26321b5b253a253427121306320321060b12130321043a721b561a4b253725364b1b4a161b021303210a3b7a1b7a1b521b561a4a5b372b3a1b371b3b073b25363b0)) = box19921_14_gram21_run0 := by decide +kernel

private def box19921_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram21_run0.bind (run row19921Orientation.signs 8 0x43a24231a26343a22130321042a6a263))).map Grid.toRows)
private def box19921_14_gram21_run32 : Option (Grid 12) := box19921_14_gram21_run32Rows.map Grid.ofRows
private theorem box19921_14_gram21_run32_eq : (box19921_14_gram21_run0.bind (run row19921Orientation.signs 8 0x43a24231a26343a22130321042a6a263)) = box19921_14_gram21_run32 := by decide +kernel

private theorem box19921_14_gram21_run : box19921_14_gram17_right.bind (run row19921Orientation.signs 40 0x43a24231a26343a22130321042a6a26321b5b253a253427121306320321060b12130321043a721b561a4b253725364b1b4a161b021303210a3b7a1b7a1b521b561a4a5b372b3a1b371b3b073b25363b0) = box19921_14_gram21_run32 :=
  run_from_eq row19921Orientation.signs 32 8 0x43a24231a26343a22130321042a6a26321b5b253a253427121306320321060b12130321043a721b561a4b253725364b1b4a161b021303210a3b7a1b7a1b521b561a4a5b372b3a1b371b3b073b25363b0 box19921_14_gram21_run0_eq (box19921_14_gram21_run32_eq)

private def box19921_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram21_run32 0 0 1 11 (96357926399402) false).map Grid.toRows)
private def box19921_14_gram21_left : Option (Grid 12) := box19921_14_gram21_leftRows.map Grid.ofRows
private theorem box19921_14_gram21_left_eq : splitChild? row19921Orientation.signs box19921_14_gram21_run32 0 0 1 11 (96357926399402) false = box19921_14_gram21_left := by decide +kernel

private def box19921_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram21_run32 0 0 1 11 (96357926399402) true).map Grid.toRows)
private def box19921_14_gram21_right : Option (Grid 12) := box19921_14_gram21_rightRows.map Grid.ofRows
private theorem box19921_14_gram21_right_eq : splitChild? row19921Orientation.signs box19921_14_gram21_run32 0 0 1 11 (96357926399402) true = box19921_14_gram21_right := by decide +kernel

private def box19921_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram21_left.bind (run row19921Orientation.signs 9 0x504254b150b140b1b4a1b0717031a1b771b3))).map Grid.toRows)
private def box19921_14_gram22_run0 : Option (Grid 12) := box19921_14_gram22_run0Rows.map Grid.ofRows
private theorem box19921_14_gram22_run0_eq : (box19921_14_gram21_left.bind (run row19921Orientation.signs 9 0x504254b150b140b1b4a1b0717031a1b771b3)) = box19921_14_gram22_run0 := by decide +kernel

private theorem box19921_14_gram22_run : box19921_14_gram21_left.bind (run row19921Orientation.signs 9 0x504254b150b140b1b4a1b0717031a1b771b3) = box19921_14_gram22_run0 :=
  box19921_14_gram22_run0_eq

def box19921_14_gram22 : Tree 12 := .close 9 0x504254b150b140b1b4a1b0717031a1b771b3
private theorem box19921_14_gram22_checked : box19921_14_gram22.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram22_run (by decide +kernel)

private def box19921_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram21_right.bind (run row19921Orientation.signs 32 0xa04343a2a0424231403143212130321042a621a4a263a25343a242312130321042a621a4a263a2534231213063203210a1b742a621b5a5b371b3a0b3b253a25343a253b160b1b0514231))).map Grid.toRows)
private def box19921_14_gram23_run0 : Option (Grid 12) := box19921_14_gram23_run0Rows.map Grid.ofRows
private theorem box19921_14_gram23_run0_eq : (box19921_14_gram21_right.bind (run row19921Orientation.signs 32 0xa04343a2a0424231403143212130321042a621a4a263a25343a242312130321042a621a4a263a2534231213063203210a1b742a621b5a5b371b3a0b3b253a25343a253b160b1b0514231)) = box19921_14_gram23_run0 := by decide +kernel

private def box19921_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram23_run0.bind (run row19921Orientation.signs 5 0xa04343a2a04242314031))).map Grid.toRows)
private def box19921_14_gram23_run32 : Option (Grid 12) := box19921_14_gram23_run32Rows.map Grid.ofRows
private theorem box19921_14_gram23_run32_eq : (box19921_14_gram23_run0.bind (run row19921Orientation.signs 5 0xa04343a2a04242314031)) = box19921_14_gram23_run32 := by decide +kernel

private theorem box19921_14_gram23_run : box19921_14_gram21_right.bind (run row19921Orientation.signs 37 0xa04343a2a0424231403143212130321042a621a4a263a25343a242312130321042a621a4a263a2534231213063203210a1b742a621b5a5b371b3a0b3b253a25343a253b160b1b0514231) = box19921_14_gram23_run32 :=
  run_from_eq row19921Orientation.signs 32 5 0xa04343a2a0424231403143212130321042a621a4a263a25343a242312130321042a621a4a263a2534231213063203210a1b742a621b5a5b371b3a0b3b253a25343a253b160b1b0514231 box19921_14_gram23_run0_eq (box19921_14_gram23_run32_eq)

def box19921_14_gram23 : Tree 12 := .close 37 0xa04343a2a0424231403143212130321042a621a4a263a25343a242312130321042a621a4a263a2534231213063203210a1b742a621b5a5b371b3a0b3b253a25343a253b160b1b0514231
private theorem box19921_14_gram23_checked : box19921_14_gram23.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram23_run (by decide +kernel)

def box19921_14_gram21 : Tree 12 := .split 40 0x43a24231a26343a22130321042a6a26321b5b253a253427121306320321060b12130321043a721b561a4b253725364b1b4a161b021303210a3b7a1b7a1b521b561a4a5b372b3a1b371b3b073b25363b0 1 11 (96357926399402) box19921_14_gram22 box19921_14_gram23
private theorem box19921_14_gram21_checked : box19921_14_gram21.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram21_run box19921_14_gram21_left_eq box19921_14_gram21_right_eq box19921_14_gram22_checked box19921_14_gram23_checked

def box19921_14_gram17 : Tree 12 := .split 3 0x605260b150b1 3 11 (-101199666968447) box19921_14_gram18 box19921_14_gram21
private theorem box19921_14_gram17_checked : box19921_14_gram17.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram17_run box19921_14_gram17_left_eq box19921_14_gram17_right_eq box19921_14_gram18_checked box19921_14_gram21_checked

private def box19921_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram16_right.bind (run row19921Orientation.signs 32 0x32102130321021b5b2532130321021b5b2532130321061a464b12130321021b561a4b25364b1b4a163b061b02130321021b561a4a5b3a1b3b253605253b160b150b1b051))).map Grid.toRows)
private def box19921_14_gram24_run0 : Option (Grid 12) := box19921_14_gram24_run0Rows.map Grid.ofRows
private theorem box19921_14_gram24_run0_eq : (box19921_14_gram16_right.bind (run row19921Orientation.signs 32 0x32102130321021b5b2532130321021b5b2532130321061a464b12130321021b561a4b25364b1b4a163b061b02130321021b561a4a5b3a1b3b253605253b160b150b1b051)) = box19921_14_gram24_run0 := by decide +kernel

private def box19921_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram24_run0.bind (run row19921Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box19921_14_gram24_run32 : Option (Grid 12) := box19921_14_gram24_run32Rows.map Grid.ofRows
private theorem box19921_14_gram24_run32_eq : (box19921_14_gram24_run0.bind (run row19921Orientation.signs 2 0x32102130)) = box19921_14_gram24_run32 := by decide +kernel

private theorem box19921_14_gram24_run : box19921_14_gram16_right.bind (run row19921Orientation.signs 34 0x32102130321021b5b2532130321021b5b2532130321061a464b12130321021b561a4b25364b1b4a163b061b02130321021b561a4a5b3a1b3b253605253b160b150b1b051) = box19921_14_gram24_run32 :=
  run_from_eq row19921Orientation.signs 32 2 0x32102130321021b5b2532130321021b5b2532130321061a464b12130321021b561a4b25364b1b4a163b061b02130321021b561a4a5b3a1b3b253605253b160b150b1b051 box19921_14_gram24_run0_eq (box19921_14_gram24_run32_eq)

private def box19921_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram24_run32 0 0 3 11 (-101199666968447) false).map Grid.toRows)
private def box19921_14_gram24_left : Option (Grid 12) := box19921_14_gram24_leftRows.map Grid.ofRows
private theorem box19921_14_gram24_left_eq : splitChild? row19921Orientation.signs box19921_14_gram24_run32 0 0 3 11 (-101199666968447) false = box19921_14_gram24_left := by decide +kernel

private def box19921_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram24_run32 0 0 3 11 (-101199666968447) true).map Grid.toRows)
private def box19921_14_gram24_right : Option (Grid 12) := box19921_14_gram24_rightRows.map Grid.ofRows
private theorem box19921_14_gram24_right_eq : splitChild? row19921Orientation.signs box19921_14_gram24_run32 0 0 3 11 (-101199666968447) true = box19921_14_gram24_right := by decide +kernel

private def box19921_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram24_left.bind (run row19921Orientation.signs 32 0xa24343a2432121303210a3b7b3a742a621a4a1b3a263a25363b142b1b4a1437163a021303210a3b742a621b561a4a5b3a1b371b3a0b3a263b253a253605263b153b150b1b031))).map Grid.toRows)
private def box19921_14_gram25_run0 : Option (Grid 12) := box19921_14_gram25_run0Rows.map Grid.ofRows
private theorem box19921_14_gram25_run0_eq : (box19921_14_gram24_left.bind (run row19921Orientation.signs 32 0xa24343a2432121303210a3b7b3a742a621a4a1b3a263a25363b142b1b4a1437163a021303210a3b742a621b561a4a5b3a1b371b3a0b3a263b253a253605263b153b150b1b031)) = box19921_14_gram25_run0 := by decide +kernel

private def box19921_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram25_run0.bind (run row19921Orientation.signs 3 0xa24343a24321))).map Grid.toRows)
private def box19921_14_gram25_run32 : Option (Grid 12) := box19921_14_gram25_run32Rows.map Grid.ofRows
private theorem box19921_14_gram25_run32_eq : (box19921_14_gram25_run0.bind (run row19921Orientation.signs 3 0xa24343a24321)) = box19921_14_gram25_run32 := by decide +kernel

private theorem box19921_14_gram25_run : box19921_14_gram24_left.bind (run row19921Orientation.signs 35 0xa24343a2432121303210a3b7b3a742a621a4a1b3a263a25363b142b1b4a1437163a021303210a3b742a621b561a4a5b3a1b371b3a0b3a263b253a253605263b153b150b1b031) = box19921_14_gram25_run32 :=
  run_from_eq row19921Orientation.signs 32 3 0xa24343a2432121303210a3b7b3a742a621a4a1b3a263a25363b142b1b4a1437163a021303210a3b742a621b561a4a5b3a1b371b3a0b3a263b253a253605263b153b150b1b031 box19921_14_gram25_run0_eq (box19921_14_gram25_run32_eq)

def box19921_14_gram25 : Tree 12 := .close 35 0xa24343a2432121303210a3b7b3a742a621a4a1b3a263a25363b142b1b4a1437163a021303210a3b742a621b561a4a5b3a1b371b3a0b3a263b253a253605263b153b150b1b031
private theorem box19921_14_gram25_checked : box19921_14_gram25.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram25_run (by decide +kernel)

private def box19921_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram24_right.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621a4a26343a24231213042a6a25343a242313210a26343a2427121306320321042a621b572b3a263b253a253725360b121306320321043a721b561a4a5b3a1b360b1a3b761a4a1b3b073b25353b1))).map Grid.toRows)
private def box19921_14_gram26_run0 : Option (Grid 12) := box19921_14_gram26_run0Rows.map Grid.ofRows
private theorem box19921_14_gram26_run0_eq : (box19921_14_gram24_right.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621a4a26343a24231213042a6a25343a242313210a26343a2427121306320321042a621b572b3a263b253a253725360b121306320321043a721b561a4a5b3a1b360b1a3b761a4a1b3b073b25353b1)) = box19921_14_gram26_run0 := by decide +kernel

private def box19921_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram26_run0.bind (run row19921Orientation.signs 29 0xa24343a2423143212130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621a4a26343a24231213042a6a253))).map Grid.toRows)
private def box19921_14_gram26_run32 : Option (Grid 12) := box19921_14_gram26_run32Rows.map Grid.ofRows
private theorem box19921_14_gram26_run32_eq : (box19921_14_gram26_run0.bind (run row19921Orientation.signs 29 0xa24343a2423143212130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621a4a26343a24231213042a6a253)) = box19921_14_gram26_run32 := by decide +kernel

private theorem box19921_14_gram26_run : box19921_14_gram24_right.bind (run row19921Orientation.signs 61 0xa24343a2423143212130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621a4a26343a24231213042a6a25343a242313210a26343a2427121306320321042a621b572b3a263b253a253725360b121306320321043a721b561a4a5b3a1b360b1a3b761a4a1b3b073b25353b1) = box19921_14_gram26_run32 :=
  run_from_eq row19921Orientation.signs 32 29 0xa24343a2423143212130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621a4a26343a24231213042a6a25343a242313210a26343a2427121306320321042a621b572b3a263b253a253725360b121306320321043a721b561a4a5b3a1b360b1a3b761a4a1b3b073b25353b1 box19921_14_gram26_run0_eq (box19921_14_gram26_run32_eq)

def box19921_14_gram26 : Tree 12 := .close 61 0xa24343a2423143212130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621a4a26343a24231213042a6a25343a242313210a26343a2427121306320321042a621b572b3a263b253a253725360b121306320321043a721b561a4a5b3a1b360b1a3b761a4a1b3b073b25353b1
private theorem box19921_14_gram26_checked : box19921_14_gram26.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram26_run (by decide +kernel)

def box19921_14_gram24 : Tree 12 := .split 34 0x32102130321021b5b2532130321021b5b2532130321061a464b12130321021b561a4b25364b1b4a163b061b02130321021b561a4a5b3a1b3b253605253b160b150b1b051 3 11 (-101199666968447) box19921_14_gram25 box19921_14_gram26
private theorem box19921_14_gram24_checked : box19921_14_gram24.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram24_run box19921_14_gram24_left_eq box19921_14_gram24_right_eq box19921_14_gram25_checked box19921_14_gram26_checked

def box19921_14_gram16 : Tree 12 := .split 27 0xa3b7b3a761a464b0b480a3b7b3a7605250b1a3b7b3a7a1b5a5b3b073807363a8a3b7b3a7615221303210a3b721b587b370b3b073b253 1 11 (99061108965030) box19921_14_gram17 box19921_14_gram24
private theorem box19921_14_gram16_checked : box19921_14_gram16.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram16_run box19921_14_gram16_left_eq box19921_14_gram16_right_eq box19921_14_gram17_checked box19921_14_gram24_checked

private def box19921_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram15_right.bind (run row19921Orientation.signs 21 0x61522130321021b561a4a8b3b0738073b2532130321064a8a8b7a3b7a1b521b587b3a5b370b3b073b253))).map Grid.toRows)
private def box19921_14_gram27_run0 : Option (Grid 12) := box19921_14_gram27_run0Rows.map Grid.ofRows
private theorem box19921_14_gram27_run0_eq : (box19921_14_gram15_right.bind (run row19921Orientation.signs 21 0x61522130321021b561a4a8b3b0738073b2532130321064a8a8b7a3b7a1b521b587b3a5b370b3b073b253)) = box19921_14_gram27_run0 := by decide +kernel

private theorem box19921_14_gram27_run : box19921_14_gram15_right.bind (run row19921Orientation.signs 21 0x61522130321021b561a4a8b3b0738073b2532130321064a8a8b7a3b7a1b521b587b3a5b370b3b073b253) = box19921_14_gram27_run0 :=
  box19921_14_gram27_run0_eq

private def box19921_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram27_run0 0 0 1 11 (99061108965030) false).map Grid.toRows)
private def box19921_14_gram27_left : Option (Grid 12) := box19921_14_gram27_leftRows.map Grid.ofRows
private theorem box19921_14_gram27_left_eq : splitChild? row19921Orientation.signs box19921_14_gram27_run0 0 0 1 11 (99061108965030) false = box19921_14_gram27_left := by decide +kernel

private def box19921_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram27_run0 0 0 1 11 (99061108965030) true).map Grid.toRows)
private def box19921_14_gram27_right : Option (Grid 12) := box19921_14_gram27_rightRows.map Grid.ofRows
private theorem box19921_14_gram27_right_eq : splitChild? row19921Orientation.signs box19921_14_gram27_run0 0 0 1 11 (99061108965030) true = box19921_14_gram27_right := by decide +kernel

private def box19921_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram27_left.bind (run row19921Orientation.signs 32 0xa14343a2a142423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a24231321042a621b5a263b253a25343a242712130321042a672b3a263b25121306320321021b5b253a25360b161a464b1b4a163b061b0213063203210a1b7a1b521b5605260b150b1b051))).map Grid.toRows)
private def box19921_14_gram28_run0 : Option (Grid 12) := box19921_14_gram28_run0Rows.map Grid.ofRows
private theorem box19921_14_gram28_run0_eq : (box19921_14_gram27_left.bind (run row19921Orientation.signs 32 0xa14343a2a142423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a24231321042a621b5a263b253a25343a242712130321042a672b3a263b25121306320321021b5b253a25360b161a464b1b4a163b061b0213063203210a1b7a1b521b5605260b150b1b051)) = box19921_14_gram28_run0 := by decide +kernel

private def box19921_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram28_run0.bind (run row19921Orientation.signs 32 0xa14343a2a142423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a24231321042a621b5a263))).map Grid.toRows)
private def box19921_14_gram28_run32 : Option (Grid 12) := box19921_14_gram28_run32Rows.map Grid.ofRows
private theorem box19921_14_gram28_run32_eq : (box19921_14_gram28_run0.bind (run row19921Orientation.signs 32 0xa14343a2a142423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a24231321042a621b5a263)) = box19921_14_gram28_run32 := by decide +kernel

private theorem box19921_14_gram28_run : box19921_14_gram27_left.bind (run row19921Orientation.signs 64 0xa14343a2a142423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a24231321042a621b5a263b253a25343a242712130321042a672b3a263b25121306320321021b5b253a25360b161a464b1b4a163b061b0213063203210a1b7a1b521b5605260b150b1b051) = box19921_14_gram28_run32 :=
  run_from_eq row19921Orientation.signs 32 32 0xa14343a2a142423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a24231321042a621b5a263b253a25343a242712130321042a672b3a263b25121306320321021b5b253a25360b161a464b1b4a163b061b0213063203210a1b7a1b521b5605260b150b1b051 box19921_14_gram28_run0_eq (box19921_14_gram28_run32_eq)

def box19921_14_gram28 : Tree 12 := .close 64 0xa14343a2a142423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a24231321042a621b5a263b253a25343a242712130321042a672b3a263b25121306320321021b5b253a25360b161a464b1b4a163b061b0213063203210a1b7a1b521b5605260b150b1b051
private theorem box19921_14_gram28_checked : box19921_14_gram28.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram28_run (by decide +kernel)

private def box19921_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram27_right.bind (run row19921Orientation.signs 17 0x64b161a464b161a464b1b48061a480a364b161b0a1b7a0b3605260b150b1b251b051))).map Grid.toRows)
private def box19921_14_gram29_run0 : Option (Grid 12) := box19921_14_gram29_run0Rows.map Grid.ofRows
private theorem box19921_14_gram29_run0_eq : (box19921_14_gram27_right.bind (run row19921Orientation.signs 17 0x64b161a464b161a464b1b48061a480a364b161b0a1b7a0b3605260b150b1b251b051)) = box19921_14_gram29_run0 := by decide +kernel

private theorem box19921_14_gram29_run : box19921_14_gram27_right.bind (run row19921Orientation.signs 17 0x64b161a464b161a464b1b48061a480a364b161b0a1b7a0b3605260b150b1b251b051) = box19921_14_gram29_run0 :=
  box19921_14_gram29_run0_eq

private def box19921_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram29_run0 0 0 3 11 (-93187677485185) false).map Grid.toRows)
private def box19921_14_gram29_left : Option (Grid 12) := box19921_14_gram29_leftRows.map Grid.ofRows
private theorem box19921_14_gram29_left_eq : splitChild? row19921Orientation.signs box19921_14_gram29_run0 0 0 3 11 (-93187677485185) false = box19921_14_gram29_left := by decide +kernel

private def box19921_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram29_run0 0 0 3 11 (-93187677485185) true).map Grid.toRows)
private def box19921_14_gram29_right : Option (Grid 12) := box19921_14_gram29_rightRows.map Grid.ofRows
private theorem box19921_14_gram29_right_eq : splitChild? row19921Orientation.signs box19921_14_gram29_run0 0 0 3 11 (-93187677485185) true = box19921_14_gram29_right := by decide +kernel

private def box19921_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram29_left.bind (run row19921Orientation.signs 19 0x3210b4802130321021b561a480a38073605264b150b161b0a3b7a1b5a8b387b3a5b3b073b253))).map Grid.toRows)
private def box19921_14_gram30_run0 : Option (Grid 12) := box19921_14_gram30_run0Rows.map Grid.ofRows
private theorem box19921_14_gram30_run0_eq : (box19921_14_gram29_left.bind (run row19921Orientation.signs 19 0x3210b4802130321021b561a480a38073605264b150b161b0a3b7a1b5a8b387b3a5b3b073b253)) = box19921_14_gram30_run0 := by decide +kernel

private theorem box19921_14_gram30_run : box19921_14_gram29_left.bind (run row19921Orientation.signs 19 0x3210b4802130321021b561a480a38073605264b150b161b0a3b7a1b5a8b387b3a5b3b073b253) = box19921_14_gram30_run0 :=
  box19921_14_gram30_run0_eq

private def box19921_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram30_run0 0 0 1 11 (101764291530658) false).map Grid.toRows)
private def box19921_14_gram30_left : Option (Grid 12) := box19921_14_gram30_leftRows.map Grid.ofRows
private theorem box19921_14_gram30_left_eq : splitChild? row19921Orientation.signs box19921_14_gram30_run0 0 0 1 11 (101764291530658) false = box19921_14_gram30_left := by decide +kernel

private def box19921_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram30_run0 0 0 1 11 (101764291530658) true).map Grid.toRows)
private def box19921_14_gram30_right : Option (Grid 12) := box19921_14_gram30_rightRows.map Grid.ofRows
private theorem box19921_14_gram30_right_eq : splitChild? row19921Orientation.signs box19921_14_gram30_run0 0 0 1 11 (101764291530658) true = box19921_14_gram30_right := by decide +kernel

private def box19921_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram30_left.bind (run row19921Orientation.signs 32 0xa243423143212130321042a621a4a263a25343a243b14231b4212130321042a643a221b5a263b253a25321306320321042a621b5b253a25364b160b1427163b0213061a463203210a1b7a1b521b5a5b372b371b364b153b1b251b05161b0))).map Grid.toRows)
private def box19921_14_gram31_run0 : Option (Grid 12) := box19921_14_gram31_run0Rows.map Grid.ofRows
private theorem box19921_14_gram31_run0_eq : (box19921_14_gram30_left.bind (run row19921Orientation.signs 32 0xa243423143212130321042a621a4a263a25343a243b14231b4212130321042a643a221b5a263b253a25321306320321042a621b5b253a25364b160b1427163b0213061a463203210a1b7a1b521b5a5b372b371b364b153b1b251b05161b0)) = box19921_14_gram31_run0 := by decide +kernel

private def box19921_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram31_run0.bind (run row19921Orientation.signs 15 0xa243423143212130321042a621a4a263a25343a243b14231b42121303210))).map Grid.toRows)
private def box19921_14_gram31_run32 : Option (Grid 12) := box19921_14_gram31_run32Rows.map Grid.ofRows
private theorem box19921_14_gram31_run32_eq : (box19921_14_gram31_run0.bind (run row19921Orientation.signs 15 0xa243423143212130321042a621a4a263a25343a243b14231b42121303210)) = box19921_14_gram31_run32 := by decide +kernel

private theorem box19921_14_gram31_run : box19921_14_gram30_left.bind (run row19921Orientation.signs 47 0xa243423143212130321042a621a4a263a25343a243b14231b4212130321042a643a221b5a263b253a25321306320321042a621b5b253a25364b160b1427163b0213061a463203210a1b7a1b521b5a5b372b371b364b153b1b251b05161b0) = box19921_14_gram31_run32 :=
  run_from_eq row19921Orientation.signs 32 15 0xa243423143212130321042a621a4a263a25343a243b14231b4212130321042a643a221b5a263b253a25321306320321042a621b5b253a25364b160b1427163b0213061a463203210a1b7a1b521b5a5b372b371b364b153b1b251b05161b0 box19921_14_gram31_run0_eq (box19921_14_gram31_run32_eq)

def box19921_14_gram31 : Tree 12 := .close 47 0xa243423143212130321042a621a4a263a25343a243b14231b4212130321042a643a221b5a263b253a25321306320321042a621b5b253a25364b160b1427163b0213061a463203210a1b7a1b521b5a5b372b371b364b153b1b251b05161b0
private theorem box19921_14_gram31_checked : box19921_14_gram31.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram31_run (by decide +kernel)

private def box19921_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram30_right.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321042a621a4a263a25343a243b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25343a2427121306320321042a621b572b3a263b253a253725360b121306320321021b561a4b25364b160b163b061b0213063203210a1b521b561a4a5b3a1b371b3b25364b153b1b05161b0))).map Grid.toRows)
private def box19921_14_gram32_run0 : Option (Grid 12) := box19921_14_gram32_run0Rows.map Grid.ofRows
private theorem box19921_14_gram32_run0_eq : (box19921_14_gram30_right.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321042a621a4a263a25343a243b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25343a2427121306320321042a621b572b3a263b253a253725360b121306320321021b561a4b25364b160b163b061b0213063203210a1b521b561a4a5b3a1b371b3b25364b153b1b05161b0)) = box19921_14_gram32_run0 := by decide +kernel

private def box19921_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram32_run0.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321042a621a4a263a25343a243b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25343a24271213063203210))).map Grid.toRows)
private def box19921_14_gram32_run32 : Option (Grid 12) := box19921_14_gram32_run32Rows.map Grid.ofRows
private theorem box19921_14_gram32_run32_eq : (box19921_14_gram32_run0.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321042a621a4a263a25343a243b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25343a24271213063203210)) = box19921_14_gram32_run32 := by decide +kernel

private def box19921_14_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram32_run32.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321042a621a4a263a25343a243b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4))).map Grid.toRows)
private def box19921_14_gram32_run64 : Option (Grid 12) := box19921_14_gram32_run64Rows.map Grid.ofRows
private theorem box19921_14_gram32_run64_eq : (box19921_14_gram32_run32.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321042a621a4a263a25343a243b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4)) = box19921_14_gram32_run64 := by decide +kernel

private def box19921_14_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram32_run64.bind (run row19921Orientation.signs 10 0xa24343a2423143212130321042a621a4a263a253))).map Grid.toRows)
private def box19921_14_gram32_run96 : Option (Grid 12) := box19921_14_gram32_run96Rows.map Grid.ofRows
private theorem box19921_14_gram32_run96_eq : (box19921_14_gram32_run64.bind (run row19921Orientation.signs 10 0xa24343a2423143212130321042a621a4a263a253)) = box19921_14_gram32_run96 := by decide +kernel

private theorem box19921_14_gram32_run : box19921_14_gram30_right.bind (run row19921Orientation.signs 106 0xa24343a2423143212130321042a621a4a263a25343a243b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25343a2427121306320321042a621b572b3a263b253a253725360b121306320321021b561a4b25364b160b163b061b0213063203210a1b521b561a4a5b3a1b371b3b25364b153b1b05161b0) = box19921_14_gram32_run96 :=
  run_from_eq row19921Orientation.signs 32 74 0xa24343a2423143212130321042a621a4a263a25343a243b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25343a2427121306320321042a621b572b3a263b253a253725360b121306320321021b561a4b25364b160b163b061b0213063203210a1b521b561a4a5b3a1b371b3b25364b153b1b05161b0 box19921_14_gram32_run0_eq (run_from_eq row19921Orientation.signs 32 42 0xa24343a2423143212130321042a621a4a263a25343a243b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25343a24271213063203210 box19921_14_gram32_run32_eq (run_from_eq row19921Orientation.signs 32 10 0xa24343a2423143212130321042a621a4a263a25343a243b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4 box19921_14_gram32_run64_eq (box19921_14_gram32_run96_eq)))

def box19921_14_gram32 : Tree 12 := .close 106 0xa24343a2423143212130321042a621a4a263a25343a243b14231b4212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a25343a2427121306320321042a621b572b3a263b253a253725360b121306320321021b561a4b25364b160b163b061b0213063203210a1b521b561a4a5b3a1b371b3b25364b153b1b05161b0
private theorem box19921_14_gram32_checked : box19921_14_gram32.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram32_run (by decide +kernel)

def box19921_14_gram30 : Tree 12 := .split 19 0x3210b4802130321021b561a480a38073605264b150b161b0a3b7a1b5a8b387b3a5b3b073b253 1 11 (101764291530658) box19921_14_gram31 box19921_14_gram32
private theorem box19921_14_gram30_checked : box19921_14_gram30.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram30_run box19921_14_gram30_left_eq box19921_14_gram30_right_eq box19921_14_gram31_checked box19921_14_gram32_checked

private def box19921_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram29_right.bind (run row19921Orientation.signs 15 0x43b1b4a143a1b42143212130321042a6a1b521b543a5a5b3a2b3b25353b1))).map Grid.toRows)
private def box19921_14_gram33_run0 : Option (Grid 12) := box19921_14_gram33_run0Rows.map Grid.ofRows
private theorem box19921_14_gram33_run0_eq : (box19921_14_gram29_right.bind (run row19921Orientation.signs 15 0x43b1b4a143a1b42143212130321042a6a1b521b543a5a5b3a2b3b25353b1)) = box19921_14_gram33_run0 := by decide +kernel

private theorem box19921_14_gram33_run : box19921_14_gram29_right.bind (run row19921Orientation.signs 15 0x43b1b4a143a1b42143212130321042a6a1b521b543a5a5b3a2b3b25353b1) = box19921_14_gram33_run0 :=
  box19921_14_gram33_run0_eq

def box19921_14_gram33 : Tree 12 := .close 15 0x43b1b4a143a1b42143212130321042a6a1b521b543a5a5b3a2b3b25353b1
private theorem box19921_14_gram33_checked : box19921_14_gram33.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram33_run (by decide +kernel)

def box19921_14_gram29 : Tree 12 := .split 17 0x64b161a464b161a464b1b48061a480a364b161b0a1b7a0b3605260b150b1b251b051 3 11 (-93187677485185) box19921_14_gram30 box19921_14_gram33
private theorem box19921_14_gram29_checked : box19921_14_gram29.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram29_run box19921_14_gram29_left_eq box19921_14_gram29_right_eq box19921_14_gram30_checked box19921_14_gram33_checked

def box19921_14_gram27 : Tree 12 := .split 21 0x61522130321021b561a4a8b3b0738073b2532130321064a8a8b7a3b7a1b521b587b3a5b370b3b073b253 1 11 (99061108965030) box19921_14_gram28 box19921_14_gram29
private theorem box19921_14_gram27_checked : box19921_14_gram27.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram27_run box19921_14_gram27_left_eq box19921_14_gram27_right_eq box19921_14_gram28_checked box19921_14_gram29_checked

def box19921_14_gram15 : Tree 12 := .split 6 0x42b1a05170b8a1b7b451b051 3 11 (-97803126840255) box19921_14_gram16 box19921_14_gram27
theorem box19921_14_gram15_checked : box19921_14_gram15.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram15_run box19921_14_gram15_left_eq box19921_14_gram15_right_eq box19921_14_gram16_checked box19921_14_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
