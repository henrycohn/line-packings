module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27921 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27921_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27921Pattern row27921Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27921_8_start : Option (Grid 12) := box27921_8_startRows.map Grid.ofRows
private theorem box27921_8_start_eq : (some (angleStart row27921Pattern row27921Cuts (208590549928640, 208959985835573))) = box27921_8_start := by decide +kernel

private def box27921_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_start.bind (run row27921Orientation.signs 7 0x5481b19885b38593b093b1526152))).map Grid.toRows)
private def box27921_8_gram0_run0 : Option (Grid 12) := box27921_8_gram0_run0Rows.map Grid.ofRows
private theorem box27921_8_gram0_run0_eq : (box27921_8_start.bind (run row27921Orientation.signs 7 0x5481b19885b38593b093b1526152)) = box27921_8_gram0_run0 := by decide +kernel

private theorem box27921_8_gram0_run : box27921_8_start.bind (run row27921Orientation.signs 7 0x5481b19885b38593b093b1526152) = box27921_8_gram0_run0 :=
  box27921_8_gram0_run0_eq

private def box27921_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_8_gram0_run0 0 0 1 11 (102549809926151) false).map Grid.toRows)
private def box27921_8_gram0_left : Option (Grid 12) := box27921_8_gram0_leftRows.map Grid.ofRows
private theorem box27921_8_gram0_left_eq : splitChild? row27921Orientation.signs box27921_8_gram0_run0 0 0 1 11 (102549809926151) false = box27921_8_gram0_left := by decide +kernel

private def box27921_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_8_gram0_run0 0 0 1 11 (102549809926151) true).map Grid.toRows)
private def box27921_8_gram0_right : Option (Grid 12) := box27921_8_gram0_rightRows.map Grid.ofRows
private theorem box27921_8_gram0_right_eq : splitChild? row27921Orientation.signs box27921_8_gram0_run0 0 0 1 11 (102549809926151) true = box27921_8_gram0_right := by decide +kernel

private def box27921_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram0_left.bind (run row27921Orientation.signs 4 0x502191b821b581b3))).map Grid.toRows)
private def box27921_8_gram1_run0 : Option (Grid 12) := box27921_8_gram1_run0Rows.map Grid.ofRows
private theorem box27921_8_gram1_run0_eq : (box27921_8_gram0_left.bind (run row27921Orientation.signs 4 0x502191b821b581b3)) = box27921_8_gram1_run0 := by decide +kernel

private theorem box27921_8_gram1_run : box27921_8_gram0_left.bind (run row27921Orientation.signs 4 0x502191b821b581b3) = box27921_8_gram1_run0 :=
  box27921_8_gram1_run0_eq

private def box27921_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_8_gram1_run0 0 0 1 11 (73449294034945) false).map Grid.toRows)
private def box27921_8_gram1_left : Option (Grid 12) := box27921_8_gram1_leftRows.map Grid.ofRows
private theorem box27921_8_gram1_left_eq : splitChild? row27921Orientation.signs box27921_8_gram1_run0 0 0 1 11 (73449294034945) false = box27921_8_gram1_left := by decide +kernel

private def box27921_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_8_gram1_run0 0 0 1 11 (73449294034945) true).map Grid.toRows)
private def box27921_8_gram1_right : Option (Grid 12) := box27921_8_gram1_rightRows.map Grid.ofRows
private theorem box27921_8_gram1_right_eq : splitChild? row27921Orientation.signs box27921_8_gram1_run0 0 0 1 11 (73449294034945) true = box27921_8_gram1_right := by decide +kernel

private def box27921_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram1_left.bind (run row27921Orientation.signs 13 0xb06260b1b051502161b021b0b21061a8a18481b3b251b051b031))).map Grid.toRows)
private def box27921_8_gram2_run0 : Option (Grid 12) := box27921_8_gram2_run0Rows.map Grid.ofRows
private theorem box27921_8_gram2_run0_eq : (box27921_8_gram1_left.bind (run row27921Orientation.signs 13 0xb06260b1b051502161b021b0b21061a8a18481b3b251b051b031)) = box27921_8_gram2_run0 := by decide +kernel

private theorem box27921_8_gram2_run : box27921_8_gram1_left.bind (run row27921Orientation.signs 13 0xb06260b1b051502161b021b0b21061a8a18481b3b251b051b031) = box27921_8_gram2_run0 :=
  box27921_8_gram2_run0_eq

def box27921_8_gram2 : Tree 12 := .close 13 0xb06260b1b051502161b021b0b21061a8a18481b3b251b051b031
private theorem box27921_8_gram2_checked : box27921_8_gram2.checkToFrom row27921Orientation.signs (fun _ => false) box27921_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27921_8_gram2_run (by decide +kernel)

private def box27921_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram1_right.bind (run row27921Orientation.signs 13 0x82b3321054b871b5b795a18485b381b3b25353b1b481b451b031))).map Grid.toRows)
private def box27921_8_gram3_run0 : Option (Grid 12) := box27921_8_gram3_run0Rows.map Grid.ofRows
private theorem box27921_8_gram3_run0_eq : (box27921_8_gram1_right.bind (run row27921Orientation.signs 13 0x82b3321054b871b5b795a18485b381b3b25353b1b481b451b031)) = box27921_8_gram3_run0 := by decide +kernel

private theorem box27921_8_gram3_run : box27921_8_gram1_right.bind (run row27921Orientation.signs 13 0x82b3321054b871b5b795a18485b381b3b25353b1b481b451b031) = box27921_8_gram3_run0 :=
  box27921_8_gram3_run0_eq

private def box27921_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_8_gram3_run0 0 0 1 11 (87999551980548) false).map Grid.toRows)
private def box27921_8_gram3_left : Option (Grid 12) := box27921_8_gram3_leftRows.map Grid.ofRows
private theorem box27921_8_gram3_left_eq : splitChild? row27921Orientation.signs box27921_8_gram3_run0 0 0 1 11 (87999551980548) false = box27921_8_gram3_left := by decide +kernel

private def box27921_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_8_gram3_run0 0 0 1 11 (87999551980548) true).map Grid.toRows)
private def box27921_8_gram3_right : Option (Grid 12) := box27921_8_gram3_rightRows.map Grid.ofRows
private theorem box27921_8_gram3_right_eq : splitChild? row27921Orientation.signs box27921_8_gram3_run0 0 0 1 11 (87999551980548) true = box27921_8_gram3_right := by decide +kernel

private def box27921_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram3_left.bind (run row27921Orientation.signs 6 0xb16261b021b0b21061a8b031))).map Grid.toRows)
private def box27921_8_gram4_run0 : Option (Grid 12) := box27921_8_gram4_run0Rows.map Grid.ofRows
private theorem box27921_8_gram4_run0_eq : (box27921_8_gram3_left.bind (run row27921Orientation.signs 6 0xb16261b021b0b21061a8b031)) = box27921_8_gram4_run0 := by decide +kernel

private theorem box27921_8_gram4_run : box27921_8_gram3_left.bind (run row27921Orientation.signs 6 0xb16261b021b0b21061a8b031) = box27921_8_gram4_run0 :=
  box27921_8_gram4_run0_eq

def box27921_8_gram4 : Tree 12 := .close 6 0xb16261b021b0b21061a8b031
private theorem box27921_8_gram4_checked : box27921_8_gram4.checkToFrom row27921Orientation.signs (fun _ => false) box27921_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27921_8_gram4_run (by decide +kernel)

private def box27921_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram3_right.bind (run row27921Orientation.signs 32 0x321021b661b4b25332b121b0321064a861a85287b2a682a6ba84a891ba81b481a281827161b021b0b2a67195ba84a18495b385b391b381b384b153b1b481a281b451b03121b0))).map Grid.toRows)
private def box27921_8_gram5_run0 : Option (Grid 12) := box27921_8_gram5_run0Rows.map Grid.ofRows
private theorem box27921_8_gram5_run0_eq : (box27921_8_gram3_right.bind (run row27921Orientation.signs 32 0x321021b661b4b25332b121b0321064a861a85287b2a682a6ba84a891ba81b481a281827161b021b0b2a67195ba84a18495b385b391b381b384b153b1b481a281b451b03121b0)) = box27921_8_gram5_run0 := by decide +kernel

private def box27921_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram5_run0.bind (run row27921Orientation.signs 3 0x321021b661b4))).map Grid.toRows)
private def box27921_8_gram5_run32 : Option (Grid 12) := box27921_8_gram5_run32Rows.map Grid.ofRows
private theorem box27921_8_gram5_run32_eq : (box27921_8_gram5_run0.bind (run row27921Orientation.signs 3 0x321021b661b4)) = box27921_8_gram5_run32 := by decide +kernel

private theorem box27921_8_gram5_run : box27921_8_gram3_right.bind (run row27921Orientation.signs 35 0x321021b661b4b25332b121b0321064a861a85287b2a682a6ba84a891ba81b481a281827161b021b0b2a67195ba84a18495b385b391b381b384b153b1b481a281b451b03121b0) = box27921_8_gram5_run32 :=
  run_from_eq row27921Orientation.signs 32 3 0x321021b661b4b25332b121b0321064a861a85287b2a682a6ba84a891ba81b481a281827161b021b0b2a67195ba84a18495b385b391b381b384b153b1b481a281b451b03121b0 box27921_8_gram5_run0_eq (box27921_8_gram5_run32_eq)

def box27921_8_gram5 : Tree 12 := .close 35 0x321021b661b4b25332b121b0321064a861a85287b2a682a6ba84a891ba81b481a281827161b021b0b2a67195ba84a18495b385b391b381b384b153b1b481a281b451b03121b0
private theorem box27921_8_gram5_checked : box27921_8_gram5.checkToFrom row27921Orientation.signs (fun _ => false) box27921_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27921_8_gram5_run (by decide +kernel)

def box27921_8_gram3 : Tree 12 := .split 13 0x82b3321054b871b5b795a18485b381b3b25353b1b481b451b031 1 11 (87999551980548) box27921_8_gram4 box27921_8_gram5
private theorem box27921_8_gram3_checked : box27921_8_gram3.checkToFrom row27921Orientation.signs (fun _ => false) box27921_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27921_8_gram3_run box27921_8_gram3_left_eq box27921_8_gram3_right_eq box27921_8_gram4_checked box27921_8_gram5_checked

def box27921_8_gram1 : Tree 12 := .split 4 0x502191b821b581b3 1 11 (73449294034945) box27921_8_gram2 box27921_8_gram3
private theorem box27921_8_gram1_checked : box27921_8_gram1.checkToFrom row27921Orientation.signs (fun _ => false) box27921_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27921_8_gram1_run box27921_8_gram1_left_eq box27921_8_gram1_right_eq box27921_8_gram2_checked box27921_8_gram3_checked

private def box27921_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram0_right.bind (run row27921Orientation.signs 32 0x73b843b871b5a395b475b184a184a574715495b384b143b1a7915091b7815471b741534197b871b5b475917581b4a194a784b1847154b781547171b5b4759475715495b3b7815471b741534197b894b843b871b571b4b781b45171b4b184a18484b143b1b781b4815471b451b74171b4b184b04384b1b781b45181b471b4b184b451b184b781b45171b4b184b4513210b184b451b184b45154b843b871b5b18491b3b781b481b451))).map Grid.toRows)
private def box27921_8_gram6_run0 : Option (Grid 12) := box27921_8_gram6_run0Rows.map Grid.ofRows
private theorem box27921_8_gram6_run0_eq : (box27921_8_gram0_right.bind (run row27921Orientation.signs 32 0x73b843b871b5a395b475b184a184a574715495b384b143b1a7915091b7815471b741534197b871b5b475917581b4a194a784b1847154b781547171b5b4759475715495b3b7815471b741534197b894b843b871b571b4b781b45171b4b184a18484b143b1b781b4815471b451b74171b4b184b04384b1b781b45181b471b4b184b451b184b781b45171b4b184b4513210b184b451b184b45154b843b871b5b18491b3b781b481b451)) = box27921_8_gram6_run0 := by decide +kernel

private def box27921_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram6_run0.bind (run row27921Orientation.signs 32 0x73b843b871b5a395b475b184a184a574715495b384b143b1a7915091b7815471b741534197b871b5b475917581b4a194a784b1847154b781547171b5b4759475715495b3b7815471b741534197b894b843b871b571b4b781b45171b4b184a18484b143b1b781b481))).map Grid.toRows)
private def box27921_8_gram6_run32 : Option (Grid 12) := box27921_8_gram6_run32Rows.map Grid.ofRows
private theorem box27921_8_gram6_run32_eq : (box27921_8_gram6_run0.bind (run row27921Orientation.signs 32 0x73b843b871b5a395b475b184a184a574715495b384b143b1a7915091b7815471b741534197b871b5b475917581b4a194a784b1847154b781547171b5b4759475715495b3b7815471b741534197b894b843b871b571b4b781b45171b4b184a18484b143b1b781b481)) = box27921_8_gram6_run32 := by decide +kernel

private def box27921_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram6_run32.bind (run row27921Orientation.signs 20 0x73b843b871b5a395b475b184a184a574715495b384b143b1a7915091b7815471b741534197b871b5))).map Grid.toRows)
private def box27921_8_gram6_run64 : Option (Grid 12) := box27921_8_gram6_run64Rows.map Grid.ofRows
private theorem box27921_8_gram6_run64_eq : (box27921_8_gram6_run32.bind (run row27921Orientation.signs 20 0x73b843b871b5a395b475b184a184a574715495b384b143b1a7915091b7815471b741534197b871b5)) = box27921_8_gram6_run64 := by decide +kernel

private theorem box27921_8_gram6_run : box27921_8_gram0_right.bind (run row27921Orientation.signs 84 0x73b843b871b5a395b475b184a184a574715495b384b143b1a7915091b7815471b741534197b871b5b475917581b4a194a784b1847154b781547171b5b4759475715495b3b7815471b741534197b894b843b871b571b4b781b45171b4b184a18484b143b1b781b4815471b451b74171b4b184b04384b1b781b45181b471b4b184b451b184b781b45171b4b184b4513210b184b451b184b45154b843b871b5b18491b3b781b481b451) = box27921_8_gram6_run64 :=
  run_from_eq row27921Orientation.signs 32 52 0x73b843b871b5a395b475b184a184a574715495b384b143b1a7915091b7815471b741534197b871b5b475917581b4a194a784b1847154b781547171b5b4759475715495b3b7815471b741534197b894b843b871b571b4b781b45171b4b184a18484b143b1b781b4815471b451b74171b4b184b04384b1b781b45181b471b4b184b451b184b781b45171b4b184b4513210b184b451b184b45154b843b871b5b18491b3b781b481b451 box27921_8_gram6_run0_eq (run_from_eq row27921Orientation.signs 32 20 0x73b843b871b5a395b475b184a184a574715495b384b143b1a7915091b7815471b741534197b871b5b475917581b4a194a784b1847154b781547171b5b4759475715495b3b7815471b741534197b894b843b871b571b4b781b45171b4b184a18484b143b1b781b481 box27921_8_gram6_run32_eq (box27921_8_gram6_run64_eq))

private def box27921_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_8_gram6_run64 0 0 1 11 (117325783383508) false).map Grid.toRows)
private def box27921_8_gram6_left : Option (Grid 12) := box27921_8_gram6_leftRows.map Grid.ofRows
private theorem box27921_8_gram6_left_eq : splitChild? row27921Orientation.signs box27921_8_gram6_run64 0 0 1 11 (117325783383508) false = box27921_8_gram6_left := by decide +kernel

private def box27921_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_8_gram6_run64 0 0 1 11 (117325783383508) true).map Grid.toRows)
private def box27921_8_gram6_right : Option (Grid 12) := box27921_8_gram6_rightRows.map Grid.ofRows
private theorem box27921_8_gram6_right_eq : splitChild? row27921Orientation.signs box27921_8_gram6_run64 0 0 1 11 (117325783383508) true = box27921_8_gram6_right := by decide +kernel

private def box27921_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram6_left.bind (run row27921Orientation.signs 32 0xb0a4a053a072ba62a7917091a281b2718271b741403121b0a8b997b843b8b2a682a671b571b4ba84a784a18491b381b3a25384b143b1ba81b781b481b451b7415341b0313250))).map Grid.toRows)
private def box27921_8_gram7_run0 : Option (Grid 12) := box27921_8_gram7_run0Rows.map Grid.ofRows
private theorem box27921_8_gram7_run0_eq : (box27921_8_gram6_left.bind (run row27921Orientation.signs 32 0xb0a4a053a072ba62a7917091a281b2718271b741403121b0a8b997b843b8b2a682a671b571b4ba84a784a18491b381b3a25384b143b1ba81b781b481b451b7415341b0313250)) = box27921_8_gram7_run0 := by decide +kernel

private def box27921_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram7_run0.bind (run row27921Orientation.signs 3 0xb0a4a053a072))).map Grid.toRows)
private def box27921_8_gram7_run32 : Option (Grid 12) := box27921_8_gram7_run32Rows.map Grid.ofRows
private theorem box27921_8_gram7_run32_eq : (box27921_8_gram7_run0.bind (run row27921Orientation.signs 3 0xb0a4a053a072)) = box27921_8_gram7_run32 := by decide +kernel

private theorem box27921_8_gram7_run : box27921_8_gram6_left.bind (run row27921Orientation.signs 35 0xb0a4a053a072ba62a7917091a281b2718271b741403121b0a8b997b843b8b2a682a671b571b4ba84a784a18491b381b3a25384b143b1ba81b781b481b451b7415341b0313250) = box27921_8_gram7_run32 :=
  run_from_eq row27921Orientation.signs 32 3 0xb0a4a053a072ba62a7917091a281b2718271b741403121b0a8b997b843b8b2a682a671b571b4ba84a784a18491b381b3a25384b143b1ba81b781b481b451b7415341b0313250 box27921_8_gram7_run0_eq (box27921_8_gram7_run32_eq)

def box27921_8_gram7 : Tree 12 := .close 35 0xb0a4a053a072ba62a7917091a281b2718271b741403121b0a8b997b843b8b2a682a671b571b4ba84a784a18491b381b3a25384b143b1ba81b781b481b451b7415341b0313250
private theorem box27921_8_gram7_checked : box27921_8_gram7.checkToFrom row27921Orientation.signs (fun _ => false) box27921_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27921_8_gram7_run (by decide +kernel)

private def box27921_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_8_gram6_right.bind (run row27921Orientation.signs 3 0x704343b1b451))).map Grid.toRows)
private def box27921_8_gram8_run0 : Option (Grid 12) := box27921_8_gram8_run0Rows.map Grid.ofRows
private theorem box27921_8_gram8_run0_eq : (box27921_8_gram6_right.bind (run row27921Orientation.signs 3 0x704343b1b451)) = box27921_8_gram8_run0 := by decide +kernel

private theorem box27921_8_gram8_run : box27921_8_gram6_right.bind (run row27921Orientation.signs 3 0x704343b1b451) = box27921_8_gram8_run0 :=
  box27921_8_gram8_run0_eq

def box27921_8_gram8 : Tree 12 := .close 3 0x704343b1b451
private theorem box27921_8_gram8_checked : box27921_8_gram8.checkToFrom row27921Orientation.signs (fun _ => false) box27921_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27921_8_gram8_run (by decide +kernel)

def box27921_8_gram6 : Tree 12 := .split 84 0x73b843b871b5a395b475b184a184a574715495b384b143b1a7915091b7815471b741534197b871b5b475917581b4a194a784b1847154b781547171b5b4759475715495b3b7815471b741534197b894b843b871b571b4b781b45171b4b184a18484b143b1b781b4815471b451b74171b4b184b04384b1b781b45181b471b4b184b451b184b781b45171b4b184b4513210b184b451b184b45154b843b871b5b18491b3b781b481b451 1 11 (117325783383508) box27921_8_gram7 box27921_8_gram8
private theorem box27921_8_gram6_checked : box27921_8_gram6.checkToFrom row27921Orientation.signs (fun _ => false) box27921_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27921_8_gram6_run box27921_8_gram6_left_eq box27921_8_gram6_right_eq box27921_8_gram7_checked box27921_8_gram8_checked

def box27921_8_gram0 : Tree 12 := .split 7 0x5481b19885b38593b093b1526152 1 11 (102549809926151) box27921_8_gram1 box27921_8_gram6
private theorem box27921_8_gram0_checked : box27921_8_gram0.checkToFrom row27921Orientation.signs (fun _ => false) box27921_8_start = true :=
  Tree.checkToFrom_split_eq box27921_8_gram0_run box27921_8_gram0_left_eq box27921_8_gram0_right_eq box27921_8_gram1_checked box27921_8_gram6_checked

def box27921_8 : CoherenceTree 12 := .box box27921_8_gram0

theorem box27921_8_checked : box27921_8.withAngles row27921Pattern row27921Orientation.signs row27921Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27921Pattern) (s := row27921Orientation.signs) (cuts := row27921Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27921_8_gram0)
    box27921_8_start_eq box27921_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
