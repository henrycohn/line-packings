module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27921 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27921_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27921Pattern row27921Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27921_7_start : Option (Grid 12) := box27921_7_startRows.map Grid.ofRows
private theorem box27921_7_start_eq : (some (angleStart row27921Pattern row27921Cuts (208221114021707, 208590549928640))) = box27921_7_start := by decide +kernel

private def box27921_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_start.bind (run row27921Orientation.signs 11 0x64a86481502163b861a8b198a1848593b093b1526152))).map Grid.toRows)
private def box27921_7_gram0_run0 : Option (Grid 12) := box27921_7_gram0_run0Rows.map Grid.ofRows
private theorem box27921_7_gram0_run0_eq : (box27921_7_start.bind (run row27921Orientation.signs 11 0x64a86481502163b861a8b198a1848593b093b1526152)) = box27921_7_gram0_run0 := by decide +kernel

private theorem box27921_7_gram0_run : box27921_7_start.bind (run row27921Orientation.signs 11 0x64a86481502163b861a8b198a1848593b093b1526152) = box27921_7_gram0_run0 :=
  box27921_7_gram0_run0_eq

private def box27921_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_7_gram0_run0 0 0 1 11 (102034820823685) false).map Grid.toRows)
private def box27921_7_gram0_left : Option (Grid 12) := box27921_7_gram0_leftRows.map Grid.ofRows
private theorem box27921_7_gram0_left_eq : splitChild? row27921Orientation.signs box27921_7_gram0_run0 0 0 1 11 (102034820823685) false = box27921_7_gram0_left := by decide +kernel

private def box27921_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_7_gram0_run0 0 0 1 11 (102034820823685) true).map Grid.toRows)
private def box27921_7_gram0_right : Option (Grid 12) := box27921_7_gram0_rightRows.map Grid.ofRows
private theorem box27921_7_gram0_right_eq : splitChild? row27921Orientation.signs box27921_7_gram0_run0 0 0 1 11 (102034820823685) true = box27921_7_gram0_right := by decide +kernel

private def box27921_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram0_left.bind (run row27921Orientation.signs 4 0x502191b821b581b3))).map Grid.toRows)
private def box27921_7_gram1_run0 : Option (Grid 12) := box27921_7_gram1_run0Rows.map Grid.ofRows
private theorem box27921_7_gram1_run0_eq : (box27921_7_gram0_left.bind (run row27921Orientation.signs 4 0x502191b821b581b3)) = box27921_7_gram1_run0 := by decide +kernel

private theorem box27921_7_gram1_run : box27921_7_gram0_left.bind (run row27921Orientation.signs 4 0x502191b821b581b3) = box27921_7_gram1_run0 :=
  box27921_7_gram1_run0_eq

private def box27921_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_7_gram1_run0 0 0 1 11 (71981625868646) false).map Grid.toRows)
private def box27921_7_gram1_left : Option (Grid 12) := box27921_7_gram1_leftRows.map Grid.ofRows
private theorem box27921_7_gram1_left_eq : splitChild? row27921Orientation.signs box27921_7_gram1_run0 0 0 1 11 (71981625868646) false = box27921_7_gram1_left := by decide +kernel

private def box27921_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_7_gram1_run0 0 0 1 11 (71981625868646) true).map Grid.toRows)
private def box27921_7_gram1_right : Option (Grid 12) := box27921_7_gram1_rightRows.map Grid.ofRows
private theorem box27921_7_gram1_right_eq : splitChild? row27921Orientation.signs box27921_7_gram1_run0 0 0 1 11 (71981625868646) true = box27921_7_gram1_right := by decide +kernel

private def box27921_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram1_left.bind (run row27921Orientation.signs 10 0xb26161b021b0b21061a8a18481b3b251b051b031))).map Grid.toRows)
private def box27921_7_gram2_run0 : Option (Grid 12) := box27921_7_gram2_run0Rows.map Grid.ofRows
private theorem box27921_7_gram2_run0_eq : (box27921_7_gram1_left.bind (run row27921Orientation.signs 10 0xb26161b021b0b21061a8a18481b3b251b051b031)) = box27921_7_gram2_run0 := by decide +kernel

private theorem box27921_7_gram2_run : box27921_7_gram1_left.bind (run row27921Orientation.signs 10 0xb26161b021b0b21061a8a18481b3b251b051b031) = box27921_7_gram2_run0 :=
  box27921_7_gram2_run0_eq

def box27921_7_gram2 : Tree 12 := .close 10 0xb26161b021b0b21061a8a18481b3b251b051b031
private theorem box27921_7_gram2_checked : box27921_7_gram2.checkToFrom row27921Orientation.signs (fun _ => false) box27921_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27921_7_gram2_run (by decide +kernel)

private def box27921_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram1_right.bind (run row27921Orientation.signs 32 0x32b1b2a6a28182a682b332b1a2813210b2a682b332b1a28121b03210b2a682a682b332b1a28121b03210b2a682a6a28182b332b121b03210b2a6a28121b0b2a682a6a28121b0b2a682a660b482b3ba81b481a2814081321061a8a18454b382b3819343b1a3918091b45121b0321054b843b885b391b380b3b25353b1b481b451b031))).map Grid.toRows)
private def box27921_7_gram3_run0 : Option (Grid 12) := box27921_7_gram3_run0Rows.map Grid.ofRows
private theorem box27921_7_gram3_run0_eq : (box27921_7_gram1_right.bind (run row27921Orientation.signs 32 0x32b1b2a6a28182a682b332b1a2813210b2a682b332b1a28121b03210b2a682a682b332b1a28121b03210b2a682a6a28182b332b121b03210b2a6a28121b0b2a682a6a28121b0b2a682a660b482b3ba81b481a2814081321061a8a18454b382b3819343b1a3918091b45121b0321054b843b885b391b380b3b25353b1b481b451b031)) = box27921_7_gram3_run0 := by decide +kernel

private def box27921_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram3_run0.bind (run row27921Orientation.signs 32 0x32b1b2a6a28182a682b332b1a2813210b2a682b332b1a28121b03210b2a682a682b332b1a28121b03210b2a682a6a28182b332b121b03210b2a6a28121b0b2a682a6))).map Grid.toRows)
private def box27921_7_gram3_run32 : Option (Grid 12) := box27921_7_gram3_run32Rows.map Grid.ofRows
private theorem box27921_7_gram3_run32_eq : (box27921_7_gram3_run0.bind (run row27921Orientation.signs 32 0x32b1b2a6a28182a682b332b1a2813210b2a682b332b1a28121b03210b2a682a682b332b1a28121b03210b2a682a6a28182b332b121b03210b2a6a28121b0b2a682a6)) = box27921_7_gram3_run32 := by decide +kernel

private def box27921_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram3_run32.bind (run row27921Orientation.signs 1 0x32b1))).map Grid.toRows)
private def box27921_7_gram3_run64 : Option (Grid 12) := box27921_7_gram3_run64Rows.map Grid.ofRows
private theorem box27921_7_gram3_run64_eq : (box27921_7_gram3_run32.bind (run row27921Orientation.signs 1 0x32b1)) = box27921_7_gram3_run64 := by decide +kernel

private theorem box27921_7_gram3_run : box27921_7_gram1_right.bind (run row27921Orientation.signs 65 0x32b1b2a6a28182a682b332b1a2813210b2a682b332b1a28121b03210b2a682a682b332b1a28121b03210b2a682a6a28182b332b121b03210b2a6a28121b0b2a682a6a28121b0b2a682a660b482b3ba81b481a2814081321061a8a18454b382b3819343b1a3918091b45121b0321054b843b885b391b380b3b25353b1b481b451b031) = box27921_7_gram3_run64 :=
  run_from_eq row27921Orientation.signs 32 33 0x32b1b2a6a28182a682b332b1a2813210b2a682b332b1a28121b03210b2a682a682b332b1a28121b03210b2a682a6a28182b332b121b03210b2a6a28121b0b2a682a6a28121b0b2a682a660b482b3ba81b481a2814081321061a8a18454b382b3819343b1a3918091b45121b0321054b843b885b391b380b3b25353b1b481b451b031 box27921_7_gram3_run0_eq (run_from_eq row27921Orientation.signs 32 1 0x32b1b2a6a28182a682b332b1a2813210b2a682b332b1a28121b03210b2a682a682b332b1a28121b03210b2a682a6a28182b332b121b03210b2a6a28121b0b2a682a6 box27921_7_gram3_run32_eq (box27921_7_gram3_run64_eq))

private def box27921_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_7_gram3_run64 0 0 1 11 (87008223346165) false).map Grid.toRows)
private def box27921_7_gram3_left : Option (Grid 12) := box27921_7_gram3_leftRows.map Grid.ofRows
private theorem box27921_7_gram3_left_eq : splitChild? row27921Orientation.signs box27921_7_gram3_run64 0 0 1 11 (87008223346165) false = box27921_7_gram3_left := by decide +kernel

private def box27921_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_7_gram3_run64 0 0 1 11 (87008223346165) true).map Grid.toRows)
private def box27921_7_gram3_right : Option (Grid 12) := box27921_7_gram3_rightRows.map Grid.ofRows
private theorem box27921_7_gram3_right_eq : splitChild? row27921Orientation.signs box27921_7_gram3_run64 0 0 1 11 (87008223346165) true = box27921_7_gram3_right := by decide +kernel

private def box27921_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram3_left.bind (run row27921Orientation.signs 9 0x521021b661b363b150b1b231b03161b06320))).map Grid.toRows)
private def box27921_7_gram4_run0 : Option (Grid 12) := box27921_7_gram4_run0Rows.map Grid.ofRows
private theorem box27921_7_gram4_run0_eq : (box27921_7_gram3_left.bind (run row27921Orientation.signs 9 0x521021b661b363b150b1b231b03161b06320)) = box27921_7_gram4_run0 := by decide +kernel

private theorem box27921_7_gram4_run : box27921_7_gram3_left.bind (run row27921Orientation.signs 9 0x521021b661b363b150b1b231b03161b06320) = box27921_7_gram4_run0 :=
  box27921_7_gram4_run0_eq

def box27921_7_gram4 : Tree 12 := .close 9 0x521021b661b363b150b1b231b03161b06320
private theorem box27921_7_gram4_checked : box27921_7_gram4.checkToFrom row27921Orientation.signs (fun _ => false) box27921_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27921_7_gram4_run (by decide +kernel)

private def box27921_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram3_right.bind (run row27921Orientation.signs 32 0xa532a590a5403210a3b9a2b621b661b4ba84a574b253a06254b132b140b1a891a791a091b481a2818271903161b021b0321064a85287a0b6b2a682a671b5b79560b4ba84a18495b385b391b381b384b153b150b140b1a281b451b03121b0))).map Grid.toRows)
private def box27921_7_gram5_run0 : Option (Grid 12) := box27921_7_gram5_run0Rows.map Grid.ofRows
private theorem box27921_7_gram5_run0_eq : (box27921_7_gram3_right.bind (run row27921Orientation.signs 32 0xa532a590a5403210a3b9a2b621b661b4ba84a574b253a06254b132b140b1a891a791a091b481a2818271903161b021b0321064a85287a0b6b2a682a671b5b79560b4ba84a18495b385b391b381b384b153b150b140b1a281b451b03121b0)) = box27921_7_gram5_run0 := by decide +kernel

private def box27921_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram5_run0.bind (run row27921Orientation.signs 15 0xa532a590a5403210a3b9a2b621b661b4ba84a574b253a06254b132b140b1))).map Grid.toRows)
private def box27921_7_gram5_run32 : Option (Grid 12) := box27921_7_gram5_run32Rows.map Grid.ofRows
private theorem box27921_7_gram5_run32_eq : (box27921_7_gram5_run0.bind (run row27921Orientation.signs 15 0xa532a590a5403210a3b9a2b621b661b4ba84a574b253a06254b132b140b1)) = box27921_7_gram5_run32 := by decide +kernel

private theorem box27921_7_gram5_run : box27921_7_gram3_right.bind (run row27921Orientation.signs 47 0xa532a590a5403210a3b9a2b621b661b4ba84a574b253a06254b132b140b1a891a791a091b481a2818271903161b021b0321064a85287a0b6b2a682a671b5b79560b4ba84a18495b385b391b381b384b153b150b140b1a281b451b03121b0) = box27921_7_gram5_run32 :=
  run_from_eq row27921Orientation.signs 32 15 0xa532a590a5403210a3b9a2b621b661b4ba84a574b253a06254b132b140b1a891a791a091b481a2818271903161b021b0321064a85287a0b6b2a682a671b5b79560b4ba84a18495b385b391b381b384b153b150b140b1a281b451b03121b0 box27921_7_gram5_run0_eq (box27921_7_gram5_run32_eq)

def box27921_7_gram5 : Tree 12 := .close 47 0xa532a590a5403210a3b9a2b621b661b4ba84a574b253a06254b132b140b1a891a791a091b481a2818271903161b021b0321064a85287a0b6b2a682a671b5b79560b4ba84a18495b385b391b381b384b153b150b140b1a281b451b03121b0
private theorem box27921_7_gram5_checked : box27921_7_gram5.checkToFrom row27921Orientation.signs (fun _ => false) box27921_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27921_7_gram5_run (by decide +kernel)

def box27921_7_gram3 : Tree 12 := .split 65 0x32b1b2a6a28182a682b332b1a2813210b2a682b332b1a28121b03210b2a682a682b332b1a28121b03210b2a682a6a28182b332b121b03210b2a6a28121b0b2a682a6a28121b0b2a682a660b482b3ba81b481a2814081321061a8a18454b382b3819343b1a3918091b45121b0321054b843b885b391b380b3b25353b1b481b451b031 1 11 (87008223346165) box27921_7_gram4 box27921_7_gram5
private theorem box27921_7_gram3_checked : box27921_7_gram3.checkToFrom row27921Orientation.signs (fun _ => false) box27921_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27921_7_gram3_run box27921_7_gram3_left_eq box27921_7_gram3_right_eq box27921_7_gram4_checked box27921_7_gram5_checked

def box27921_7_gram1 : Tree 12 := .split 4 0x502191b821b581b3 1 11 (71981625868646) box27921_7_gram2 box27921_7_gram3
private theorem box27921_7_gram1_checked : box27921_7_gram1.checkToFrom row27921Orientation.signs (fun _ => false) box27921_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27921_7_gram1_run box27921_7_gram1_left_eq box27921_7_gram1_right_eq box27921_7_gram2_checked box27921_7_gram3_checked

private def box27921_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram0_right.bind (run row27921Orientation.signs 32 0xa3b997b843b871b5b78581b471b485b3b04343b15091ba81b781b4815471b451534143b871b581b471b4ba84b184a57495b343b1b781a781b4815471b451534171b581b471b4b18443b1b781b481b45181b471b4b184b781b481b45181b471b4b184b451b184b451b184b4513210a3b843b8ba84b184b451547171b591b3b781b481))).map Grid.toRows)
private def box27921_7_gram6_run0 : Option (Grid 12) := box27921_7_gram6_run0Rows.map Grid.ofRows
private theorem box27921_7_gram6_run0_eq : (box27921_7_gram0_right.bind (run row27921Orientation.signs 32 0xa3b997b843b871b5b78581b471b485b3b04343b15091ba81b781b4815471b451534143b871b581b471b4ba84b184a57495b343b1b781a781b4815471b451534171b581b471b4b18443b1b781b481b45181b471b4b184b781b481b45181b471b4b184b451b184b451b184b4513210a3b843b8ba84b184b451547171b591b3b781b481)) = box27921_7_gram6_run0 := by decide +kernel

private def box27921_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram6_run0.bind (run row27921Orientation.signs 32 0xa3b997b843b871b5b78581b471b485b3b04343b15091ba81b781b4815471b451534143b871b581b471b4ba84b184a57495b343b1b781a781b4815471b451534171b5))).map Grid.toRows)
private def box27921_7_gram6_run32 : Option (Grid 12) := box27921_7_gram6_run32Rows.map Grid.ofRows
private theorem box27921_7_gram6_run32_eq : (box27921_7_gram6_run0.bind (run row27921Orientation.signs 32 0xa3b997b843b871b5b78581b471b485b3b04343b15091ba81b781b4815471b451534143b871b581b471b4ba84b184a57495b343b1b781a781b4815471b451534171b5)) = box27921_7_gram6_run32 := by decide +kernel

private def box27921_7_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram6_run32.bind (run row27921Orientation.signs 1 0xa3b9))).map Grid.toRows)
private def box27921_7_gram6_run64 : Option (Grid 12) := box27921_7_gram6_run64Rows.map Grid.ofRows
private theorem box27921_7_gram6_run64_eq : (box27921_7_gram6_run32.bind (run row27921Orientation.signs 1 0xa3b9)) = box27921_7_gram6_run64 := by decide +kernel

private theorem box27921_7_gram6_run : box27921_7_gram0_right.bind (run row27921Orientation.signs 65 0xa3b997b843b871b5b78581b471b485b3b04343b15091ba81b781b4815471b451534143b871b581b471b4ba84b184a57495b343b1b781a781b4815471b451534171b581b471b4b18443b1b781b481b45181b471b4b184b781b481b45181b471b4b184b451b184b451b184b4513210a3b843b8ba84b184b451547171b591b3b781b481) = box27921_7_gram6_run64 :=
  run_from_eq row27921Orientation.signs 32 33 0xa3b997b843b871b5b78581b471b485b3b04343b15091ba81b781b4815471b451534143b871b581b471b4ba84b184a57495b343b1b781a781b4815471b451534171b581b471b4b18443b1b781b481b45181b471b4b184b781b481b45181b471b4b184b451b184b451b184b4513210a3b843b8ba84b184b451547171b591b3b781b481 box27921_7_gram6_run0_eq (run_from_eq row27921Orientation.signs 32 1 0xa3b997b843b871b5b78581b471b485b3b04343b15091ba81b781b4815471b451534143b871b581b471b4ba84b184a57495b343b1b781a781b4815471b451534171b5 box27921_7_gram6_run32_eq (box27921_7_gram6_run64_eq))

private def box27921_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_7_gram6_run64 0 0 1 11 (120446549625395) false).map Grid.toRows)
private def box27921_7_gram6_left : Option (Grid 12) := box27921_7_gram6_leftRows.map Grid.ofRows
private theorem box27921_7_gram6_left_eq : splitChild? row27921Orientation.signs box27921_7_gram6_run64 0 0 1 11 (120446549625395) false = box27921_7_gram6_left := by decide +kernel

private def box27921_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_7_gram6_run64 0 0 1 11 (120446549625395) true).map Grid.toRows)
private def box27921_7_gram6_right : Option (Grid 12) := box27921_7_gram6_rightRows.map Grid.ofRows
private theorem box27921_7_gram6_right_eq : splitChild? row27921Orientation.signs box27921_7_gram6_run64 0 0 1 11 (120446549625395) true = box27921_7_gram6_right := by decide +kernel

private def box27921_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram6_left.bind (run row27921Orientation.signs 32 0xb062b052605250b1b25121b05287b2a682a686b460b4ba84b06485b365b3a891ba81b481a28182715341403121b063406310a8b943b864a861a8b2a6917586b471b460b4ba84a18495b381b3a25384b143b1ba81b781b4815471b4515341b03140313250))).map Grid.toRows)
private def box27921_7_gram7_run0 : Option (Grid 12) := box27921_7_gram7_run0Rows.map Grid.ofRows
private theorem box27921_7_gram7_run0_eq : (box27921_7_gram6_left.bind (run row27921Orientation.signs 32 0xb062b052605250b1b25121b05287b2a682a686b460b4ba84b06485b365b3a891ba81b481a28182715341403121b063406310a8b943b864a861a8b2a6917586b471b460b4ba84a18495b381b3a25384b143b1ba81b781b4815471b4515341b03140313250)) = box27921_7_gram7_run0 := by decide +kernel

private def box27921_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram7_run0.bind (run row27921Orientation.signs 18 0xb062b052605250b1b25121b05287b2a682a686b460b4ba84b06485b365b3a891ba81b481))).map Grid.toRows)
private def box27921_7_gram7_run32 : Option (Grid 12) := box27921_7_gram7_run32Rows.map Grid.ofRows
private theorem box27921_7_gram7_run32_eq : (box27921_7_gram7_run0.bind (run row27921Orientation.signs 18 0xb062b052605250b1b25121b05287b2a682a686b460b4ba84b06485b365b3a891ba81b481)) = box27921_7_gram7_run32 := by decide +kernel

private theorem box27921_7_gram7_run : box27921_7_gram6_left.bind (run row27921Orientation.signs 50 0xb062b052605250b1b25121b05287b2a682a686b460b4ba84b06485b365b3a891ba81b481a28182715341403121b063406310a8b943b864a861a8b2a6917586b471b460b4ba84a18495b381b3a25384b143b1ba81b781b4815471b4515341b03140313250) = box27921_7_gram7_run32 :=
  run_from_eq row27921Orientation.signs 32 18 0xb062b052605250b1b25121b05287b2a682a686b460b4ba84b06485b365b3a891ba81b481a28182715341403121b063406310a8b943b864a861a8b2a6917586b471b460b4ba84a18495b381b3a25384b143b1ba81b781b4815471b4515341b03140313250 box27921_7_gram7_run0_eq (box27921_7_gram7_run32_eq)

def box27921_7_gram7 : Tree 12 := .close 50 0xb062b052605250b1b25121b05287b2a682a686b460b4ba84b06485b365b3a891ba81b481a28182715341403121b063406310a8b943b864a861a8b2a6917586b471b460b4ba84a18495b381b3a25384b143b1ba81b781b4815471b4515341b03140313250
private theorem box27921_7_gram7_checked : box27921_7_gram7.checkToFrom row27921Orientation.signs (fun _ => false) box27921_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27921_7_gram7_run (by decide +kernel)

private def box27921_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_7_gram6_right.bind (run row27921Orientation.signs 3 0xb48343b1b451))).map Grid.toRows)
private def box27921_7_gram8_run0 : Option (Grid 12) := box27921_7_gram8_run0Rows.map Grid.ofRows
private theorem box27921_7_gram8_run0_eq : (box27921_7_gram6_right.bind (run row27921Orientation.signs 3 0xb48343b1b451)) = box27921_7_gram8_run0 := by decide +kernel

private theorem box27921_7_gram8_run : box27921_7_gram6_right.bind (run row27921Orientation.signs 3 0xb48343b1b451) = box27921_7_gram8_run0 :=
  box27921_7_gram8_run0_eq

def box27921_7_gram8 : Tree 12 := .close 3 0xb48343b1b451
private theorem box27921_7_gram8_checked : box27921_7_gram8.checkToFrom row27921Orientation.signs (fun _ => false) box27921_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27921_7_gram8_run (by decide +kernel)

def box27921_7_gram6 : Tree 12 := .split 65 0xa3b997b843b871b5b78581b471b485b3b04343b15091ba81b781b4815471b451534143b871b581b471b4ba84b184a57495b343b1b781a781b4815471b451534171b581b471b4b18443b1b781b481b45181b471b4b184b781b481b45181b471b4b184b451b184b451b184b4513210a3b843b8ba84b184b451547171b591b3b781b481 1 11 (120446549625395) box27921_7_gram7 box27921_7_gram8
private theorem box27921_7_gram6_checked : box27921_7_gram6.checkToFrom row27921Orientation.signs (fun _ => false) box27921_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27921_7_gram6_run box27921_7_gram6_left_eq box27921_7_gram6_right_eq box27921_7_gram7_checked box27921_7_gram8_checked

def box27921_7_gram0 : Tree 12 := .split 11 0x64a86481502163b861a8b198a1848593b093b1526152 1 11 (102034820823685) box27921_7_gram1 box27921_7_gram6
private theorem box27921_7_gram0_checked : box27921_7_gram0.checkToFrom row27921Orientation.signs (fun _ => false) box27921_7_start = true :=
  Tree.checkToFrom_split_eq box27921_7_gram0_run box27921_7_gram0_left_eq box27921_7_gram0_right_eq box27921_7_gram1_checked box27921_7_gram6_checked

def box27921_7 : CoherenceTree 12 := .box box27921_7_gram0

theorem box27921_7_checked : box27921_7.withAngles row27921Pattern row27921Orientation.signs row27921Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27921Pattern) (s := row27921Orientation.signs) (cuts := row27921Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27921_7_gram0)
    box27921_7_start_eq box27921_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
