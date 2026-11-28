module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17463 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17463_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17463Pattern row17463Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box17463_2_start : Option (Grid 12) := box17463_2_startRows.map Grid.ofRows
private theorem box17463_2_start_eq : (some (angleStart row17463Pattern row17463Cuts (206004498580110, 206743370393976))) = box17463_2_start := by decide +kernel

private def box17463_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_2_start.bind (run row17463Orientation.signs 32 0x2130321064baa096a985b6a4b6749871a741a04187b1712064bab6a4b1a47094a182403121304310321064bab6a49143b6a22130321021a864974097b28771b4a0622130))).map Grid.toRows)
private def box17463_2_gram0_run0 : Option (Grid 12) := box17463_2_gram0_run0Rows.map Grid.ofRows
private theorem box17463_2_gram0_run0_eq : (box17463_2_start.bind (run row17463Orientation.signs 32 0x2130321064baa096a985b6a4b6749871a741a04187b1712064bab6a4b1a47094a182403121304310321064bab6a49143b6a22130321021a864974097b28771b4a0622130)) = box17463_2_gram0_run0 := by decide +kernel

private def box17463_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_2_gram0_run0.bind (run row17463Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box17463_2_gram0_run32 : Option (Grid 12) := box17463_2_gram0_run32Rows.map Grid.ofRows
private theorem box17463_2_gram0_run32_eq : (box17463_2_gram0_run0.bind (run row17463Orientation.signs 2 0x21303210)) = box17463_2_gram0_run32 := by decide +kernel

private theorem box17463_2_gram0_run : box17463_2_start.bind (run row17463Orientation.signs 34 0x2130321064baa096a985b6a4b6749871a741a04187b1712064bab6a4b1a47094a182403121304310321064bab6a49143b6a22130321021a864974097b28771b4a0622130) = box17463_2_gram0_run32 :=
  run_from_eq row17463Orientation.signs 32 2 0x2130321064baa096a985b6a4b6749871a741a04187b1712064bab6a4b1a47094a182403121304310321064bab6a49143b6a22130321021a864974097b28771b4a0622130 box17463_2_gram0_run0_eq (box17463_2_gram0_run32_eq)

private def box17463_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_2_gram0_run32 0 0 7 10 (-137202912074095) false).map Grid.toRows)
private def box17463_2_gram0_left : Option (Grid 12) := box17463_2_gram0_leftRows.map Grid.ofRows
private theorem box17463_2_gram0_left_eq : splitChild? row17463Orientation.signs box17463_2_gram0_run32 0 0 7 10 (-137202912074095) false = box17463_2_gram0_left := by decide +kernel

private def box17463_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_2_gram0_run32 0 0 7 10 (-137202912074095) true).map Grid.toRows)
private def box17463_2_gram0_right : Option (Grid 12) := box17463_2_gram0_rightRows.map Grid.ofRows
private theorem box17463_2_gram0_right_eq : splitChild? row17463Orientation.signs box17463_2_gram0_run32 0 0 7 10 (-137202912074095) true = box17463_2_gram0_right := by decide +kernel

private def box17463_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_2_gram0_left.bind (run row17463Orientation.signs 13 0xa04140314310b2714031431071b8879540314310409797a6a960))).map Grid.toRows)
private def box17463_2_gram1_run0 : Option (Grid 12) := box17463_2_gram1_run0Rows.map Grid.ofRows
private theorem box17463_2_gram1_run0_eq : (box17463_2_gram0_left.bind (run row17463Orientation.signs 13 0xa04140314310b2714031431071b8879540314310409797a6a960)) = box17463_2_gram1_run0 := by decide +kernel

private theorem box17463_2_gram1_run : box17463_2_gram0_left.bind (run row17463Orientation.signs 13 0xa04140314310b2714031431071b8879540314310409797a6a960) = box17463_2_gram1_run0 :=
  box17463_2_gram1_run0_eq

private def box17463_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_2_gram1_run0 0 0 7 10 (-171973141234036) false).map Grid.toRows)
private def box17463_2_gram1_left : Option (Grid 12) := box17463_2_gram1_leftRows.map Grid.ofRows
private theorem box17463_2_gram1_left_eq : splitChild? row17463Orientation.signs box17463_2_gram1_run0 0 0 7 10 (-171973141234036) false = box17463_2_gram1_left := by decide +kernel

private def box17463_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_2_gram1_run0 0 0 7 10 (-171973141234036) true).map Grid.toRows)
private def box17463_2_gram1_right : Option (Grid 12) := box17463_2_gram1_rightRows.map Grid.ofRows
private theorem box17463_2_gram1_right_eq : splitChild? row17463Orientation.signs box17463_2_gram1_run0 0 0 7 10 (-171973141234036) true = box17463_2_gram1_right := by decide +kernel

private def box17463_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_2_gram1_left.bind (run row17463Orientation.signs 32 0x90b6b9a6b096b694b983908398a280a2b382b672b0728032b281b971a0414031b32164a0a960213071204310321021a8b0974097b28797a690a68295b0a4b9839083914398a280a2b3826072803287b1b971a0414031b32192a0a960213071204310321021a88795829570949174b98398a2a041403192a0a9604310b2a7409797a692a6a276a0414031a9604310))).map Grid.toRows)
private def box17463_2_gram2_run0 : Option (Grid 12) := box17463_2_gram2_run0Rows.map Grid.ofRows
private theorem box17463_2_gram2_run0_eq : (box17463_2_gram1_left.bind (run row17463Orientation.signs 32 0x90b6b9a6b096b694b983908398a280a2b382b672b0728032b281b971a0414031b32164a0a960213071204310321021a8b0974097b28797a690a68295b0a4b9839083914398a280a2b3826072803287b1b971a0414031b32192a0a960213071204310321021a88795829570949174b98398a2a041403192a0a9604310b2a7409797a692a6a276a0414031a9604310)) = box17463_2_gram2_run0 := by decide +kernel

private def box17463_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_2_gram2_run0.bind (run row17463Orientation.signs 32 0x90b6b9a6b096b694b983908398a280a2b382b672b0728032b281b971a0414031b32164a0a960213071204310321021a8b0974097b28797a690a68295b0a4b9839083914398a280a2b38260728032))).map Grid.toRows)
private def box17463_2_gram2_run32 : Option (Grid 12) := box17463_2_gram2_run32Rows.map Grid.ofRows
private theorem box17463_2_gram2_run32_eq : (box17463_2_gram2_run0.bind (run row17463Orientation.signs 32 0x90b6b9a6b096b694b983908398a280a2b382b672b0728032b281b971a0414031b32164a0a960213071204310321021a8b0974097b28797a690a68295b0a4b9839083914398a280a2b38260728032)) = box17463_2_gram2_run32 := by decide +kernel

private def box17463_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_2_gram2_run32.bind (run row17463Orientation.signs 7 0x90b6b9a6b096b694b983908398a2))).map Grid.toRows)
private def box17463_2_gram2_run64 : Option (Grid 12) := box17463_2_gram2_run64Rows.map Grid.ofRows
private theorem box17463_2_gram2_run64_eq : (box17463_2_gram2_run32.bind (run row17463Orientation.signs 7 0x90b6b9a6b096b694b983908398a2)) = box17463_2_gram2_run64 := by decide +kernel

private theorem box17463_2_gram2_run : box17463_2_gram1_left.bind (run row17463Orientation.signs 71 0x90b6b9a6b096b694b983908398a280a2b382b672b0728032b281b971a0414031b32164a0a960213071204310321021a8b0974097b28797a690a68295b0a4b9839083914398a280a2b3826072803287b1b971a0414031b32192a0a960213071204310321021a88795829570949174b98398a2a041403192a0a9604310b2a7409797a692a6a276a0414031a9604310) = box17463_2_gram2_run64 :=
  run_from_eq row17463Orientation.signs 32 39 0x90b6b9a6b096b694b983908398a280a2b382b672b0728032b281b971a0414031b32164a0a960213071204310321021a8b0974097b28797a690a68295b0a4b9839083914398a280a2b3826072803287b1b971a0414031b32192a0a960213071204310321021a88795829570949174b98398a2a041403192a0a9604310b2a7409797a692a6a276a0414031a9604310 box17463_2_gram2_run0_eq (run_from_eq row17463Orientation.signs 32 7 0x90b6b9a6b096b694b983908398a280a2b382b672b0728032b281b971a0414031b32164a0a960213071204310321021a8b0974097b28797a690a68295b0a4b9839083914398a280a2b38260728032 box17463_2_gram2_run32_eq (box17463_2_gram2_run64_eq))

def box17463_2_gram2 : Tree 12 := .close 71 0x90b6b9a6b096b694b983908398a280a2b382b672b0728032b281b971a0414031b32164a0a960213071204310321021a8b0974097b28797a690a68295b0a4b9839083914398a280a2b3826072803287b1b971a0414031b32192a0a960213071204310321021a88795829570949174b98398a2a041403192a0a9604310b2a7409797a692a6a276a0414031a9604310
private theorem box17463_2_gram2_checked : box17463_2_gram2.checkToFrom row17463Orientation.signs (fun _ => false) box17463_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box17463_2_gram2_run (by decide +kernel)

private def box17463_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_2_gram1_right.bind (run row17463Orientation.signs 23 0x30717321702121307120321071b821a881b7819782a587959143738287b1432121307120321042ba21a897a6a276))).map Grid.toRows)
private def box17463_2_gram3_run0 : Option (Grid 12) := box17463_2_gram3_run0Rows.map Grid.ofRows
private theorem box17463_2_gram3_run0_eq : (box17463_2_gram1_right.bind (run row17463Orientation.signs 23 0x30717321702121307120321071b821a881b7819782a587959143738287b1432121307120321042ba21a897a6a276)) = box17463_2_gram3_run0 := by decide +kernel

private theorem box17463_2_gram3_run : box17463_2_gram1_right.bind (run row17463Orientation.signs 23 0x30717321702121307120321071b821a881b7819782a587959143738287b1432121307120321042ba21a897a6a276) = box17463_2_gram3_run0 :=
  box17463_2_gram3_run0_eq

def box17463_2_gram3 : Tree 12 := .close 23 0x30717321702121307120321071b821a881b7819782a587959143738287b1432121307120321042ba21a897a6a276
private theorem box17463_2_gram3_checked : box17463_2_gram3.checkToFrom row17463Orientation.signs (fun _ => false) box17463_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17463_2_gram3_run (by decide +kernel)

def box17463_2_gram1 : Tree 12 := .split 13 0xa04140314310b2714031431071b8879540314310409797a6a960 7 10 (-171973141234036) box17463_2_gram2 box17463_2_gram3
private theorem box17463_2_gram1_checked : box17463_2_gram1.checkToFrom row17463Orientation.signs (fun _ => false) box17463_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17463_2_gram1_run box17463_2_gram1_left_eq box17463_2_gram1_right_eq box17463_2_gram2_checked box17463_2_gram3_checked

private def box17463_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_2_gram0_right.bind (run row17463Orientation.signs 5 0xba76b6a464bab6a7b6a4))).map Grid.toRows)
private def box17463_2_gram4_run0 : Option (Grid 12) := box17463_2_gram4_run0Rows.map Grid.ofRows
private theorem box17463_2_gram4_run0_eq : (box17463_2_gram0_right.bind (run row17463Orientation.signs 5 0xba76b6a464bab6a7b6a4)) = box17463_2_gram4_run0 := by decide +kernel

private theorem box17463_2_gram4_run : box17463_2_gram0_right.bind (run row17463Orientation.signs 5 0xba76b6a464bab6a7b6a4) = box17463_2_gram4_run0 :=
  box17463_2_gram4_run0_eq

def box17463_2_gram4 : Tree 12 := .close 5 0xba76b6a464bab6a7b6a4
private theorem box17463_2_gram4_checked : box17463_2_gram4.checkToFrom row17463Orientation.signs (fun _ => false) box17463_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box17463_2_gram4_run (by decide +kernel)

def box17463_2_gram0 : Tree 12 := .split 34 0x2130321064baa096a985b6a4b6749871a741a04187b1712064bab6a4b1a47094a182403121304310321064bab6a49143b6a22130321021a864974097b28771b4a0622130 7 10 (-137202912074095) box17463_2_gram1 box17463_2_gram4
private theorem box17463_2_gram0_checked : box17463_2_gram0.checkToFrom row17463Orientation.signs (fun _ => false) box17463_2_start = true :=
  Tree.checkToFrom_split_eq box17463_2_gram0_run box17463_2_gram0_left_eq box17463_2_gram0_right_eq box17463_2_gram1_checked box17463_2_gram4_checked

def box17463_2 : CoherenceTree 12 := .box box17463_2_gram0

theorem box17463_2_checked : box17463_2.withAngles row17463Pattern row17463Orientation.signs row17463Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17463Pattern) (s := row17463Orientation.signs) (cuts := row17463Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box17463_2_gram0)
    box17463_2_start_eq box17463_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
