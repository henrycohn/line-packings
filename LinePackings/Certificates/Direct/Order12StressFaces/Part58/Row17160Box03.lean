module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17160 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17160_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17160Pattern row17160Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box17160_3_start : Option (Grid 12) := box17160_3_startRows.map Grid.ofRows
private theorem box17160_3_start_eq : (some (angleStart row17160Pattern row17160Cuts (206373934487043, 206743370393976))) = box17160_3_start := by decide +kernel

private def box17160_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_3_start.bind (run row17160Orientation.signs 32 0x85b965b792b674a6b276a276a672a276a672a681b841b1a6a276b975b6a461a4a164a672a276a672a681a27661a4a164a672a681a27661a4a164a672a276a672a681a27661a4a672a6812140a27661a4a6724310a276a6724021a276a68161848264))).map Grid.toRows)
private def box17160_3_gram0_run0 : Option (Grid 12) := box17160_3_gram0_run0Rows.map Grid.ofRows
private theorem box17160_3_gram0_run0_eq : (box17160_3_start.bind (run row17160Orientation.signs 32 0x85b965b792b674a6b276a276a672a276a672a681b841b1a6a276b975b6a461a4a164a672a276a672a681a27661a4a164a672a681a27661a4a164a672a276a672a681a27661a4a672a6812140a27661a4a6724310a276a6724021a276a68161848264)) = box17160_3_gram0_run0 := by decide +kernel

private def box17160_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_3_gram0_run0.bind (run row17160Orientation.signs 17 0x85b965b792b674a6b276a276a672a276a672a681b841b1a6a276b975b6a461a4a164))).map Grid.toRows)
private def box17160_3_gram0_run32 : Option (Grid 12) := box17160_3_gram0_run32Rows.map Grid.ofRows
private theorem box17160_3_gram0_run32_eq : (box17160_3_gram0_run0.bind (run row17160Orientation.signs 17 0x85b965b792b674a6b276a276a672a276a672a681b841b1a6a276b975b6a461a4a164)) = box17160_3_gram0_run32 := by decide +kernel

private theorem box17160_3_gram0_run : box17160_3_start.bind (run row17160Orientation.signs 49 0x85b965b792b674a6b276a276a672a276a672a681b841b1a6a276b975b6a461a4a164a672a276a672a681a27661a4a164a672a681a27661a4a164a672a276a672a681a27661a4a672a6812140a27661a4a6724310a276a6724021a276a68161848264) = box17160_3_gram0_run32 :=
  run_from_eq row17160Orientation.signs 32 17 0x85b965b792b674a6b276a276a672a276a672a681b841b1a6a276b975b6a461a4a164a672a276a672a681a27661a4a164a672a681a27661a4a164a672a276a672a681a27661a4a672a6812140a27661a4a6724310a276a6724021a276a68161848264 box17160_3_gram0_run0_eq (box17160_3_gram0_run32_eq)

private def box17160_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_3_gram0_run32 0 0 4 7 (-151910071267678) false).map Grid.toRows)
private def box17160_3_gram0_left : Option (Grid 12) := box17160_3_gram0_leftRows.map Grid.ofRows
private theorem box17160_3_gram0_left_eq : splitChild? row17160Orientation.signs box17160_3_gram0_run32 0 0 4 7 (-151910071267678) false = box17160_3_gram0_left := by decide +kernel

private def box17160_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_3_gram0_run32 0 0 4 7 (-151910071267678) true).map Grid.toRows)
private def box17160_3_gram0_right : Option (Grid 12) := box17160_3_gram0_rightRows.map Grid.ofRows
private theorem box17160_3_gram0_right_eq : splitChild? row17160Orientation.signs box17160_3_gram0_run32 0 0 4 7 (-151910071267678) true = box17160_3_gram0_right := by decide +kernel

private def box17160_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_3_gram0_left.bind (run row17160Orientation.signs 8 0xb276b6a4a672a681a27661a4a164a672))).map Grid.toRows)
private def box17160_3_gram1_run0 : Option (Grid 12) := box17160_3_gram1_run0Rows.map Grid.ofRows
private theorem box17160_3_gram1_run0_eq : (box17160_3_gram0_left.bind (run row17160Orientation.signs 8 0xb276b6a4a672a681a27661a4a164a672)) = box17160_3_gram1_run0 := by decide +kernel

private theorem box17160_3_gram1_run : box17160_3_gram0_left.bind (run row17160Orientation.signs 8 0xb276b6a4a672a681a27661a4a164a672) = box17160_3_gram1_run0 :=
  box17160_3_gram1_run0_eq

private def box17160_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_3_gram1_run0 0 0 4 7 (-177670617641829) false).map Grid.toRows)
private def box17160_3_gram1_left : Option (Grid 12) := box17160_3_gram1_leftRows.map Grid.ofRows
private theorem box17160_3_gram1_left_eq : splitChild? row17160Orientation.signs box17160_3_gram1_run0 0 0 4 7 (-177670617641829) false = box17160_3_gram1_left := by decide +kernel

private def box17160_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_3_gram1_run0 0 0 4 7 (-177670617641829) true).map Grid.toRows)
private def box17160_3_gram1_right : Option (Grid 12) := box17160_3_gram1_rightRows.map Grid.ofRows
private theorem box17160_3_gram1_right_eq : splitChild? row17160Orientation.signs box17160_3_gram1_run0 0 0 4 7 (-177670617641829) true = box17160_3_gram1_right := by decide +kernel

private def box17160_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_3_gram1_left.bind (run row17160Orientation.signs 6 0x42b5b2a4a276427642b5a674))).map Grid.toRows)
private def box17160_3_gram2_run0 : Option (Grid 12) := box17160_3_gram2_run0Rows.map Grid.ofRows
private theorem box17160_3_gram2_run0_eq : (box17160_3_gram1_left.bind (run row17160Orientation.signs 6 0x42b5b2a4a276427642b5a674)) = box17160_3_gram2_run0 := by decide +kernel

private theorem box17160_3_gram2_run : box17160_3_gram1_left.bind (run row17160Orientation.signs 6 0x42b5b2a4a276427642b5a674) = box17160_3_gram2_run0 :=
  box17160_3_gram2_run0_eq

def box17160_3_gram2 : Tree 12 := .close 6 0x42b5b2a4a276427642b5a674
private theorem box17160_3_gram2_checked : box17160_3_gram2.checkToFrom row17160Orientation.signs (fun _ => false) box17160_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box17160_3_gram2_run (by decide +kernel)

private def box17160_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_3_gram1_right.bind (run row17160Orientation.signs 26 0xb25454b2543243212130321042b5b2a42184b254825485b954b742b5b2a4a27454b27562654282a165b7b27642768295b975b7a4))).map Grid.toRows)
private def box17160_3_gram3_run0 : Option (Grid 12) := box17160_3_gram3_run0Rows.map Grid.ofRows
private theorem box17160_3_gram3_run0_eq : (box17160_3_gram1_right.bind (run row17160Orientation.signs 26 0xb25454b2543243212130321042b5b2a42184b254825485b954b742b5b2a4a27454b27562654282a165b7b27642768295b975b7a4)) = box17160_3_gram3_run0 := by decide +kernel

private theorem box17160_3_gram3_run : box17160_3_gram1_right.bind (run row17160Orientation.signs 26 0xb25454b2543243212130321042b5b2a42184b254825485b954b742b5b2a4a27454b27562654282a165b7b27642768295b975b7a4) = box17160_3_gram3_run0 :=
  box17160_3_gram3_run0_eq

def box17160_3_gram3 : Tree 12 := .close 26 0xb25454b2543243212130321042b5b2a42184b254825485b954b742b5b2a4a27454b27562654282a165b7b27642768295b975b7a4
private theorem box17160_3_gram3_checked : box17160_3_gram3.checkToFrom row17160Orientation.signs (fun _ => false) box17160_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box17160_3_gram3_run (by decide +kernel)

def box17160_3_gram1 : Tree 12 := .split 8 0xb276b6a4a672a681a27661a4a164a672 4 7 (-177670617641829) box17160_3_gram2 box17160_3_gram3
private theorem box17160_3_gram1_checked : box17160_3_gram1.checkToFrom row17160Orientation.signs (fun _ => false) box17160_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17160_3_gram1_run box17160_3_gram1_left_eq box17160_3_gram1_right_eq box17160_3_gram2_checked box17160_3_gram3_checked

private def box17160_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_3_gram0_right.bind (run row17160Orientation.signs 32 0xa975a5b4a983a3827562a54265425432a32143212130321065b754b797b674a64276b7a4b6a42184a6748254a67275628542654282a165b754b774a65476a27642768295b975b7a4b6a4a674a672))).map Grid.toRows)
private def box17160_3_gram4_run0 : Option (Grid 12) := box17160_3_gram4_run0Rows.map Grid.ofRows
private theorem box17160_3_gram4_run0_eq : (box17160_3_gram0_right.bind (run row17160Orientation.signs 32 0xa975a5b4a983a3827562a54265425432a32143212130321065b754b797b674a64276b7a4b6a42184a6748254a67275628542654282a165b754b774a65476a27642768295b975b7a4b6a4a674a672)) = box17160_3_gram4_run0 := by decide +kernel

private def box17160_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_3_gram4_run0.bind (run row17160Orientation.signs 7 0xa975a5b4a983a3827562a5426542))).map Grid.toRows)
private def box17160_3_gram4_run32 : Option (Grid 12) := box17160_3_gram4_run32Rows.map Grid.ofRows
private theorem box17160_3_gram4_run32_eq : (box17160_3_gram4_run0.bind (run row17160Orientation.signs 7 0xa975a5b4a983a3827562a5426542)) = box17160_3_gram4_run32 := by decide +kernel

private theorem box17160_3_gram4_run : box17160_3_gram0_right.bind (run row17160Orientation.signs 39 0xa975a5b4a983a3827562a54265425432a32143212130321065b754b797b674a64276b7a4b6a42184a6748254a67275628542654282a165b754b774a65476a27642768295b975b7a4b6a4a674a672) = box17160_3_gram4_run32 :=
  run_from_eq row17160Orientation.signs 32 7 0xa975a5b4a983a3827562a54265425432a32143212130321065b754b797b674a64276b7a4b6a42184a6748254a67275628542654282a165b754b774a65476a27642768295b975b7a4b6a4a674a672 box17160_3_gram4_run0_eq (box17160_3_gram4_run32_eq)

def box17160_3_gram4 : Tree 12 := .close 39 0xa975a5b4a983a3827562a54265425432a32143212130321065b754b797b674a64276b7a4b6a42184a6748254a67275628542654282a165b754b774a65476a27642768295b975b7a4b6a4a674a672
private theorem box17160_3_gram4_checked : box17160_3_gram4.checkToFrom row17160Orientation.signs (fun _ => false) box17160_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box17160_3_gram4_run (by decide +kernel)

def box17160_3_gram0 : Tree 12 := .split 49 0x85b965b792b674a6b276a276a672a276a672a681b841b1a6a276b975b6a461a4a164a672a276a672a681a27661a4a164a672a681a27661a4a164a672a276a672a681a27661a4a672a6812140a27661a4a6724310a276a6724021a276a68161848264 4 7 (-151910071267678) box17160_3_gram1 box17160_3_gram4
private theorem box17160_3_gram0_checked : box17160_3_gram0.checkToFrom row17160Orientation.signs (fun _ => false) box17160_3_start = true :=
  Tree.checkToFrom_split_eq box17160_3_gram0_run box17160_3_gram0_left_eq box17160_3_gram0_right_eq box17160_3_gram1_checked box17160_3_gram4_checked

def box17160_3 : CoherenceTree 12 := .box box17160_3_gram0

theorem box17160_3_checked : box17160_3.withAngles row17160Pattern row17160Orientation.signs row17160Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17160Pattern) (s := row17160Orientation.signs) (cuts := row17160Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17160_3_gram0)
    box17160_3_start_eq box17160_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
