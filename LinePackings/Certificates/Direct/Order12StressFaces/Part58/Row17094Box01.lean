module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17094 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17094_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17094Pattern row17094Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box17094_1_start : Option (Grid 12) := box17094_1_startRows.map Grid.ofRows
private theorem box17094_1_start_eq : (some (angleStart row17094Pattern row17094Cuts (205265626766245, 206004498580110))) = box17094_1_start := by decide +kernel

private def box17094_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_1_start.bind (run row17094Orientation.signs 32 0x94baa9b494baa983a38273824382a672a281a9714031a32194604310321071a8a987a28798759143438287a1403171204310706487627132403194608640213074204310321073b987958695706443828032b3414031749094609840213043103210b1a84382b84140314321946021303210b1a84382b3428032b8414031432121303210b8a24382b1422130321065b7b276218473822140))).map Grid.toRows)
private def box17094_1_gram0_run0 : Option (Grid 12) := box17094_1_gram0_run0Rows.map Grid.ofRows
private theorem box17094_1_gram0_run0_eq : (box17094_1_start.bind (run row17094Orientation.signs 32 0x94baa9b494baa983a38273824382a672a281a9714031a32194604310321071a8a987a28798759143438287a1403171204310706487627132403194608640213074204310321073b987958695706443828032b3414031749094609840213043103210b1a84382b84140314321946021303210b1a84382b3428032b8414031432121303210b8a24382b1422130321065b7b276218473822140)) = box17094_1_gram0_run0 := by decide +kernel

private def box17094_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_1_gram0_run0.bind (run row17094Orientation.signs 32 0x94baa9b494baa983a38273824382a672a281a9714031a32194604310321071a8a987a28798759143438287a1403171204310706487627132403194608640213074204310321073b987958695706443828032b34140317490))).map Grid.toRows)
private def box17094_1_gram0_run32 : Option (Grid 12) := box17094_1_gram0_run32Rows.map Grid.ofRows
private theorem box17094_1_gram0_run32_eq : (box17094_1_gram0_run0.bind (run row17094Orientation.signs 32 0x94baa9b494baa983a38273824382a672a281a9714031a32194604310321071a8a987a28798759143438287a1403171204310706487627132403194608640213074204310321073b987958695706443828032b34140317490)) = box17094_1_gram0_run32 := by decide +kernel

private def box17094_1_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_1_gram0_run32.bind (run row17094Orientation.signs 12 0x94baa9b494baa983a38273824382a672a281a9714031a321))).map Grid.toRows)
private def box17094_1_gram0_run64 : Option (Grid 12) := box17094_1_gram0_run64Rows.map Grid.ofRows
private theorem box17094_1_gram0_run64_eq : (box17094_1_gram0_run32.bind (run row17094Orientation.signs 12 0x94baa9b494baa983a38273824382a672a281a9714031a321)) = box17094_1_gram0_run64 := by decide +kernel

private theorem box17094_1_gram0_run : box17094_1_start.bind (run row17094Orientation.signs 76 0x94baa9b494baa983a38273824382a672a281a9714031a32194604310321071a8a987a28798759143438287a1403171204310706487627132403194608640213074204310321073b987958695706443828032b3414031749094609840213043103210b1a84382b84140314321946021303210b1a84382b3428032b8414031432121303210b8a24382b1422130321065b7b276218473822140) = box17094_1_gram0_run64 :=
  run_from_eq row17094Orientation.signs 32 44 0x94baa9b494baa983a38273824382a672a281a9714031a32194604310321071a8a987a28798759143438287a1403171204310706487627132403194608640213074204310321073b987958695706443828032b3414031749094609840213043103210b1a84382b84140314321946021303210b1a84382b3428032b8414031432121303210b8a24382b1422130321065b7b276218473822140 box17094_1_gram0_run0_eq (run_from_eq row17094Orientation.signs 32 12 0x94baa9b494baa983a38273824382a672a281a9714031a32194604310321071a8a987a28798759143438287a1403171204310706487627132403194608640213074204310321073b987958695706443828032b34140317490 box17094_1_gram0_run32_eq (box17094_1_gram0_run64_eq))

private def box17094_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_1_gram0_run64 0 0 4 7 (-152223766533693) false).map Grid.toRows)
private def box17094_1_gram0_left : Option (Grid 12) := box17094_1_gram0_leftRows.map Grid.ofRows
private theorem box17094_1_gram0_left_eq : splitChild? row17094Orientation.signs box17094_1_gram0_run64 0 0 4 7 (-152223766533693) false = box17094_1_gram0_left := by decide +kernel

private def box17094_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_1_gram0_run64 0 0 4 7 (-152223766533693) true).map Grid.toRows)
private def box17094_1_gram0_right : Option (Grid 12) := box17094_1_gram0_rightRows.map Grid.ofRows
private theorem box17094_1_gram0_right_eq : splitChild? row17094Orientation.signs box17094_1_gram0_run64 0 0 4 7 (-152223766533693) true = box17094_1_gram0_right := by decide +kernel

private def box17094_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_1_gram0_left.bind (run row17094Orientation.signs 1 0x8690))).map Grid.toRows)
private def box17094_1_gram1_run0 : Option (Grid 12) := box17094_1_gram1_run0Rows.map Grid.ofRows
private theorem box17094_1_gram1_run0_eq : (box17094_1_gram0_left.bind (run row17094Orientation.signs 1 0x8690)) = box17094_1_gram1_run0 := by decide +kernel

private theorem box17094_1_gram1_run : box17094_1_gram0_left.bind (run row17094Orientation.signs 1 0x8690) = box17094_1_gram1_run0 :=
  box17094_1_gram1_run0_eq

private def box17094_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_1_gram1_run0 0 0 4 7 (-179114132556902) false).map Grid.toRows)
private def box17094_1_gram1_left : Option (Grid 12) := box17094_1_gram1_leftRows.map Grid.ofRows
private theorem box17094_1_gram1_left_eq : splitChild? row17094Orientation.signs box17094_1_gram1_run0 0 0 4 7 (-179114132556902) false = box17094_1_gram1_left := by decide +kernel

private def box17094_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_1_gram1_run0 0 0 4 7 (-179114132556902) true).map Grid.toRows)
private def box17094_1_gram1_right : Option (Grid 12) := box17094_1_gram1_rightRows.map Grid.ofRows
private theorem box17094_1_gram1_right_eq : splitChild? row17094Orientation.signs box17094_1_gram1_run0 0 0 4 7 (-179114132556902) true = box17094_1_gram1_right := by decide +kernel

private def box17094_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_1_gram1_left.bind (run row17094Orientation.signs 20 0x10838173806373826382804287a186ba84ba86b973b963b981a7b897b387b985b875b7a471a4a674))).map Grid.toRows)
private def box17094_1_gram2_run0 : Option (Grid 12) := box17094_1_gram2_run0Rows.map Grid.ofRows
private theorem box17094_1_gram2_run0_eq : (box17094_1_gram1_left.bind (run row17094Orientation.signs 20 0x10838173806373826382804287a186ba84ba86b973b963b981a7b897b387b985b875b7a471a4a674)) = box17094_1_gram2_run0 := by decide +kernel

private theorem box17094_1_gram2_run : box17094_1_gram1_left.bind (run row17094Orientation.signs 20 0x10838173806373826382804287a186ba84ba86b973b963b981a7b897b387b985b875b7a471a4a674) = box17094_1_gram2_run0 :=
  box17094_1_gram2_run0_eq

def box17094_1_gram2 : Tree 12 := .close 20 0x10838173806373826382804287a186ba84ba86b973b963b981a7b897b387b985b875b7a471a4a674
private theorem box17094_1_gram2_checked : box17094_1_gram2.checkToFrom row17094Orientation.signs (fun _ => false) box17094_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box17094_1_gram2_run (by decide +kernel)

private def box17094_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_1_gram1_right.bind (run row17094Orientation.signs 12 0x1083804381428042432184bab89797b64276b985b875b7a4))).map Grid.toRows)
private def box17094_1_gram3_run0 : Option (Grid 12) := box17094_1_gram3_run0Rows.map Grid.ofRows
private theorem box17094_1_gram3_run0_eq : (box17094_1_gram1_right.bind (run row17094Orientation.signs 12 0x1083804381428042432184bab89797b64276b985b875b7a4)) = box17094_1_gram3_run0 := by decide +kernel

private theorem box17094_1_gram3_run : box17094_1_gram1_right.bind (run row17094Orientation.signs 12 0x1083804381428042432184bab89797b64276b985b875b7a4) = box17094_1_gram3_run0 :=
  box17094_1_gram3_run0_eq

def box17094_1_gram3 : Tree 12 := .close 12 0x1083804381428042432184bab89797b64276b985b875b7a4
private theorem box17094_1_gram3_checked : box17094_1_gram3.checkToFrom row17094Orientation.signs (fun _ => false) box17094_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box17094_1_gram3_run (by decide +kernel)

def box17094_1_gram1 : Tree 12 := .split 1 0x8690 4 7 (-179114132556902) box17094_1_gram2 box17094_1_gram3
private theorem box17094_1_gram1_checked : box17094_1_gram1.checkToFrom row17094Orientation.signs (fun _ => false) box17094_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17094_1_gram1_run box17094_1_gram1_left_eq box17094_1_gram1_right_eq box17094_1_gram2_checked box17094_1_gram3_checked

private def box17094_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_1_gram0_right.bind (run row17094Orientation.signs 31 0x908797b687b5b985b785b875b8a4b7a4b6a4a6748493908380434382a672407280427042403143219460742094baa2764276a9b4a6744031946074204310))).map Grid.toRows)
private def box17094_1_gram4_run0 : Option (Grid 12) := box17094_1_gram4_run0Rows.map Grid.ofRows
private theorem box17094_1_gram4_run0_eq : (box17094_1_gram0_right.bind (run row17094Orientation.signs 31 0x908797b687b5b985b785b875b8a4b7a4b6a4a6748493908380434382a672407280427042403143219460742094baa2764276a9b4a6744031946074204310)) = box17094_1_gram4_run0 := by decide +kernel

private theorem box17094_1_gram4_run : box17094_1_gram0_right.bind (run row17094Orientation.signs 31 0x908797b687b5b985b785b875b8a4b7a4b6a4a6748493908380434382a672407280427042403143219460742094baa2764276a9b4a6744031946074204310) = box17094_1_gram4_run0 :=
  box17094_1_gram4_run0_eq

def box17094_1_gram4 : Tree 12 := .close 31 0x908797b687b5b985b785b875b8a4b7a4b6a4a6748493908380434382a672407280427042403143219460742094baa2764276a9b4a6744031946074204310
private theorem box17094_1_gram4_checked : box17094_1_gram4.checkToFrom row17094Orientation.signs (fun _ => false) box17094_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box17094_1_gram4_run (by decide +kernel)

def box17094_1_gram0 : Tree 12 := .split 76 0x94baa9b494baa983a38273824382a672a281a9714031a32194604310321071a8a987a28798759143438287a1403171204310706487627132403194608640213074204310321073b987958695706443828032b3414031749094609840213043103210b1a84382b84140314321946021303210b1a84382b3428032b8414031432121303210b8a24382b1422130321065b7b276218473822140 4 7 (-152223766533693) box17094_1_gram1 box17094_1_gram4
private theorem box17094_1_gram0_checked : box17094_1_gram0.checkToFrom row17094Orientation.signs (fun _ => false) box17094_1_start = true :=
  Tree.checkToFrom_split_eq box17094_1_gram0_run box17094_1_gram0_left_eq box17094_1_gram0_right_eq box17094_1_gram1_checked box17094_1_gram4_checked

def box17094_1 : CoherenceTree 12 := .box box17094_1_gram0

theorem box17094_1_checked : box17094_1.withAngles row17094Pattern row17094Orientation.signs row17094Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17094Pattern) (s := row17094Orientation.signs) (cuts := row17094Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box17094_1_gram0)
    box17094_1_start_eq box17094_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
