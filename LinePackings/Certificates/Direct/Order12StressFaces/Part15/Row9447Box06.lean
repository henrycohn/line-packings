module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9447 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9447_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9447Pattern row9447Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box9447_6_start : Option (Grid 12) := box9447_6_startRows.map Grid.ofRows
private theorem box9447_6_start_eq : (some (angleStart row9447Pattern row9447Cuts (207482242207841, 207851678114774))) = box9447_6_start := by decide +kernel

private def box9447_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_6_start.bind (run row9447Orientation.signs 32 0xb198b18693648164426321636132a03243617231632143212130321042632163a2436132436163214321213032104263216391426132934163214321213032102163a34291426132213032102163213032102163213032102163814321303210216332402130431074314031324043104031431040313260431096b8436140212140))).map Grid.toRows)
private def box9447_6_gram0_run0 : Option (Grid 12) := box9447_6_gram0_run0Rows.map Grid.ofRows
private theorem box9447_6_gram0_run0_eq : (box9447_6_start.bind (run row9447Orientation.signs 32 0xb198b18693648164426321636132a03243617231632143212130321042632163a2436132436163214321213032104263216391426132934163214321213032102163a34291426132213032102163213032102163213032102163814321303210216332402130431074314031324043104031431040313260431096b8436140212140)) = box9447_6_gram0_run0 := by decide +kernel

private def box9447_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_6_gram0_run0.bind (run row9447Orientation.signs 32 0xb198b18693648164426321636132a03243617231632143212130321042632163a2436132436163214321213032104263216391426132934163214321213032102163))).map Grid.toRows)
private def box9447_6_gram0_run32 : Option (Grid 12) := box9447_6_gram0_run32Rows.map Grid.ofRows
private theorem box9447_6_gram0_run32_eq : (box9447_6_gram0_run0.bind (run row9447Orientation.signs 32 0xb198b18693648164426321636132a03243617231632143212130321042632163a2436132436163214321213032104263216391426132934163214321213032102163)) = box9447_6_gram0_run32 := by decide +kernel

private def box9447_6_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_6_gram0_run32.bind (run row9447Orientation.signs 1 0xb198))).map Grid.toRows)
private def box9447_6_gram0_run64 : Option (Grid 12) := box9447_6_gram0_run64Rows.map Grid.ofRows
private theorem box9447_6_gram0_run64_eq : (box9447_6_gram0_run32.bind (run row9447Orientation.signs 1 0xb198)) = box9447_6_gram0_run64 := by decide +kernel

private theorem box9447_6_gram0_run : box9447_6_start.bind (run row9447Orientation.signs 65 0xb198b18693648164426321636132a03243617231632143212130321042632163a2436132436163214321213032104263216391426132934163214321213032102163a34291426132213032102163213032102163213032102163814321303210216332402130431074314031324043104031431040313260431096b8436140212140) = box9447_6_gram0_run64 :=
  run_from_eq row9447Orientation.signs 32 33 0xb198b18693648164426321636132a03243617231632143212130321042632163a2436132436163214321213032104263216391426132934163214321213032102163a34291426132213032102163213032102163213032102163814321303210216332402130431074314031324043104031431040313260431096b8436140212140 box9447_6_gram0_run0_eq (run_from_eq row9447Orientation.signs 32 1 0xb198b18693648164426321636132a03243617231632143212130321042632163a2436132436163214321213032104263216391426132934163214321213032102163 box9447_6_gram0_run32_eq (box9447_6_gram0_run64_eq))

private def box9447_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_6_gram0_run64 0 0 6 7 (103656716404348) false).map Grid.toRows)
private def box9447_6_gram0_left : Option (Grid 12) := box9447_6_gram0_leftRows.map Grid.ofRows
private theorem box9447_6_gram0_left_eq : splitChild? row9447Orientation.signs box9447_6_gram0_run64 0 0 6 7 (103656716404348) false = box9447_6_gram0_left := by decide +kernel

private def box9447_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_6_gram0_run64 0 0 6 7 (103656716404348) true).map Grid.toRows)
private def box9447_6_gram0_right : Option (Grid 12) := box9447_6_gram0_rightRows.map Grid.ofRows
private theorem box9447_6_gram0_right_eq : splitChild? row9447Orientation.signs box9447_6_gram0_run64 0 0 6 7 (103656716404348) true = box9447_6_gram0_right := by decide +kernel

private def box9447_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_6_gram0_left.bind (run row9447Orientation.signs 32 0x934243212130321093b7b37692a5b36442632163a2439732b4324361972163214321a94021303210b376b2769364926372634263716321639063a043a34293429142a042904261324361603140316321432121303210))).map Grid.toRows)
private def box9447_6_gram1_run0 : Option (Grid 12) := box9447_6_gram1_run0Rows.map Grid.ofRows
private theorem box9447_6_gram1_run0_eq : (box9447_6_gram0_left.bind (run row9447Orientation.signs 32 0x934243212130321093b7b37692a5b36442632163a2439732b4324361972163214321a94021303210b376b2769364926372634263716321639063a043a34293429142a042904261324361603140316321432121303210)) = box9447_6_gram1_run0 := by decide +kernel

private def box9447_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_6_gram1_run0.bind (run row9447Orientation.signs 11 0x934243212130321093b7b37692a5b36442632163a243))).map Grid.toRows)
private def box9447_6_gram1_run32 : Option (Grid 12) := box9447_6_gram1_run32Rows.map Grid.ofRows
private theorem box9447_6_gram1_run32_eq : (box9447_6_gram1_run0.bind (run row9447Orientation.signs 11 0x934243212130321093b7b37692a5b36442632163a243)) = box9447_6_gram1_run32 := by decide +kernel

private theorem box9447_6_gram1_run : box9447_6_gram0_left.bind (run row9447Orientation.signs 43 0x934243212130321093b7b37692a5b36442632163a2439732b4324361972163214321a94021303210b376b2769364926372634263716321639063a043a34293429142a042904261324361603140316321432121303210) = box9447_6_gram1_run32 :=
  run_from_eq row9447Orientation.signs 32 11 0x934243212130321093b7b37692a5b36442632163a2439732b4324361972163214321a94021303210b376b2769364926372634263716321639063a043a34293429142a042904261324361603140316321432121303210 box9447_6_gram1_run0_eq (box9447_6_gram1_run32_eq)

def box9447_6_gram1 : Tree 12 := .close 43 0x934243212130321093b7b37692a5b36442632163a2439732b4324361972163214321a94021303210b376b2769364926372634263716321639063a043a34293429142a042904261324361603140316321432121303210
private theorem box9447_6_gram1_checked : box9447_6_gram1.checkToFrom row9447Orientation.signs (fun _ => false) box9447_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box9447_6_gram1_run (by decide +kernel)

private def box9447_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_6_gram0_right.bind (run row9447Orientation.signs 15 0x72b672a4b27372634263a243b362a3427432b27143617261632121303210))).map Grid.toRows)
private def box9447_6_gram2_run0 : Option (Grid 12) := box9447_6_gram2_run0Rows.map Grid.ofRows
private theorem box9447_6_gram2_run0_eq : (box9447_6_gram0_right.bind (run row9447Orientation.signs 15 0x72b672a4b27372634263a243b362a3427432b27143617261632121303210)) = box9447_6_gram2_run0 := by decide +kernel

private theorem box9447_6_gram2_run : box9447_6_gram0_right.bind (run row9447Orientation.signs 15 0x72b672a4b27372634263a243b362a3427432b27143617261632121303210) = box9447_6_gram2_run0 :=
  box9447_6_gram2_run0_eq

def box9447_6_gram2 : Tree 12 := .close 15 0x72b672a4b27372634263a243b362a3427432b27143617261632121303210
private theorem box9447_6_gram2_checked : box9447_6_gram2.checkToFrom row9447Orientation.signs (fun _ => false) box9447_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box9447_6_gram2_run (by decide +kernel)

def box9447_6_gram0 : Tree 12 := .split 65 0xb198b18693648164426321636132a03243617231632143212130321042632163a2436132436163214321213032104263216391426132934163214321213032102163a34291426132213032102163213032102163213032102163814321303210216332402130431074314031324043104031431040313260431096b8436140212140 6 7 (103656716404348) box9447_6_gram1 box9447_6_gram2
private theorem box9447_6_gram0_checked : box9447_6_gram0.checkToFrom row9447Orientation.signs (fun _ => false) box9447_6_start = true :=
  Tree.checkToFrom_split_eq box9447_6_gram0_run box9447_6_gram0_left_eq box9447_6_gram0_right_eq box9447_6_gram1_checked box9447_6_gram2_checked

def box9447_6 : CoherenceTree 12 := .box box9447_6_gram0

theorem box9447_6_checked : box9447_6.withAngles row9447Pattern row9447Orientation.signs row9447Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9447Pattern) (s := row9447Orientation.signs) (cuts := row9447Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box9447_6_gram0)
    box9447_6_start_eq box9447_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
