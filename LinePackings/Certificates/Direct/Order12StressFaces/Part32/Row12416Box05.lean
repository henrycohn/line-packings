module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12416 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12416_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12416Pattern row12416Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12416_5_start : Option (Grid 12) := box12416_5_startRows.map Grid.ofRows
private theorem box12416_5_start_eq : (some (angleStart row12416Pattern row12416Cuts (208959985835573, 209329421742506))) = box12416_5_start := by decide +kernel

private def box12416_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_5_start.bind (run row12416Orientation.signs 32 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94ba647081b4a9ba6492538143b4a943a892a75187937561a4ba64935442537053a372))).map Grid.toRows)
private def box12416_5_gram0_run0 : Option (Grid 12) := box12416_5_gram0_run0Rows.map Grid.ofRows
private theorem box12416_5_gram0_run0_eq : (box12416_5_start.bind (run row12416Orientation.signs 32 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94ba647081b4a9ba6492538143b4a943a892a75187937561a4ba64935442537053a372)) = box12416_5_gram0_run0 := by decide +kernel

private def box12416_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_5_gram0_run0.bind (run row12416Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12416_5_gram0_run32 : Option (Grid 12) := box12416_5_gram0_run32Rows.map Grid.ofRows
private theorem box12416_5_gram0_run32_eq : (box12416_5_gram0_run0.bind (run row12416Orientation.signs 1 0xb4a9)) = box12416_5_gram0_run32 := by decide +kernel

private theorem box12416_5_gram0_run : box12416_5_start.bind (run row12416Orientation.signs 33 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94ba647081b4a9ba6492538143b4a943a892a75187937561a4ba64935442537053a372) = box12416_5_gram0_run32 :=
  run_from_eq row12416Orientation.signs 32 1 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94ba647081b4a9ba6492538143b4a943a892a75187937561a4ba64935442537053a372 box12416_5_gram0_run0_eq (box12416_5_gram0_run32_eq)

private def box12416_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_5_gram0_run32 0 0 1 5 (96035138096066) false).map Grid.toRows)
private def box12416_5_gram0_left : Option (Grid 12) := box12416_5_gram0_leftRows.map Grid.ofRows
private theorem box12416_5_gram0_left_eq : splitChild? row12416Orientation.signs box12416_5_gram0_run32 0 0 1 5 (96035138096066) false = box12416_5_gram0_left := by decide +kernel

private def box12416_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_5_gram0_run32 0 0 1 5 (96035138096066) true).map Grid.toRows)
private def box12416_5_gram0_right : Option (Grid 12) := box12416_5_gram0_rightRows.map Grid.ofRows
private theorem box12416_5_gram0_right_eq : splitChild? row12416Orientation.signs box12416_5_gram0_run32 0 0 1 5 (96035138096066) true = box12416_5_gram0_right := by decide +kernel

private def box12416_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_5_gram0_left.bind (run row12416Orientation.signs 32 0xb9a8ba98a87598b498a4ba94a584a57184b9b4a99875847597a495a4ba94ba847183845374538143a871a5714351a541b4a951a4ba94ba84a154718381434381a871a5718431b4a97495ba64a1547183518381538143a5714310b4a9817595a4ba6471534051a541503151a4a5714031715351a4ba94a5717153))).map Grid.toRows)
private def box12416_5_gram1_run0 : Option (Grid 12) := box12416_5_gram1_run0Rows.map Grid.ofRows
private theorem box12416_5_gram1_run0_eq : (box12416_5_gram0_left.bind (run row12416Orientation.signs 32 0xb9a8ba98a87598b498a4ba94a584a57184b9b4a99875847597a495a4ba94ba847183845374538143a871a5714351a541b4a951a4ba94ba84a154718381434381a871a5718431b4a97495ba64a1547183518381538143a5714310b4a9817595a4ba6471534051a541503151a4a5714031715351a4ba94a5717153)) = box12416_5_gram1_run0 := by decide +kernel

private def box12416_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_5_gram1_run0.bind (run row12416Orientation.signs 29 0xb9a8ba98a87598b498a4ba94a584a57184b9b4a99875847597a495a4ba94ba847183845374538143a871a5714351a541b4a951a4ba94ba84a154))).map Grid.toRows)
private def box12416_5_gram1_run32 : Option (Grid 12) := box12416_5_gram1_run32Rows.map Grid.ofRows
private theorem box12416_5_gram1_run32_eq : (box12416_5_gram1_run0.bind (run row12416Orientation.signs 29 0xb9a8ba98a87598b498a4ba94a584a57184b9b4a99875847597a495a4ba94ba847183845374538143a871a5714351a541b4a951a4ba94ba84a154)) = box12416_5_gram1_run32 := by decide +kernel

private theorem box12416_5_gram1_run : box12416_5_gram0_left.bind (run row12416Orientation.signs 61 0xb9a8ba98a87598b498a4ba94a584a57184b9b4a99875847597a495a4ba94ba847183845374538143a871a5714351a541b4a951a4ba94ba84a154718381434381a871a5718431b4a97495ba64a1547183518381538143a5714310b4a9817595a4ba6471534051a541503151a4a5714031715351a4ba94a5717153) = box12416_5_gram1_run32 :=
  run_from_eq row12416Orientation.signs 32 29 0xb9a8ba98a87598b498a4ba94a584a57184b9b4a99875847597a495a4ba94ba847183845374538143a871a5714351a541b4a951a4ba94ba84a154718381434381a871a5718431b4a97495ba64a1547183518381538143a5714310b4a9817595a4ba6471534051a541503151a4a5714031715351a4ba94a5717153 box12416_5_gram1_run0_eq (box12416_5_gram1_run32_eq)

def box12416_5_gram1 : Tree 12 := .close 61 0xb9a8ba98a87598b498a4ba94a584a57184b9b4a99875847597a495a4ba94ba847183845374538143a871a5714351a541b4a951a4ba94ba84a154718381434381a871a5718431b4a97495ba64a1547183518381538143a5714310b4a9817595a4ba6471534051a541503151a4a5714031715351a4ba94a5717153
private theorem box12416_5_gram1_checked : box12416_5_gram1.checkToFrom row12416Orientation.signs (fun _ => false) box12416_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box12416_5_gram1_run (by decide +kernel)

private def box12416_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_5_gram0_right.bind (run row12416Orientation.signs 32 0x92b8b297b2a692a67285987598b497a495a492a4a573a273a2634263745382534253a5439672a3726372a362634276a1ba71a2719271a2616351425163214321213061203210b4a9b1977285847597a4ba94ba84a284b18484537453825342536372b172917271325132b271605150316521742143215021713021306120321096ba65a9b4a97285ba94ba648253b17260725132703270818271425121303210b4a9ba94b184ba6481532153a571))).map Grid.toRows)
private def box12416_5_gram2_run0 : Option (Grid 12) := box12416_5_gram2_run0Rows.map Grid.ofRows
private theorem box12416_5_gram2_run0_eq : (box12416_5_gram0_right.bind (run row12416Orientation.signs 32 0x92b8b297b2a692a67285987598b497a495a492a4a573a273a2634263745382534253a5439672a3726372a362634276a1ba71a2719271a2616351425163214321213061203210b4a9b1977285847597a4ba94ba84a284b18484537453825342536372b172917271325132b271605150316521742143215021713021306120321096ba65a9b4a97285ba94ba648253b17260725132703270818271425121303210b4a9ba94b184ba6481532153a571)) = box12416_5_gram2_run0 := by decide +kernel

private def box12416_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_5_gram2_run0.bind (run row12416Orientation.signs 32 0x92b8b297b2a692a67285987598b497a495a492a4a573a273a2634263745382534253a5439672a3726372a362634276a1ba71a2719271a2616351425163214321213061203210b4a9b1977285847597a4ba94ba84a284b18484537453825342536372b172917271325132b2716051))).map Grid.toRows)
private def box12416_5_gram2_run32 : Option (Grid 12) := box12416_5_gram2_run32Rows.map Grid.ofRows
private theorem box12416_5_gram2_run32_eq : (box12416_5_gram2_run0.bind (run row12416Orientation.signs 32 0x92b8b297b2a692a67285987598b497a495a492a4a573a273a2634263745382534253a5439672a3726372a362634276a1ba71a2719271a2616351425163214321213061203210b4a9b1977285847597a4ba94ba84a284b18484537453825342536372b172917271325132b2716051)) = box12416_5_gram2_run32 := by decide +kernel

private def box12416_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_5_gram2_run32.bind (run row12416Orientation.signs 23 0x92b8b297b2a692a67285987598b497a495a492a4a573a273a2634263745382534253a5439672a3726372a3626342))).map Grid.toRows)
private def box12416_5_gram2_run64 : Option (Grid 12) := box12416_5_gram2_run64Rows.map Grid.ofRows
private theorem box12416_5_gram2_run64_eq : (box12416_5_gram2_run32.bind (run row12416Orientation.signs 23 0x92b8b297b2a692a67285987598b497a495a492a4a573a273a2634263745382534253a5439672a3726372a3626342)) = box12416_5_gram2_run64 := by decide +kernel

private theorem box12416_5_gram2_run : box12416_5_gram0_right.bind (run row12416Orientation.signs 87 0x92b8b297b2a692a67285987598b497a495a492a4a573a273a2634263745382534253a5439672a3726372a362634276a1ba71a2719271a2616351425163214321213061203210b4a9b1977285847597a4ba94ba84a284b18484537453825342536372b172917271325132b271605150316521742143215021713021306120321096ba65a9b4a97285ba94ba648253b17260725132703270818271425121303210b4a9ba94b184ba6481532153a571) = box12416_5_gram2_run64 :=
  run_from_eq row12416Orientation.signs 32 55 0x92b8b297b2a692a67285987598b497a495a492a4a573a273a2634263745382534253a5439672a3726372a362634276a1ba71a2719271a2616351425163214321213061203210b4a9b1977285847597a4ba94ba84a284b18484537453825342536372b172917271325132b271605150316521742143215021713021306120321096ba65a9b4a97285ba94ba648253b17260725132703270818271425121303210b4a9ba94b184ba6481532153a571 box12416_5_gram2_run0_eq (run_from_eq row12416Orientation.signs 32 23 0x92b8b297b2a692a67285987598b497a495a492a4a573a273a2634263745382534253a5439672a3726372a362634276a1ba71a2719271a2616351425163214321213061203210b4a9b1977285847597a4ba94ba84a284b18484537453825342536372b172917271325132b2716051 box12416_5_gram2_run32_eq (box12416_5_gram2_run64_eq))

def box12416_5_gram2 : Tree 12 := .close 87 0x92b8b297b2a692a67285987598b497a495a492a4a573a273a2634263745382534253a5439672a3726372a362634276a1ba71a2719271a2616351425163214321213061203210b4a9b1977285847597a4ba94ba84a284b18484537453825342536372b172917271325132b271605150316521742143215021713021306120321096ba65a9b4a97285ba94ba648253b17260725132703270818271425121303210b4a9ba94b184ba6481532153a571
private theorem box12416_5_gram2_checked : box12416_5_gram2.checkToFrom row12416Orientation.signs (fun _ => false) box12416_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box12416_5_gram2_run (by decide +kernel)

def box12416_5_gram0 : Tree 12 := .split 33 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94ba647081b4a9ba6492538143b4a943a892a75187937561a4ba64935442537053a372 1 5 (96035138096066) box12416_5_gram1 box12416_5_gram2
private theorem box12416_5_gram0_checked : box12416_5_gram0.checkToFrom row12416Orientation.signs (fun _ => false) box12416_5_start = true :=
  Tree.checkToFrom_split_eq box12416_5_gram0_run box12416_5_gram0_left_eq box12416_5_gram0_right_eq box12416_5_gram1_checked box12416_5_gram2_checked

def box12416_5 : CoherenceTree 12 := .box box12416_5_gram0

theorem box12416_5_checked : box12416_5.withAngles row12416Pattern row12416Orientation.signs row12416Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12416Pattern) (s := row12416Orientation.signs) (cuts := row12416Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12416_5_gram0)
    box12416_5_start_eq box12416_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
