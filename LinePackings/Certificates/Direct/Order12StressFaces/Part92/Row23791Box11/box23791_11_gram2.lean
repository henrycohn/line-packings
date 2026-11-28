module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box11.Bounds

/-! # Gram checks for row 23791 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram1_left.bind (run row23791Orientation.signs 31 0xa69760727062768187617180976080616152876198602160213076203210607270627690718097602160a072807260727062768187619750713076207320))).map Grid.toRows)
private def box23791_11_gram2_run0 : Option (Grid 12) := box23791_11_gram2_run0Rows.map Grid.ofRows
private theorem box23791_11_gram2_run0_eq : (box23791_11_gram1_left.bind (run row23791Orientation.signs 31 0xa69760727062768187617180976080616152876198602160213076203210607270627690718097602160a072807260727062768187619750713076207320)) = box23791_11_gram2_run0 := by decide +kernel

private theorem box23791_11_gram2_run : box23791_11_gram1_left.bind (run row23791Orientation.signs 31 0xa69760727062768187617180976080616152876198602160213076203210607270627690718097602160a072807260727062768187619750713076207320) = box23791_11_gram2_run0 :=
  box23791_11_gram2_run0_eq

private def box23791_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram2_run0 0 0 1 2 (87166695558776) false).map Grid.toRows)
private def box23791_11_gram2_left : Option (Grid 12) := box23791_11_gram2_leftRows.map Grid.ofRows
private theorem box23791_11_gram2_left_eq : splitChild? row23791Orientation.signs box23791_11_gram2_run0 0 0 1 2 (87166695558776) false = box23791_11_gram2_left := by decide +kernel

private def box23791_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram2_run0 0 0 1 2 (87166695558776) true).map Grid.toRows)
private def box23791_11_gram2_right : Option (Grid 12) := box23791_11_gram2_rightRows.map Grid.ofRows
private theorem box23791_11_gram2_right_eq : splitChild? row23791Orientation.signs box23791_11_gram2_run0 0 0 1 2 (87166695558776) true = box23791_11_gram2_right := by decide +kernel

private def box23791_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram2_left.bind (run row23791Orientation.signs 32 0x731071a991a79186a17671a4738270627681748071806180a697a176a182718284b17681876182618061a84171806180a8609760816021607620a697a297a076b184928370626052768182618061923184215021918071808470976021607620612042103210))).map Grid.toRows)
private def box23791_11_gram3_run0 : Option (Grid 12) := box23791_11_gram3_run0Rows.map Grid.ofRows
private theorem box23791_11_gram3_run0_eq : (box23791_11_gram2_left.bind (run row23791Orientation.signs 32 0x731071a991a79186a17671a4738270627681748071806180a697a176a182718284b17681876182618061a84171806180a8609760816021607620a697a297a076b184928370626052768182618061923184215021918071808470976021607620612042103210)) = box23791_11_gram3_run0 := by decide +kernel

private def box23791_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram3_run0.bind (run row23791Orientation.signs 19 0x731071a991a79186a17671a4738270627681748071806180a697a176a182718284b176818761))).map Grid.toRows)
private def box23791_11_gram3_run32 : Option (Grid 12) := box23791_11_gram3_run32Rows.map Grid.ofRows
private theorem box23791_11_gram3_run32_eq : (box23791_11_gram3_run0.bind (run row23791Orientation.signs 19 0x731071a991a79186a17671a4738270627681748071806180a697a176a182718284b176818761)) = box23791_11_gram3_run32 := by decide +kernel

private theorem box23791_11_gram3_run : box23791_11_gram2_left.bind (run row23791Orientation.signs 51 0x731071a991a79186a17671a4738270627681748071806180a697a176a182718284b17681876182618061a84171806180a8609760816021607620a697a297a076b184928370626052768182618061923184215021918071808470976021607620612042103210) = box23791_11_gram3_run32 :=
  run_from_eq row23791Orientation.signs 32 19 0x731071a991a79186a17671a4738270627681748071806180a697a176a182718284b17681876182618061a84171806180a8609760816021607620a697a297a076b184928370626052768182618061923184215021918071808470976021607620612042103210 box23791_11_gram3_run0_eq (box23791_11_gram3_run32_eq)

def box23791_11_gram3 : Tree 12 := .close 51 0x731071a991a79186a17671a4738270627681748071806180a697a176a182718284b17681876182618061a84171806180a8609760816021607620a697a297a076b184928370626052768182618061923184215021918071808470976021607620612042103210
private theorem box23791_11_gram3_checked : box23791_11_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram3_run (by decide +kernel)

private def box23791_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram2_right.bind (run row23791Orientation.signs 11 0x82616180816082108072615260525021213082103210))).map Grid.toRows)
private def box23791_11_gram4_run0 : Option (Grid 12) := box23791_11_gram4_run0Rows.map Grid.ofRows
private theorem box23791_11_gram4_run0_eq : (box23791_11_gram2_right.bind (run row23791Orientation.signs 11 0x82616180816082108072615260525021213082103210)) = box23791_11_gram4_run0 := by decide +kernel

private theorem box23791_11_gram4_run : box23791_11_gram2_right.bind (run row23791Orientation.signs 11 0x82616180816082108072615260525021213082103210) = box23791_11_gram4_run0 :=
  box23791_11_gram4_run0_eq

def box23791_11_gram4 : Tree 12 := .close 11 0x82616180816082108072615260525021213082103210
private theorem box23791_11_gram4_checked : box23791_11_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram4_run (by decide +kernel)

def box23791_11_gram2 : Tree 12 := .split 31 0xa69760727062768187617180976080616152876198602160213076203210607270627690718097602160a072807260727062768187619750713076207320 1 2 (87166695558776) box23791_11_gram3 box23791_11_gram4
theorem box23791_11_gram2_checked : box23791_11_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram2_run box23791_11_gram2_left_eq box23791_11_gram2_right_eq box23791_11_gram3_checked box23791_11_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
