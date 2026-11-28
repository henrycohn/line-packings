module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box03.Bounds

/-! # Gram checks for row 5620 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram0_right.bind (run row5620Orientation.signs 4 0x6032723021303210))).map Grid.toRows)
private def box5620_3_gram44_run0 : Option (Grid 12) := box5620_3_gram44_run0Rows.map Grid.ofRows
private theorem box5620_3_gram44_run0_eq : (box5620_3_gram0_right.bind (run row5620Orientation.signs 4 0x6032723021303210)) = box5620_3_gram44_run0 := by decide +kernel

private theorem box5620_3_gram44_run : box5620_3_gram0_right.bind (run row5620Orientation.signs 4 0x6032723021303210) = box5620_3_gram44_run0 :=
  box5620_3_gram44_run0_eq

private def box5620_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram44_run0 0 0 1 9 (105279960021136) false).map Grid.toRows)
private def box5620_3_gram44_left : Option (Grid 12) := box5620_3_gram44_leftRows.map Grid.ofRows
private theorem box5620_3_gram44_left_eq : splitChild? row5620Orientation.signs box5620_3_gram44_run0 0 0 1 9 (105279960021136) false = box5620_3_gram44_left := by decide +kernel

private def box5620_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram44_run0 0 0 1 9 (105279960021136) true).map Grid.toRows)
private def box5620_3_gram44_right : Option (Grid 12) := box5620_3_gram44_rightRows.map Grid.ofRows
private theorem box5620_3_gram44_right_eq : splitChild? row5620Orientation.signs box5620_3_gram44_run0 0 0 1 9 (105279960021136) true = box5620_3_gram44_right := by decide +kernel

private def box5620_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram44_left.bind (run row5620Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5620_3_gram45_run0 : Option (Grid 12) := box5620_3_gram45_run0Rows.map Grid.ofRows
private theorem box5620_3_gram45_run0_eq : (box5620_3_gram44_left.bind (run row5620Orientation.signs 1 0x9321)) = box5620_3_gram45_run0 := by decide +kernel

private theorem box5620_3_gram45_run : box5620_3_gram44_left.bind (run row5620Orientation.signs 1 0x9321) = box5620_3_gram45_run0 :=
  box5620_3_gram45_run0_eq

private def box5620_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram45_run0 0 0 3 9 (-129712868400371) false).map Grid.toRows)
private def box5620_3_gram45_left : Option (Grid 12) := box5620_3_gram45_leftRows.map Grid.ofRows
private theorem box5620_3_gram45_left_eq : splitChild? row5620Orientation.signs box5620_3_gram45_run0 0 0 3 9 (-129712868400371) false = box5620_3_gram45_left := by decide +kernel

private def box5620_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram45_run0 0 0 3 9 (-129712868400371) true).map Grid.toRows)
private def box5620_3_gram45_right : Option (Grid 12) := box5620_3_gram45_rightRows.map Grid.ofRows
private theorem box5620_3_gram45_right_eq : splitChild? row5620Orientation.signs box5620_3_gram45_run0 0 0 3 9 (-129712868400371) true = box5620_3_gram45_right := by decide +kernel

private def box5620_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram45_left.bind (run row5620Orientation.signs 2 0x90739843))).map Grid.toRows)
private def box5620_3_gram46_run0 : Option (Grid 12) := box5620_3_gram46_run0Rows.map Grid.ofRows
private theorem box5620_3_gram46_run0_eq : (box5620_3_gram45_left.bind (run row5620Orientation.signs 2 0x90739843)) = box5620_3_gram46_run0 := by decide +kernel

private theorem box5620_3_gram46_run : box5620_3_gram45_left.bind (run row5620Orientation.signs 2 0x90739843) = box5620_3_gram46_run0 :=
  box5620_3_gram46_run0_eq

private def box5620_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram46_run0 0 0 7 9 (-63937605559043) false).map Grid.toRows)
private def box5620_3_gram46_left : Option (Grid 12) := box5620_3_gram46_leftRows.map Grid.ofRows
private theorem box5620_3_gram46_left_eq : splitChild? row5620Orientation.signs box5620_3_gram46_run0 0 0 7 9 (-63937605559043) false = box5620_3_gram46_left := by decide +kernel

private def box5620_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram46_run0 0 0 7 9 (-63937605559043) true).map Grid.toRows)
private def box5620_3_gram46_right : Option (Grid 12) := box5620_3_gram46_rightRows.map Grid.ofRows
private theorem box5620_3_gram46_right_eq : splitChild? row5620Orientation.signs box5620_3_gram46_run0 0 0 7 9 (-63937605559043) true = box5620_3_gram46_right := by decide +kernel

private theorem box5620_3_gram47_run : box5620_3_gram46_left.bind (run row5620Orientation.signs 0 0x0) = box5620_3_gram46_left :=
  run_from_zero row5620Orientation.signs 0 box5620_3_gram46_left

private def box5620_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram46_left 0 0 1 9 (61054112588889) false).map Grid.toRows)
private def box5620_3_gram47_left : Option (Grid 12) := box5620_3_gram47_leftRows.map Grid.ofRows
private theorem box5620_3_gram47_left_eq : splitChild? row5620Orientation.signs box5620_3_gram46_left 0 0 1 9 (61054112588889) false = box5620_3_gram47_left := by decide +kernel

private def box5620_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram46_left 0 0 1 9 (61054112588889) true).map Grid.toRows)
private def box5620_3_gram47_right : Option (Grid 12) := box5620_3_gram47_rightRows.map Grid.ofRows
private theorem box5620_3_gram47_right_eq : splitChild? row5620Orientation.signs box5620_3_gram46_left 0 0 1 9 (61054112588889) true = box5620_3_gram47_right := by decide +kernel

private theorem box5620_3_gram48_run : box5620_3_gram47_left.bind (run row5620Orientation.signs 0 0x0) = box5620_3_gram47_left :=
  run_from_zero row5620Orientation.signs 0 box5620_3_gram47_left

private def box5620_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram47_left 0 0 3 9 (-167489247583308) false).map Grid.toRows)
private def box5620_3_gram48_left : Option (Grid 12) := box5620_3_gram48_leftRows.map Grid.ofRows
private theorem box5620_3_gram48_left_eq : splitChild? row5620Orientation.signs box5620_3_gram47_left 0 0 3 9 (-167489247583308) false = box5620_3_gram48_left := by decide +kernel

private def box5620_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram47_left 0 0 3 9 (-167489247583308) true).map Grid.toRows)
private def box5620_3_gram48_right : Option (Grid 12) := box5620_3_gram48_rightRows.map Grid.ofRows
private theorem box5620_3_gram48_right_eq : splitChild? row5620Orientation.signs box5620_3_gram47_left 0 0 3 9 (-167489247583308) true = box5620_3_gram48_right := by decide +kernel

private def box5620_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram48_left.bind (run row5620Orientation.signs 6 0xa173a3977196769390739063))).map Grid.toRows)
private def box5620_3_gram49_run0 : Option (Grid 12) := box5620_3_gram49_run0Rows.map Grid.ofRows
private theorem box5620_3_gram49_run0_eq : (box5620_3_gram48_left.bind (run row5620Orientation.signs 6 0xa173a3977196769390739063)) = box5620_3_gram49_run0 := by decide +kernel

private theorem box5620_3_gram49_run : box5620_3_gram48_left.bind (run row5620Orientation.signs 6 0xa173a3977196769390739063) = box5620_3_gram49_run0 :=
  box5620_3_gram49_run0_eq

private def box5620_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram49_run0 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5620_3_gram49_left : Option (Grid 12) := box5620_3_gram49_leftRows.map Grid.ofRows
private theorem box5620_3_gram49_left_eq : splitChild? row5620Orientation.signs box5620_3_gram49_run0 0 0 1 9 (38941188872765) false = box5620_3_gram49_left := by decide +kernel

private def box5620_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram49_run0 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5620_3_gram49_right : Option (Grid 12) := box5620_3_gram49_rightRows.map Grid.ofRows
private theorem box5620_3_gram49_right_eq : splitChild? row5620Orientation.signs box5620_3_gram49_run0 0 0 1 9 (38941188872765) true = box5620_3_gram49_right := by decide +kernel

private def box5620_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram49_left.bind (run row5620Orientation.signs 8 0x72a575907290907695a250927691a29192612190))).map Grid.toRows)
private def box5620_3_gram50_run0 : Option (Grid 12) := box5620_3_gram50_run0Rows.map Grid.ofRows
private theorem box5620_3_gram50_run0_eq : (box5620_3_gram49_left.bind (run row5620Orientation.signs 8 0x72a575907290907695a250927691a29192612190)) = box5620_3_gram50_run0 := by decide +kernel

private def box5620_3_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram50_run0.bind (run row5620Orientation.signs 2 0x72a57590))).map Grid.toRows)
private def box5620_3_gram50_run8 : Option (Grid 12) := box5620_3_gram50_run8Rows.map Grid.ofRows
private theorem box5620_3_gram50_run8_eq : (box5620_3_gram50_run0.bind (run row5620Orientation.signs 2 0x72a57590)) = box5620_3_gram50_run8 := by decide +kernel

private theorem box5620_3_gram50_run : box5620_3_gram49_left.bind (run row5620Orientation.signs 10 0x72a575907290907695a250927691a29192612190) = box5620_3_gram50_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x72a575907290907695a250927691a29192612190 box5620_3_gram50_run0_eq (box5620_3_gram50_run8_eq)

def box5620_3_gram50 : Tree 12 := .close 10 0x72a575907290907695a250927691a29192612190
private theorem box5620_3_gram50_checked : box5620_3_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram49_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram50_run (by decide +kernel)

private def box5620_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram49_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_3_gram51_run0 : Option (Grid 12) := box5620_3_gram51_run0Rows.map Grid.ofRows
private theorem box5620_3_gram51_run0_eq : (box5620_3_gram49_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_3_gram51_run0 := by decide +kernel

private theorem box5620_3_gram51_run : box5620_3_gram49_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_3_gram51_run0 :=
  box5620_3_gram51_run0_eq

def box5620_3_gram51 : Tree 12 := .close 1 0x9031
private theorem box5620_3_gram51_checked : box5620_3_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram49_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram51_run (by decide +kernel)

def box5620_3_gram49 : Tree 12 := .split 6 0xa173a3977196769390739063 1 9 (38941188872765) box5620_3_gram50 box5620_3_gram51
private theorem box5620_3_gram49_checked : box5620_3_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram48_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram49_run box5620_3_gram49_left_eq box5620_3_gram49_right_eq box5620_3_gram50_checked box5620_3_gram51_checked

private def box5620_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram48_right.bind (run row5620Orientation.signs 5 0xa697a397719676939063))).map Grid.toRows)
private def box5620_3_gram52_run0 : Option (Grid 12) := box5620_3_gram52_run0Rows.map Grid.ofRows
private theorem box5620_3_gram52_run0_eq : (box5620_3_gram48_right.bind (run row5620Orientation.signs 5 0xa697a397719676939063)) = box5620_3_gram52_run0 := by decide +kernel

private theorem box5620_3_gram52_run : box5620_3_gram48_right.bind (run row5620Orientation.signs 5 0xa697a397719676939063) = box5620_3_gram52_run0 :=
  box5620_3_gram52_run0_eq

private def box5620_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram52_run0 0 0 7 9 (-87492275760244) false).map Grid.toRows)
private def box5620_3_gram52_left : Option (Grid 12) := box5620_3_gram52_leftRows.map Grid.ofRows
private theorem box5620_3_gram52_left_eq : splitChild? row5620Orientation.signs box5620_3_gram52_run0 0 0 7 9 (-87492275760244) false = box5620_3_gram52_left := by decide +kernel

private def box5620_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram52_run0 0 0 7 9 (-87492275760244) true).map Grid.toRows)
private def box5620_3_gram52_right : Option (Grid 12) := box5620_3_gram52_rightRows.map Grid.ofRows
private theorem box5620_3_gram52_right_eq : splitChild? row5620Orientation.signs box5620_3_gram52_run0 0 0 7 9 (-87492275760244) true = box5620_3_gram52_right := by decide +kernel

private def box5620_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram52_left.bind (run row5620Orientation.signs 3 0xa173a063a397))).map Grid.toRows)
private def box5620_3_gram53_run0 : Option (Grid 12) := box5620_3_gram53_run0Rows.map Grid.ofRows
private theorem box5620_3_gram53_run0_eq : (box5620_3_gram52_left.bind (run row5620Orientation.signs 3 0xa173a063a397)) = box5620_3_gram53_run0 := by decide +kernel

private theorem box5620_3_gram53_run : box5620_3_gram52_left.bind (run row5620Orientation.signs 3 0xa173a063a397) = box5620_3_gram53_run0 :=
  box5620_3_gram53_run0_eq

private def box5620_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram53_run0 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5620_3_gram53_left : Option (Grid 12) := box5620_3_gram53_leftRows.map Grid.ofRows
private theorem box5620_3_gram53_left_eq : splitChild? row5620Orientation.signs box5620_3_gram53_run0 0 0 1 9 (38941188872765) false = box5620_3_gram53_left := by decide +kernel

private def box5620_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram53_run0 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5620_3_gram53_right : Option (Grid 12) := box5620_3_gram53_rightRows.map Grid.ofRows
private theorem box5620_3_gram53_right_eq : splitChild? row5620Orientation.signs box5620_3_gram53_run0 0 0 1 9 (38941188872765) true = box5620_3_gram53_right := by decide +kernel

private def box5620_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram53_left.bind (run row5620Orientation.signs 8 0xa27575a27592a29172917590219072a9a197a295a17395a250a2a291926171902190))).map Grid.toRows)
private def box5620_3_gram54_run0 : Option (Grid 12) := box5620_3_gram54_run0Rows.map Grid.ofRows
private theorem box5620_3_gram54_run0_eq : (box5620_3_gram53_left.bind (run row5620Orientation.signs 8 0xa27575a27592a29172917590219072a9a197a295a17395a250a2a291926171902190)) = box5620_3_gram54_run0 := by decide +kernel

private def box5620_3_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram54_run0.bind (run row5620Orientation.signs 8 0xa27575a27592a29172917590219072a9a197))).map Grid.toRows)
private def box5620_3_gram54_run8 : Option (Grid 12) := box5620_3_gram54_run8Rows.map Grid.ofRows
private theorem box5620_3_gram54_run8_eq : (box5620_3_gram54_run0.bind (run row5620Orientation.signs 8 0xa27575a27592a29172917590219072a9a197)) = box5620_3_gram54_run8 := by decide +kernel

private def box5620_3_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram54_run8.bind (run row5620Orientation.signs 1 0xa275))).map Grid.toRows)
private def box5620_3_gram54_run16 : Option (Grid 12) := box5620_3_gram54_run16Rows.map Grid.ofRows
private theorem box5620_3_gram54_run16_eq : (box5620_3_gram54_run8.bind (run row5620Orientation.signs 1 0xa275)) = box5620_3_gram54_run16 := by decide +kernel

private theorem box5620_3_gram54_run : box5620_3_gram53_left.bind (run row5620Orientation.signs 17 0xa27575a27592a29172917590219072a9a197a295a17395a250a2a291926171902190) = box5620_3_gram54_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0xa27575a27592a29172917590219072a9a197a295a17395a250a2a291926171902190 box5620_3_gram54_run0_eq (run_from_eq row5620Orientation.signs 8 1 0xa27575a27592a29172917590219072a9a197 box5620_3_gram54_run8_eq (box5620_3_gram54_run16_eq))

def box5620_3_gram54 : Tree 12 := .close 17 0xa27575a27592a29172917590219072a9a197a295a17395a250a2a291926171902190
private theorem box5620_3_gram54_checked : box5620_3_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram53_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram54_run (by decide +kernel)

private def box5620_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram53_right.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a2918291984192868194816298328291984181948162983282919841819481629832829198418162983282918194983282918194))).map Grid.toRows)
private def box5620_3_gram55_run0 : Option (Grid 12) := box5620_3_gram55_run0Rows.map Grid.ofRows
private theorem box5620_3_gram55_run0_eq : (box5620_3_gram53_right.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a2918291984192868194816298328291984181948162983282919841819481629832829198418162983282918194983282918194)) = box5620_3_gram55_run0 := by decide +kernel

private def box5620_3_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram55_run0.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a29182919841928681948162983282919841819481629832829198418194816298328291))).map Grid.toRows)
private def box5620_3_gram55_run8 : Option (Grid 12) := box5620_3_gram55_run8Rows.map Grid.ofRows
private theorem box5620_3_gram55_run8_eq : (box5620_3_gram55_run0.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a29182919841928681948162983282919841819481629832829198418194816298328291)) = box5620_3_gram55_run8 := by decide +kernel

private def box5620_3_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram55_run8.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a291829198419286819481629832829198418194))).map Grid.toRows)
private def box5620_3_gram55_run16 : Option (Grid 12) := box5620_3_gram55_run16Rows.map Grid.ofRows
private theorem box5620_3_gram55_run16_eq : (box5620_3_gram55_run8.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a291829198419286819481629832829198418194)) = box5620_3_gram55_run16 := by decide +kernel

private def box5620_3_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram55_run16.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a2918291))).map Grid.toRows)
private def box5620_3_gram55_run24 : Option (Grid 12) := box5620_3_gram55_run24Rows.map Grid.ofRows
private theorem box5620_3_gram55_run24_eq : (box5620_3_gram55_run16.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a2918291)) = box5620_3_gram55_run24 := by decide +kernel

private def box5620_3_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram55_run24.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a29182919841928681948162983282919841))).map Grid.toRows)
private def box5620_3_gram55_run32 : Option (Grid 12) := box5620_3_gram55_run32Rows.map Grid.ofRows
private theorem box5620_3_gram55_run32_eq : (box5620_3_gram55_run24.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a29182919841928681948162983282919841)) = box5620_3_gram55_run32 := by decide +kernel

private def box5620_3_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram55_run32.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291))).map Grid.toRows)
private def box5620_3_gram55_run40 : Option (Grid 12) := box5620_3_gram55_run40Rows.map Grid.ofRows
private theorem box5620_3_gram55_run40_eq : (box5620_3_gram55_run32.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291)) = box5620_3_gram55_run40 := by decide +kernel

private def box5620_3_gram55_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram55_run40.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a291829198413210928681948162983282913261))).map Grid.toRows)
private def box5620_3_gram55_run48 : Option (Grid 12) := box5620_3_gram55_run48Rows.map Grid.ofRows
private theorem box5620_3_gram55_run48_eq : (box5620_3_gram55_run40.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a291829198413210928681948162983282913261)) = box5620_3_gram55_run48 := by decide +kernel

private def box5620_3_gram55_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram55_run48.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a2918291))).map Grid.toRows)
private def box5620_3_gram55_run56 : Option (Grid 12) := box5620_3_gram55_run56Rows.map Grid.ofRows
private theorem box5620_3_gram55_run56_eq : (box5620_3_gram55_run48.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a2918291)) = box5620_3_gram55_run56 := by decide +kernel

private def box5620_3_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram55_run56.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a291829198412190))).map Grid.toRows)
private def box5620_3_gram55_run64 : Option (Grid 12) := box5620_3_gram55_run64Rows.map Grid.ofRows
private theorem box5620_3_gram55_run64_eq : (box5620_3_gram55_run56.bind (run row5620Orientation.signs 8 0x83969286a295819495a281629832a291829198412190)) = box5620_3_gram55_run64 := by decide +kernel

private def box5620_3_gram55_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram55_run64.bind (run row5620Orientation.signs 3 0x83969286a295))).map Grid.toRows)
private def box5620_3_gram55_run72 : Option (Grid 12) := box5620_3_gram55_run72Rows.map Grid.ofRows
private theorem box5620_3_gram55_run72_eq : (box5620_3_gram55_run64.bind (run row5620Orientation.signs 3 0x83969286a295)) = box5620_3_gram55_run72 := by decide +kernel

private theorem box5620_3_gram55_run : box5620_3_gram53_right.bind (run row5620Orientation.signs 75 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a2918291984192868194816298328291984181948162983282919841819481629832829198418162983282918194983282918194) = box5620_3_gram55_run72 :=
  run_from_eq row5620Orientation.signs 8 67 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a2918291984192868194816298328291984181948162983282919841819481629832829198418162983282918194983282918194 box5620_3_gram55_run0_eq (run_from_eq row5620Orientation.signs 8 59 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a29182919841928681948162983282919841819481629832829198418194816298328291 box5620_3_gram55_run8_eq (run_from_eq row5620Orientation.signs 8 51 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a291829198419286819481629832829198418194 box5620_3_gram55_run16_eq (run_from_eq row5620Orientation.signs 8 43 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a2918291 box5620_3_gram55_run24_eq (run_from_eq row5620Orientation.signs 8 35 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a29182919841928681948162983282919841 box5620_3_gram55_run32_eq (run_from_eq row5620Orientation.signs 8 27 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291 box5620_3_gram55_run40_eq (run_from_eq row5620Orientation.signs 8 19 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a291829198413210928681948162983282913261 box5620_3_gram55_run48_eq (run_from_eq row5620Orientation.signs 8 11 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a2918291 box5620_3_gram55_run56_eq (run_from_eq row5620Orientation.signs 8 3 0x83969286a295819495a281629832a291829198412190 box5620_3_gram55_run64_eq (box5620_3_gram55_run72_eq)))))))))

private def box5620_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram55_run72 0 0 3 9 (-148601057991840) false).map Grid.toRows)
private def box5620_3_gram55_left : Option (Grid 12) := box5620_3_gram55_leftRows.map Grid.ofRows
private theorem box5620_3_gram55_left_eq : splitChild? row5620Orientation.signs box5620_3_gram55_run72 0 0 3 9 (-148601057991840) false = box5620_3_gram55_left := by decide +kernel

private def box5620_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram55_run72 0 0 3 9 (-148601057991840) true).map Grid.toRows)
private def box5620_3_gram55_right : Option (Grid 12) := box5620_3_gram55_rightRows.map Grid.ofRows
private theorem box5620_3_gram55_right_eq : splitChild? row5620Orientation.signs box5620_3_gram55_run72 0 0 3 9 (-148601057991840) true = box5620_3_gram55_right := by decide +kernel

private def box5620_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram55_left.bind (run row5620Orientation.signs 8 0x321032a7a29772a521944283829142917590729042902190a397839692869073906398435062439140919031))).map Grid.toRows)
private def box5620_3_gram56_run0 : Option (Grid 12) := box5620_3_gram56_run0Rows.map Grid.ofRows
private theorem box5620_3_gram56_run0_eq : (box5620_3_gram55_left.bind (run row5620Orientation.signs 8 0x321032a7a29772a521944283829142917590729042902190a397839692869073906398435062439140919031)) = box5620_3_gram56_run0 := by decide +kernel

private def box5620_3_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram56_run0.bind (run row5620Orientation.signs 8 0x321032a7a29772a521944283829142917590729042902190a3978396))).map Grid.toRows)
private def box5620_3_gram56_run8 : Option (Grid 12) := box5620_3_gram56_run8Rows.map Grid.ofRows
private theorem box5620_3_gram56_run8_eq : (box5620_3_gram56_run0.bind (run row5620Orientation.signs 8 0x321032a7a29772a521944283829142917590729042902190a3978396)) = box5620_3_gram56_run8 := by decide +kernel

private def box5620_3_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram56_run8.bind (run row5620Orientation.signs 6 0x321032a7a29772a521944283))).map Grid.toRows)
private def box5620_3_gram56_run16 : Option (Grid 12) := box5620_3_gram56_run16Rows.map Grid.ofRows
private theorem box5620_3_gram56_run16_eq : (box5620_3_gram56_run8.bind (run row5620Orientation.signs 6 0x321032a7a29772a521944283)) = box5620_3_gram56_run16 := by decide +kernel

private theorem box5620_3_gram56_run : box5620_3_gram55_left.bind (run row5620Orientation.signs 22 0x321032a7a29772a521944283829142917590729042902190a397839692869073906398435062439140919031) = box5620_3_gram56_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x321032a7a29772a521944283829142917590729042902190a397839692869073906398435062439140919031 box5620_3_gram56_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x321032a7a29772a521944283829142917590729042902190a3978396 box5620_3_gram56_run8_eq (box5620_3_gram56_run16_eq))

def box5620_3_gram56 : Tree 12 := .close 22 0x321032a7a29772a521944283829142917590729042902190a397839692869073906398435062439140919031
private theorem box5620_3_gram56_checked : box5620_3_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram56_run (by decide +kernel)

private def box5620_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram55_right.bind (run row5620Orientation.signs 8 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a29182919841803198217590813021303210a39783963296928681948293906395a28062506298326032a291829132619841803121903210))).map Grid.toRows)
private def box5620_3_gram57_run0 : Option (Grid 12) := box5620_3_gram57_run0Rows.map Grid.ofRows
private theorem box5620_3_gram57_run0_eq : (box5620_3_gram55_right.bind (run row5620Orientation.signs 8 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a29182919841803198217590813021303210a39783963296928681948293906395a28062506298326032a291829132619841803121903210)) = box5620_3_gram57_run0 := by decide +kernel

private def box5620_3_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram57_run0.bind (run row5620Orientation.signs 8 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a29182919841803198217590813021303210a39783963296928681948293906395a2806250629832))).map Grid.toRows)
private def box5620_3_gram57_run8 : Option (Grid 12) := box5620_3_gram57_run8Rows.map Grid.ofRows
private theorem box5620_3_gram57_run8_eq : (box5620_3_gram57_run0.bind (run row5620Orientation.signs 8 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a29182919841803198217590813021303210a39783963296928681948293906395a2806250629832)) = box5620_3_gram57_run8 := by decide +kernel

private def box5620_3_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram57_run8.bind (run row5620Orientation.signs 8 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a29182919841803198217590813021303210a39783963296))).map Grid.toRows)
private def box5620_3_gram57_run16 : Option (Grid 12) := box5620_3_gram57_run16Rows.map Grid.ofRows
private theorem box5620_3_gram57_run16_eq : (box5620_3_gram57_run8.bind (run row5620Orientation.signs 8 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a29182919841803198217590813021303210a39783963296)) = box5620_3_gram57_run16 := by decide +kernel

private def box5620_3_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram57_run16.bind (run row5620Orientation.signs 8 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a291829198418031))).map Grid.toRows)
private def box5620_3_gram57_run24 : Option (Grid 12) := box5620_3_gram57_run24Rows.map Grid.ofRows
private theorem box5620_3_gram57_run24_eq : (box5620_3_gram57_run16.bind (run row5620Orientation.signs 8 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a291829198418031)) = box5620_3_gram57_run24 := by decide +kernel

private def box5620_3_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram57_run24.bind (run row5620Orientation.signs 8 0x92819841982181302130321032978396928672a5a2958194))).map Grid.toRows)
private def box5620_3_gram57_run32 : Option (Grid 12) := box5620_3_gram57_run32Rows.map Grid.ofRows
private theorem box5620_3_gram57_run32_eq : (box5620_3_gram57_run24.bind (run row5620Orientation.signs 8 0x92819841982181302130321032978396928672a5a2958194)) = box5620_3_gram57_run32 := by decide +kernel

private def box5620_3_gram57_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram57_run32.bind (run row5620Orientation.signs 4 0x9281984198218130))).map Grid.toRows)
private def box5620_3_gram57_run40 : Option (Grid 12) := box5620_3_gram57_run40Rows.map Grid.ofRows
private theorem box5620_3_gram57_run40_eq : (box5620_3_gram57_run32.bind (run row5620Orientation.signs 4 0x9281984198218130)) = box5620_3_gram57_run40 := by decide +kernel

private theorem box5620_3_gram57_run : box5620_3_gram55_right.bind (run row5620Orientation.signs 44 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a29182919841803198217590813021303210a39783963296928681948293906395a28062506298326032a291829132619841803121903210) = box5620_3_gram57_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a29182919841803198217590813021303210a39783963296928681948293906395a28062506298326032a291829132619841803121903210 box5620_3_gram57_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a29182919841803198217590813021303210a39783963296928681948293906395a2806250629832 box5620_3_gram57_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a29182919841803198217590813021303210a39783963296 box5620_3_gram57_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a291829198418031 box5620_3_gram57_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x92819841982181302130321032978396928672a5a2958194 box5620_3_gram57_run32_eq (box5620_3_gram57_run40_eq)))))

def box5620_3_gram57 : Tree 12 := .close 44 0x92819841982181302130321032978396928672a5a2958194a293729395a28062a29182919841803198217590813021303210a39783963296928681948293906395a28062506298326032a291829132619841803121903210
private theorem box5620_3_gram57_checked : box5620_3_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram57_run (by decide +kernel)

def box5620_3_gram55 : Tree 12 := .split 75 0x83969286a295819495a281629832a2918291984121909286a295819495a281629832a29182919841321092868194816298328291326198419286a295819495a281629832a291829198419286819481629832829198419286a295819495a281629832a2918291984192868194816298328291984181948162983282919841819481629832829198418162983282918194983282918194 3 9 (-148601057991840) box5620_3_gram56 box5620_3_gram57
private theorem box5620_3_gram55_checked : box5620_3_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram53_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram55_run box5620_3_gram55_left_eq box5620_3_gram55_right_eq box5620_3_gram56_checked box5620_3_gram57_checked

def box5620_3_gram53 : Tree 12 := .split 3 0xa173a063a397 1 9 (38941188872765) box5620_3_gram54 box5620_3_gram55
private theorem box5620_3_gram53_checked : box5620_3_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram52_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram53_run box5620_3_gram53_left_eq box5620_3_gram53_right_eq box5620_3_gram54_checked box5620_3_gram55_checked

private def box5620_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram52_right.bind (run row5620Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a29192612190a3976097a1767693a1739073))).map Grid.toRows)
private def box5620_3_gram58_run0 : Option (Grid 12) := box5620_3_gram58_run0Rows.map Grid.ofRows
private theorem box5620_3_gram58_run0_eq : (box5620_3_gram52_right.bind (run row5620Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a29192612190a3976097a1767693a1739073)) = box5620_3_gram58_run0 := by decide +kernel

private def box5620_3_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram58_run0.bind (run row5620Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a291))).map Grid.toRows)
private def box5620_3_gram58_run8 : Option (Grid 12) := box5620_3_gram58_run8Rows.map Grid.ofRows
private theorem box5620_3_gram58_run8_eq : (box5620_3_gram58_run0.bind (run row5620Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a291)) = box5620_3_gram58_run8 := by decide +kernel

private def box5620_3_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram58_run8.bind (run row5620Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2))).map Grid.toRows)
private def box5620_3_gram58_run16 : Option (Grid 12) := box5620_3_gram58_run16Rows.map Grid.ofRows
private theorem box5620_3_gram58_run16_eq : (box5620_3_gram58_run8.bind (run row5620Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2)) = box5620_3_gram58_run16 := by decide +kernel

private def box5620_3_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram58_run16.bind (run row5620Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590))).map Grid.toRows)
private def box5620_3_gram58_run24 : Option (Grid 12) := box5620_3_gram58_run24Rows.map Grid.ofRows
private theorem box5620_3_gram58_run24_eq : (box5620_3_gram58_run16.bind (run row5620Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590)) = box5620_3_gram58_run24 := by decide +kernel

private def box5620_3_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram58_run24.bind (run row5620Orientation.signs 4 0x312032a7219772a5))).map Grid.toRows)
private def box5620_3_gram58_run32 : Option (Grid 12) := box5620_3_gram58_run32Rows.map Grid.ofRows
private theorem box5620_3_gram58_run32_eq : (box5620_3_gram58_run24.bind (run row5620Orientation.signs 4 0x312032a7219772a5)) = box5620_3_gram58_run32 := by decide +kernel

private theorem box5620_3_gram58_run : box5620_3_gram52_right.bind (run row5620Orientation.signs 36 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a29192612190a3976097a1767693a1739073) = box5620_3_gram58_run32 :=
  run_from_eq row5620Orientation.signs 8 28 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a29192612190a3976097a1767693a1739073 box5620_3_gram58_run0_eq (run_from_eq row5620Orientation.signs 8 20 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a291 box5620_3_gram58_run8_eq (run_from_eq row5620Orientation.signs 8 12 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2 box5620_3_gram58_run16_eq (run_from_eq row5620Orientation.signs 8 4 0x312032a7219772a5a29595a27590a29772a5a29595a27590 box5620_3_gram58_run24_eq (box5620_3_gram58_run32_eq))))

def box5620_3_gram58 : Tree 12 := .close 36 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a29192612190a3976097a1767693a1739073
private theorem box5620_3_gram58_checked : box5620_3_gram58.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram58_run (by decide +kernel)

def box5620_3_gram52 : Tree 12 := .split 5 0xa697a397719676939063 7 9 (-87492275760244) box5620_3_gram53 box5620_3_gram58
private theorem box5620_3_gram52_checked : box5620_3_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram48_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram52_run box5620_3_gram52_left_eq box5620_3_gram52_right_eq box5620_3_gram53_checked box5620_3_gram58_checked

def box5620_3_gram48 : Tree 12 := .split 0 0x0 3 9 (-167489247583308) box5620_3_gram49 box5620_3_gram52
private theorem box5620_3_gram48_checked : box5620_3_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram47_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram48_run box5620_3_gram48_left_eq box5620_3_gram48_right_eq box5620_3_gram49_checked box5620_3_gram52_checked

private def box5620_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram47_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194))).map Grid.toRows)
private def box5620_3_gram59_run0 : Option (Grid 12) := box5620_3_gram59_run0Rows.map Grid.ofRows
private theorem box5620_3_gram59_run0_eq : (box5620_3_gram47_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194)) = box5620_3_gram59_run0 := by decide +kernel

private theorem box5620_3_gram59_run : box5620_3_gram47_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194) = box5620_3_gram59_run0 :=
  box5620_3_gram59_run0_eq

def box5620_3_gram59 : Tree 12 := .close 7 0x3210218681949821816282918194
private theorem box5620_3_gram59_checked : box5620_3_gram59.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram59_run (by decide +kernel)

def box5620_3_gram47 : Tree 12 := .split 0 0x0 1 9 (61054112588889) box5620_3_gram48 box5620_3_gram59
private theorem box5620_3_gram47_checked : box5620_3_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram46_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram47_run box5620_3_gram47_left_eq box5620_3_gram47_right_eq box5620_3_gram48_checked box5620_3_gram59_checked

private def box5620_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram46_right.bind (run row5620Orientation.signs 8 0x7693937676939063a397937676939073))).map Grid.toRows)
private def box5620_3_gram60_run0 : Option (Grid 12) := box5620_3_gram60_run0Rows.map Grid.ofRows
private theorem box5620_3_gram60_run0_eq : (box5620_3_gram46_right.bind (run row5620Orientation.signs 8 0x7693937676939063a397937676939073)) = box5620_3_gram60_run0 := by decide +kernel

private theorem box5620_3_gram60_run : box5620_3_gram46_right.bind (run row5620Orientation.signs 8 0x7693937676939063a397937676939073) = box5620_3_gram60_run0 :=
  box5620_3_gram60_run0_eq

private def box5620_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram60_run0 0 0 1 9 (61054112588889) false).map Grid.toRows)
private def box5620_3_gram60_left : Option (Grid 12) := box5620_3_gram60_leftRows.map Grid.ofRows
private theorem box5620_3_gram60_left_eq : splitChild? row5620Orientation.signs box5620_3_gram60_run0 0 0 1 9 (61054112588889) false = box5620_3_gram60_left := by decide +kernel

private def box5620_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram60_run0 0 0 1 9 (61054112588889) true).map Grid.toRows)
private def box5620_3_gram60_right : Option (Grid 12) := box5620_3_gram60_rightRows.map Grid.ofRows
private theorem box5620_3_gram60_right_eq : splitChild? row5620Orientation.signs box5620_3_gram60_run0 0 0 1 9 (61054112588889) true = box5620_3_gram60_right := by decide +kernel

private def box5620_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram60_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a29197619261603165a7a6976197a173769197617190))).map Grid.toRows)
private def box5620_3_gram61_run0 : Option (Grid 12) := box5620_3_gram61_run0Rows.map Grid.ofRows
private theorem box5620_3_gram61_run0_eq : (box5620_3_gram60_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a29197619261603165a7a6976197a173769197617190)) = box5620_3_gram61_run0 := by decide +kernel

private def box5620_3_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram61_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a29197619261))).map Grid.toRows)
private def box5620_3_gram61_run8 : Option (Grid 12) := box5620_3_gram61_run8Rows.map Grid.ofRows
private theorem box5620_3_gram61_run8_eq : (box5620_3_gram61_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a29197619261)) = box5620_3_gram61_run8 := by decide +kernel

private def box5620_3_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram61_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2919261759072902190a176))).map Grid.toRows)
private def box5620_3_gram61_run16 : Option (Grid 12) := box5620_3_gram61_run16Rows.map Grid.ofRows
private theorem box5620_3_gram61_run16_eq : (box5620_3_gram61_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2919261759072902190a176)) = box5620_3_gram61_run16 := by decide +kernel

private def box5620_3_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram61_run16.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_3_gram61_run24 : Option (Grid 12) := box5620_3_gram61_run24Rows.map Grid.ofRows
private theorem box5620_3_gram61_run24_eq : (box5620_3_gram61_run16.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_3_gram61_run24 := by decide +kernel

private theorem box5620_3_gram61_run : box5620_3_gram60_left.bind (run row5620Orientation.signs 25 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a29197619261603165a7a6976197a173769197617190) = box5620_3_gram61_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a29197619261603165a7a6976197a173769197617190 box5620_3_gram61_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a29197619261 box5620_3_gram61_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x72a5a29595a2a2919261759072902190a176 box5620_3_gram61_run16_eq (box5620_3_gram61_run24_eq)))

def box5620_3_gram61 : Tree 12 := .close 25 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a29197619261603165a7a6976197a173769197617190
private theorem box5620_3_gram61_checked : box5620_3_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram60_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram61_run (by decide +kernel)

private def box5620_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram60_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194))).map Grid.toRows)
private def box5620_3_gram62_run0 : Option (Grid 12) := box5620_3_gram62_run0Rows.map Grid.ofRows
private theorem box5620_3_gram62_run0_eq : (box5620_3_gram60_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194)) = box5620_3_gram62_run0 := by decide +kernel

private theorem box5620_3_gram62_run : box5620_3_gram60_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194) = box5620_3_gram62_run0 :=
  box5620_3_gram62_run0_eq

def box5620_3_gram62 : Tree 12 := .close 7 0x3210218681949821816282918194
private theorem box5620_3_gram62_checked : box5620_3_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram60_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram62_run (by decide +kernel)

def box5620_3_gram60 : Tree 12 := .split 8 0x7693937676939063a397937676939073 1 9 (61054112588889) box5620_3_gram61 box5620_3_gram62
private theorem box5620_3_gram60_checked : box5620_3_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram46_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram60_run box5620_3_gram60_left_eq box5620_3_gram60_right_eq box5620_3_gram61_checked box5620_3_gram62_checked

def box5620_3_gram46 : Tree 12 := .split 2 0x90739843 7 9 (-63937605559043) box5620_3_gram47 box5620_3_gram60
private theorem box5620_3_gram46_checked : box5620_3_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram45_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram46_run box5620_3_gram46_left_eq box5620_3_gram46_right_eq box5620_3_gram47_checked box5620_3_gram60_checked

private def box5620_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram45_right.bind (run row5620Orientation.signs 8 0x321032969286218681949832913282919841932121303210819491848162983291329321213032968293))).map Grid.toRows)
private def box5620_3_gram63_run0 : Option (Grid 12) := box5620_3_gram63_run0Rows.map Grid.ofRows
private theorem box5620_3_gram63_run0_eq : (box5620_3_gram45_right.bind (run row5620Orientation.signs 8 0x321032969286218681949832913282919841932121303210819491848162983291329321213032968293)) = box5620_3_gram63_run0 := by decide +kernel

private def box5620_3_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram63_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819498329132829198419321213032108194))).map Grid.toRows)
private def box5620_3_gram63_run8 : Option (Grid 12) := box5620_3_gram63_run8Rows.map Grid.ofRows
private theorem box5620_3_gram63_run8_eq : (box5620_3_gram63_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819498329132829198419321213032108194)) = box5620_3_gram63_run8 := by decide +kernel

private def box5620_3_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram63_run8.bind (run row5620Orientation.signs 5 0x32103296928621868194))).map Grid.toRows)
private def box5620_3_gram63_run16 : Option (Grid 12) := box5620_3_gram63_run16Rows.map Grid.ofRows
private theorem box5620_3_gram63_run16_eq : (box5620_3_gram63_run8.bind (run row5620Orientation.signs 5 0x32103296928621868194)) = box5620_3_gram63_run16 := by decide +kernel

private theorem box5620_3_gram63_run : box5620_3_gram45_right.bind (run row5620Orientation.signs 21 0x321032969286218681949832913282919841932121303210819491848162983291329321213032968293) = box5620_3_gram63_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x321032969286218681949832913282919841932121303210819491848162983291329321213032968293 box5620_3_gram63_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x3210329692862186819498329132829198419321213032108194 box5620_3_gram63_run8_eq (box5620_3_gram63_run16_eq))

def box5620_3_gram63 : Tree 12 := .close 21 0x321032969286218681949832913282919841932121303210819491848162983291329321213032968293
private theorem box5620_3_gram63_checked : box5620_3_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram63_run (by decide +kernel)

def box5620_3_gram45 : Tree 12 := .split 1 0x9321 3 9 (-129712868400371) box5620_3_gram46 box5620_3_gram63
private theorem box5620_3_gram45_checked : box5620_3_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram45_run box5620_3_gram45_left_eq box5620_3_gram45_right_eq box5620_3_gram46_checked box5620_3_gram63_checked

private def box5620_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram44_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_3_gram64_run0 : Option (Grid 12) := box5620_3_gram64_run0Rows.map Grid.ofRows
private theorem box5620_3_gram64_run0_eq : (box5620_3_gram44_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_3_gram64_run0 := by decide +kernel

private theorem box5620_3_gram64_run : box5620_3_gram44_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_3_gram64_run0 :=
  box5620_3_gram64_run0_eq

def box5620_3_gram64 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_3_gram64_checked : box5620_3_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram64_run (by decide +kernel)

def box5620_3_gram44 : Tree 12 := .split 4 0x6032723021303210 1 9 (105279960021136) box5620_3_gram45 box5620_3_gram64
theorem box5620_3_gram44_checked : box5620_3_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram44_run box5620_3_gram44_left_eq box5620_3_gram44_right_eq box5620_3_gram45_checked box5620_3_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
