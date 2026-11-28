module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29218 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29218_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29218Pattern row29218Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box29218_2_start : Option (Grid 12) := box29218_2_startRows.map Grid.ofRows
private theorem box29218_2_start_eq : (some (angleStart row29218Pattern row29218Cuts (206743370393976, 207482242207841))) = box29218_2_start := by decide +kernel

private def box29218_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29218_2_start.bind (run row29218Orientation.signs 27 0x321064a86084927364813281a821219092738043a891a291928132812190213092b864856185a8938493b27392739143a39194707340))).map Grid.toRows)
private def box29218_2_gram0_run0 : Option (Grid 12) := box29218_2_gram0_run0Rows.map Grid.ofRows
private theorem box29218_2_gram0_run0_eq : (box29218_2_start.bind (run row29218Orientation.signs 27 0x321064a86084927364813281a821219092738043a891a291928132812190213092b864856185a8938493b27392739143a39194707340)) = box29218_2_gram0_run0 := by decide +kernel

private theorem box29218_2_gram0_run : box29218_2_start.bind (run row29218Orientation.signs 27 0x321064a86084927364813281a821219092738043a891a291928132812190213092b864856185a8938493b27392739143a39194707340) = box29218_2_gram0_run0 :=
  box29218_2_gram0_run0_eq

private def box29218_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29218Orientation.signs box29218_2_gram0_run0 0 0 2 3 (82497984398342) false).map Grid.toRows)
private def box29218_2_gram0_left : Option (Grid 12) := box29218_2_gram0_leftRows.map Grid.ofRows
private theorem box29218_2_gram0_left_eq : splitChild? row29218Orientation.signs box29218_2_gram0_run0 0 0 2 3 (82497984398342) false = box29218_2_gram0_left := by decide +kernel

private def box29218_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29218Orientation.signs box29218_2_gram0_run0 0 0 2 3 (82497984398342) true).map Grid.toRows)
private def box29218_2_gram0_right : Option (Grid 12) := box29218_2_gram0_rightRows.map Grid.ofRows
private theorem box29218_2_gram0_right_eq : splitChild? row29218Orientation.signs box29218_2_gram0_run0 0 0 2 3 (82497984398342) true = box29218_2_gram0_right := by decide +kernel

private def box29218_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29218_2_gram0_left.bind (run row29218Orientation.signs 32 0x8531531081a650a66185a584a184a0845064608286a185a150a1a891a861504164a861a8a586a865a584a18498a1a89164815481a840984084308130a184a0628032a891a291a09192813281a821a184608421839273a0628132a29192813281a8212130))).map Grid.toRows)
private def box29218_2_gram1_run0 : Option (Grid 12) := box29218_2_gram1_run0Rows.map Grid.ofRows
private theorem box29218_2_gram1_run0_eq : (box29218_2_gram0_left.bind (run row29218Orientation.signs 32 0x8531531081a650a66185a584a184a0845064608286a185a150a1a891a861504164a861a8a586a865a584a18498a1a89164815481a840984084308130a184a0628032a891a291a09192813281a821a184608421839273a0628132a29192813281a8212130)) = box29218_2_gram1_run0 := by decide +kernel

private def box29218_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29218_2_gram1_run0.bind (run row29218Orientation.signs 18 0x8531531081a650a66185a584a184a0845064608286a185a150a1a891a861504164a861a8))).map Grid.toRows)
private def box29218_2_gram1_run32 : Option (Grid 12) := box29218_2_gram1_run32Rows.map Grid.ofRows
private theorem box29218_2_gram1_run32_eq : (box29218_2_gram1_run0.bind (run row29218Orientation.signs 18 0x8531531081a650a66185a584a184a0845064608286a185a150a1a891a861504164a861a8)) = box29218_2_gram1_run32 := by decide +kernel

private theorem box29218_2_gram1_run : box29218_2_gram0_left.bind (run row29218Orientation.signs 50 0x8531531081a650a66185a584a184a0845064608286a185a150a1a891a861504164a861a8a586a865a584a18498a1a89164815481a840984084308130a184a0628032a891a291a09192813281a821a184608421839273a0628132a29192813281a8212130) = box29218_2_gram1_run32 :=
  run_from_eq row29218Orientation.signs 32 18 0x8531531081a650a66185a584a184a0845064608286a185a150a1a891a861504164a861a8a586a865a584a18498a1a89164815481a840984084308130a184a0628032a891a291a09192813281a821a184608421839273a0628132a29192813281a8212130 box29218_2_gram1_run0_eq (box29218_2_gram1_run32_eq)

def box29218_2_gram1 : Tree 12 := .close 50 0x8531531081a650a66185a584a184a0845064608286a185a150a1a891a861504164a861a8a586a865a584a18498a1a89164815481a840984084308130a184a0628032a891a291a09192813281a821a184608421839273a0628132a29192813281a8212130
private theorem box29218_2_gram1_checked : box29218_2_gram1.checkToFrom row29218Orientation.signs (fun _ => false) box29218_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box29218_2_gram1_run (by decide +kernel)

private def box29218_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29218_2_gram0_right.bind (run row29218Orientation.signs 32 0x61a56185a584a184a8648463645386a185a1a891a5815481a86163215321864021306320321064a861a852a681a6a586a865a584a184849391438032a891a291548194a0a84021303210a1849083a0628032a891a291a0919281a821982160212130321061a8a1849273a062a2819281a8212130))).map Grid.toRows)
private def box29218_2_gram2_run0 : Option (Grid 12) := box29218_2_gram2_run0Rows.map Grid.ofRows
private theorem box29218_2_gram2_run0_eq : (box29218_2_gram0_right.bind (run row29218Orientation.signs 32 0x61a56185a584a184a8648463645386a185a1a891a5815481a86163215321864021306320321064a861a852a681a6a586a865a584a184849391438032a891a291548194a0a84021303210a1849083a0628032a891a291a0919281a821982160212130321061a8a1849273a062a2819281a8212130)) = box29218_2_gram2_run0 := by decide +kernel

private def box29218_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29218_2_gram2_run0.bind (run row29218Orientation.signs 26 0x61a56185a584a184a8648463645386a185a1a891a5815481a86163215321864021306320321064a861a852a681a6a586a865a584))).map Grid.toRows)
private def box29218_2_gram2_run32 : Option (Grid 12) := box29218_2_gram2_run32Rows.map Grid.ofRows
private theorem box29218_2_gram2_run32_eq : (box29218_2_gram2_run0.bind (run row29218Orientation.signs 26 0x61a56185a584a184a8648463645386a185a1a891a5815481a86163215321864021306320321064a861a852a681a6a586a865a584)) = box29218_2_gram2_run32 := by decide +kernel

private theorem box29218_2_gram2_run : box29218_2_gram0_right.bind (run row29218Orientation.signs 58 0x61a56185a584a184a8648463645386a185a1a891a5815481a86163215321864021306320321064a861a852a681a6a586a865a584a184849391438032a891a291548194a0a84021303210a1849083a0628032a891a291a0919281a821982160212130321061a8a1849273a062a2819281a8212130) = box29218_2_gram2_run32 :=
  run_from_eq row29218Orientation.signs 32 26 0x61a56185a584a184a8648463645386a185a1a891a5815481a86163215321864021306320321064a861a852a681a6a586a865a584a184849391438032a891a291548194a0a84021303210a1849083a0628032a891a291a0919281a821982160212130321061a8a1849273a062a2819281a8212130 box29218_2_gram2_run0_eq (box29218_2_gram2_run32_eq)

def box29218_2_gram2 : Tree 12 := .close 58 0x61a56185a584a184a8648463645386a185a1a891a5815481a86163215321864021306320321064a861a852a681a6a586a865a584a184849391438032a891a291548194a0a84021303210a1849083a0628032a891a291a0919281a821982160212130321061a8a1849273a062a2819281a8212130
private theorem box29218_2_gram2_checked : box29218_2_gram2.checkToFrom row29218Orientation.signs (fun _ => false) box29218_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box29218_2_gram2_run (by decide +kernel)

def box29218_2_gram0 : Tree 12 := .split 27 0x321064a86084927364813281a821219092738043a891a291928132812190213092b864856185a8938493b27392739143a39194707340 2 3 (82497984398342) box29218_2_gram1 box29218_2_gram2
private theorem box29218_2_gram0_checked : box29218_2_gram0.checkToFrom row29218Orientation.signs (fun _ => false) box29218_2_start = true :=
  Tree.checkToFrom_split_eq box29218_2_gram0_run box29218_2_gram0_left_eq box29218_2_gram0_right_eq box29218_2_gram1_checked box29218_2_gram2_checked

def box29218_2 : CoherenceTree 12 := .box box29218_2_gram0

theorem box29218_2_checked : box29218_2.withAngles row29218Pattern row29218Orientation.signs row29218Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29218Pattern) (s := row29218Orientation.signs) (cuts := row29218Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box29218_2_gram0)
    box29218_2_start_eq box29218_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
