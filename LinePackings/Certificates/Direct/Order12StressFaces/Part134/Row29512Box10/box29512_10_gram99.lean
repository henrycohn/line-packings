module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

/-! # Gram checks for row 29512 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_10_gram99_run : box29512_10_gram59_right.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram59_right :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram59_right

private def box29512_10_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram59_right 0 0 0 8 (185444990900470) false).map Grid.toRows)
private def box29512_10_gram99_left : Option (Grid 12) := box29512_10_gram99_leftRows.map Grid.ofRows
private theorem box29512_10_gram99_left_eq : splitChild? row29512Orientation.signs box29512_10_gram59_right 0 0 0 8 (185444990900470) false = box29512_10_gram99_left := by decide +kernel

private def box29512_10_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram59_right 0 0 0 8 (185444990900470) true).map Grid.toRows)
private def box29512_10_gram99_right : Option (Grid 12) := box29512_10_gram99_rightRows.map Grid.ofRows
private theorem box29512_10_gram99_right_eq : splitChild? row29512Orientation.signs box29512_10_gram59_right 0 0 0 8 (185444990900470) true = box29512_10_gram99_right := by decide +kernel

private def box29512_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram99_left.bind (run row29512Orientation.signs 3 0x874242808130))).map Grid.toRows)
private def box29512_10_gram100_run0 : Option (Grid 12) := box29512_10_gram100_run0Rows.map Grid.ofRows
private theorem box29512_10_gram100_run0_eq : (box29512_10_gram99_left.bind (run row29512Orientation.signs 3 0x874242808130)) = box29512_10_gram100_run0 := by decide +kernel

private theorem box29512_10_gram100_run : box29512_10_gram99_left.bind (run row29512Orientation.signs 3 0x874242808130) = box29512_10_gram100_run0 :=
  box29512_10_gram100_run0_eq

private def box29512_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram100_run0 0 0 4 8 (-81732581130039) false).map Grid.toRows)
private def box29512_10_gram100_left : Option (Grid 12) := box29512_10_gram100_leftRows.map Grid.ofRows
private theorem box29512_10_gram100_left_eq : splitChild? row29512Orientation.signs box29512_10_gram100_run0 0 0 4 8 (-81732581130039) false = box29512_10_gram100_left := by decide +kernel

private def box29512_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram100_run0 0 0 4 8 (-81732581130039) true).map Grid.toRows)
private def box29512_10_gram100_right : Option (Grid 12) := box29512_10_gram100_rightRows.map Grid.ofRows
private theorem box29512_10_gram100_right_eq : splitChild? row29512Orientation.signs box29512_10_gram100_run0 0 0 4 8 (-81732581130039) true = box29512_10_gram100_right := by decide +kernel

private def box29512_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram100_left.bind (run row29512Orientation.signs 32 0x8671876176b996b797b69681768196b797b661a581a4978196817681a651a14096b76187718661a5a16581a47681a651a041a140618761a5a165a184a084a653978176816381a04163806320a18761876087a685a784718476823280874083408140))).map Grid.toRows)
private def box29512_10_gram101_run0 : Option (Grid 12) := box29512_10_gram101_run0Rows.map Grid.ofRows
private theorem box29512_10_gram101_run0_eq : (box29512_10_gram100_left.bind (run row29512Orientation.signs 32 0x8671876176b996b797b69681768196b797b661a581a4978196817681a651a14096b76187718661a5a16581a47681a651a041a140618761a5a165a184a084a653978176816381a04163806320a18761876087a685a784718476823280874083408140)) = box29512_10_gram101_run0 := by decide +kernel

private def box29512_10_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram101_run0.bind (run row29512Orientation.signs 17 0x8671876176b996b797b69681768196b797b661a581a4978196817681a651a14096b7))).map Grid.toRows)
private def box29512_10_gram101_run32 : Option (Grid 12) := box29512_10_gram101_run32Rows.map Grid.ofRows
private theorem box29512_10_gram101_run32_eq : (box29512_10_gram101_run0.bind (run row29512Orientation.signs 17 0x8671876176b996b797b69681768196b797b661a581a4978196817681a651a14096b7)) = box29512_10_gram101_run32 := by decide +kernel

private theorem box29512_10_gram101_run : box29512_10_gram100_left.bind (run row29512Orientation.signs 49 0x8671876176b996b797b69681768196b797b661a581a4978196817681a651a14096b76187718661a5a16581a47681a651a041a140618761a5a165a184a084a653978176816381a04163806320a18761876087a685a784718476823280874083408140) = box29512_10_gram101_run32 :=
  run_from_eq row29512Orientation.signs 32 17 0x8671876176b996b797b69681768196b797b661a581a4978196817681a651a14096b76187718661a5a16581a47681a651a041a140618761a5a165a184a084a653978176816381a04163806320a18761876087a685a784718476823280874083408140 box29512_10_gram101_run0_eq (box29512_10_gram101_run32_eq)

def box29512_10_gram101 : Tree 12 := .close 49 0x8671876176b996b797b69681768196b797b661a581a4978196817681a651a14096b76187718661a5a16581a47681a651a041a140618761a5a165a184a084a653978176816381a04163806320a18761876087a685a784718476823280874083408140
private theorem box29512_10_gram101_checked : box29512_10_gram101.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram100_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram101_run (by decide +kernel)

private def box29512_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram100_right.bind (run row29512Orientation.signs 30 0x8761874181406187718661a581a480a47681a651a041a14061a5a165a184a084a6536381a0416320a1876187a685a784718476823280874083408140))).map Grid.toRows)
private def box29512_10_gram102_run0 : Option (Grid 12) := box29512_10_gram102_run0Rows.map Grid.ofRows
private theorem box29512_10_gram102_run0_eq : (box29512_10_gram100_right.bind (run row29512Orientation.signs 30 0x8761874181406187718661a581a480a47681a651a041a14061a5a165a184a084a6536381a0416320a1876187a685a784718476823280874083408140)) = box29512_10_gram102_run0 := by decide +kernel

private theorem box29512_10_gram102_run : box29512_10_gram100_right.bind (run row29512Orientation.signs 30 0x8761874181406187718661a581a480a47681a651a041a14061a5a165a184a084a6536381a0416320a1876187a685a784718476823280874083408140) = box29512_10_gram102_run0 :=
  box29512_10_gram102_run0_eq

def box29512_10_gram102 : Tree 12 := .close 30 0x8761874181406187718661a581a480a47681a651a041a14061a5a165a184a084a6536381a0416320a1876187a685a784718476823280874083408140
private theorem box29512_10_gram102_checked : box29512_10_gram102.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram100_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram102_run (by decide +kernel)

def box29512_10_gram100 : Tree 12 := .split 3 0x874242808130 4 8 (-81732581130039) box29512_10_gram101 box29512_10_gram102
private theorem box29512_10_gram100_checked : box29512_10_gram100.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram99_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram100_run box29512_10_gram100_left_eq box29512_10_gram100_right_eq box29512_10_gram101_checked box29512_10_gram102_checked

private def box29512_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram99_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_10_gram103_run0 : Option (Grid 12) := box29512_10_gram103_run0Rows.map Grid.ofRows
private theorem box29512_10_gram103_run0_eq : (box29512_10_gram99_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_10_gram103_run0 := by decide +kernel

private theorem box29512_10_gram103_run : box29512_10_gram99_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_10_gram103_run0 :=
  box29512_10_gram103_run0_eq

private def box29512_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram103_run0 0 0 4 8 (-81732581130039) false).map Grid.toRows)
private def box29512_10_gram103_left : Option (Grid 12) := box29512_10_gram103_leftRows.map Grid.ofRows
private theorem box29512_10_gram103_left_eq : splitChild? row29512Orientation.signs box29512_10_gram103_run0 0 0 4 8 (-81732581130039) false = box29512_10_gram103_left := by decide +kernel

private def box29512_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram103_run0 0 0 4 8 (-81732581130039) true).map Grid.toRows)
private def box29512_10_gram103_right : Option (Grid 12) := box29512_10_gram103_rightRows.map Grid.ofRows
private theorem box29512_10_gram103_right_eq : splitChild? row29512Orientation.signs box29512_10_gram103_run0 0 0 4 8 (-81732581130039) true = box29512_10_gram103_right := by decide +kernel

private theorem box29512_10_gram104_run : box29512_10_gram103_left.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram103_left :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram103_left

private def box29512_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram103_left 0 0 0 8 (196648334507622) false).map Grid.toRows)
private def box29512_10_gram104_left : Option (Grid 12) := box29512_10_gram104_leftRows.map Grid.ofRows
private theorem box29512_10_gram104_left_eq : splitChild? row29512Orientation.signs box29512_10_gram103_left 0 0 0 8 (196648334507622) false = box29512_10_gram104_left := by decide +kernel

private def box29512_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram103_left 0 0 0 8 (196648334507622) true).map Grid.toRows)
private def box29512_10_gram104_right : Option (Grid 12) := box29512_10_gram104_rightRows.map Grid.ofRows
private theorem box29512_10_gram104_right_eq : splitChild? row29512Orientation.signs box29512_10_gram103_left 0 0 0 8 (196648334507622) true = box29512_10_gram104_right := by decide +kernel

private def box29512_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram104_left.bind (run row29512Orientation.signs 32 0x96b7648797b661a576847184618487919781a65196b7648797b6768471846184879197819681648196b7648797b661a576847184879196816481a65196b797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b797b661a57684a65196b7648797b661a57684618496816481a65196b7648797b661a5768496816481a65196b76487618761a5978176816481a651a140618761a5a685a1847184a084a0828740a187a784a2848742428081408130))).map Grid.toRows)
private def box29512_10_gram105_run0 : Option (Grid 12) := box29512_10_gram105_run0Rows.map Grid.ofRows
private theorem box29512_10_gram105_run0_eq : (box29512_10_gram104_left.bind (run row29512Orientation.signs 32 0x96b7648797b661a576847184618487919781a65196b7648797b6768471846184879197819681648196b7648797b661a576847184879196816481a65196b797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b797b661a57684a65196b7648797b661a57684618496816481a65196b7648797b661a5768496816481a65196b76487618761a5978176816481a651a140618761a5a685a1847184a084a0828740a187a784a2848742428081408130)) = box29512_10_gram105_run0 := by decide +kernel

private def box29512_10_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram105_run0.bind (run row29512Orientation.signs 32 0x96b7648797b661a576847184618487919781a65196b7648797b6768471846184879197819681648196b7648797b661a576847184879196816481a65196b797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b797b661a57684a65196b7648797b661a57684618496816481a651))).map Grid.toRows)
private def box29512_10_gram105_run32 : Option (Grid 12) := box29512_10_gram105_run32Rows.map Grid.ofRows
private theorem box29512_10_gram105_run32_eq : (box29512_10_gram105_run0.bind (run row29512Orientation.signs 32 0x96b7648797b661a576847184618487919781a65196b7648797b6768471846184879197819681648196b7648797b661a576847184879196816481a65196b797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b797b661a57684a65196b7648797b661a57684618496816481a651)) = box29512_10_gram105_run32 := by decide +kernel

private def box29512_10_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram105_run32.bind (run row29512Orientation.signs 31 0x96b7648797b661a576847184618487919781a65196b7648797b6768471846184879197819681648196b7648797b661a576847184879196816481a65196b7))).map Grid.toRows)
private def box29512_10_gram105_run64 : Option (Grid 12) := box29512_10_gram105_run64Rows.map Grid.ofRows
private theorem box29512_10_gram105_run64_eq : (box29512_10_gram105_run32.bind (run row29512Orientation.signs 31 0x96b7648797b661a576847184618487919781a65196b7648797b6768471846184879197819681648196b7648797b661a576847184879196816481a65196b7)) = box29512_10_gram105_run64 := by decide +kernel

private theorem box29512_10_gram105_run : box29512_10_gram104_left.bind (run row29512Orientation.signs 95 0x96b7648797b661a576847184618487919781a65196b7648797b6768471846184879197819681648196b7648797b661a576847184879196816481a65196b797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b797b661a57684a65196b7648797b661a57684618496816481a65196b7648797b661a5768496816481a65196b76487618761a5978176816481a651a140618761a5a685a1847184a084a0828740a187a784a2848742428081408130) = box29512_10_gram105_run64 :=
  run_from_eq row29512Orientation.signs 32 63 0x96b7648797b661a576847184618487919781a65196b7648797b6768471846184879197819681648196b7648797b661a576847184879196816481a65196b797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b797b661a57684a65196b7648797b661a57684618496816481a65196b7648797b661a5768496816481a65196b76487618761a5978176816481a651a140618761a5a685a1847184a084a0828740a187a784a2848742428081408130 box29512_10_gram105_run0_eq (run_from_eq row29512Orientation.signs 32 31 0x96b7648797b661a576847184618487919781a65196b7648797b6768471846184879197819681648196b7648797b661a576847184879196816481a65196b797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b797b661a57684a65196b7648797b661a57684618496816481a651 box29512_10_gram105_run32_eq (box29512_10_gram105_run64_eq))

private def box29512_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram105_run64 0 0 4 8 (-87465267356618) false).map Grid.toRows)
private def box29512_10_gram105_left : Option (Grid 12) := box29512_10_gram105_leftRows.map Grid.ofRows
private theorem box29512_10_gram105_left_eq : splitChild? row29512Orientation.signs box29512_10_gram105_run64 0 0 4 8 (-87465267356618) false = box29512_10_gram105_left := by decide +kernel

private def box29512_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram105_run64 0 0 4 8 (-87465267356618) true).map Grid.toRows)
private def box29512_10_gram105_right : Option (Grid 12) := box29512_10_gram105_rightRows.map Grid.ofRows
private theorem box29512_10_gram105_right_eq : splitChild? row29512Orientation.signs box29512_10_gram105_run64 0 0 4 8 (-87465267356618) true = box29512_10_gram105_right := by decide +kernel

private def box29512_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram105_left.bind (run row29512Orientation.signs 32 0x619896b797b6817661a57684718461848674a653647287919781968164816381a34076b9639896b797b661a57684a1847184a08491838791978196816481a651428083408140))).map Grid.toRows)
private def box29512_10_gram106_run0 : Option (Grid 12) := box29512_10_gram106_run0Rows.map Grid.ofRows
private theorem box29512_10_gram106_run0_eq : (box29512_10_gram105_left.bind (run row29512Orientation.signs 32 0x619896b797b6817661a57684718461848674a653647287919781968164816381a34076b9639896b797b661a57684a1847184a08491838791978196816481a651428083408140)) = box29512_10_gram106_run0 := by decide +kernel

private def box29512_10_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram106_run0.bind (run row29512Orientation.signs 3 0x619896b797b6))).map Grid.toRows)
private def box29512_10_gram106_run32 : Option (Grid 12) := box29512_10_gram106_run32Rows.map Grid.ofRows
private theorem box29512_10_gram106_run32_eq : (box29512_10_gram106_run0.bind (run row29512Orientation.signs 3 0x619896b797b6)) = box29512_10_gram106_run32 := by decide +kernel

private theorem box29512_10_gram106_run : box29512_10_gram105_left.bind (run row29512Orientation.signs 35 0x619896b797b6817661a57684718461848674a653647287919781968164816381a34076b9639896b797b661a57684a1847184a08491838791978196816481a651428083408140) = box29512_10_gram106_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0x619896b797b6817661a57684718461848674a653647287919781968164816381a34076b9639896b797b661a57684a1847184a08491838791978196816481a651428083408140 box29512_10_gram106_run0_eq (box29512_10_gram106_run32_eq)

def box29512_10_gram106 : Tree 12 := .close 35 0x619896b797b6817661a57684718461848674a653647287919781968164816381a34076b9639896b797b661a57684a1847184a08491838791978196816481a651428083408140
private theorem box29512_10_gram106_checked : box29512_10_gram106.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram106_run (by decide +kernel)

private def box29512_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram105_right.bind (run row29512Orientation.signs 9 0x76b996b797b6768497819681648187408140))).map Grid.toRows)
private def box29512_10_gram107_run0 : Option (Grid 12) := box29512_10_gram107_run0Rows.map Grid.ofRows
private theorem box29512_10_gram107_run0_eq : (box29512_10_gram105_right.bind (run row29512Orientation.signs 9 0x76b996b797b6768497819681648187408140)) = box29512_10_gram107_run0 := by decide +kernel

private theorem box29512_10_gram107_run : box29512_10_gram105_right.bind (run row29512Orientation.signs 9 0x76b996b797b6768497819681648187408140) = box29512_10_gram107_run0 :=
  box29512_10_gram107_run0_eq

def box29512_10_gram107 : Tree 12 := .close 9 0x76b996b797b6768497819681648187408140
private theorem box29512_10_gram107_checked : box29512_10_gram107.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram107_run (by decide +kernel)

def box29512_10_gram105 : Tree 12 := .split 95 0x96b7648797b661a576847184618487919781a65196b7648797b6768471846184879197819681648196b7648797b661a576847184879196816481a65196b797b696b797b661a57684618496816481a65196b7648797b661a57684618496816481a65196b797b661a57684a65196b7648797b661a57684618496816481a65196b7648797b661a5768496816481a65196b76487618761a5978176816481a651a140618761a5a685a1847184a084a0828740a187a784a2848742428081408130 4 8 (-87465267356618) box29512_10_gram106 box29512_10_gram107
private theorem box29512_10_gram105_checked : box29512_10_gram105.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram104_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram105_run box29512_10_gram105_left_eq box29512_10_gram105_right_eq box29512_10_gram106_checked box29512_10_gram107_checked

private def box29512_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram104_right.bind (run row29512Orientation.signs 18 0x6184648164876184768161a5a685a184a174647276818740a78464828742428081408130))).map Grid.toRows)
private def box29512_10_gram108_run0 : Option (Grid 12) := box29512_10_gram108_run0Rows.map Grid.ofRows
private theorem box29512_10_gram108_run0_eq : (box29512_10_gram104_right.bind (run row29512Orientation.signs 18 0x6184648164876184768161a5a685a184a174647276818740a78464828742428081408130)) = box29512_10_gram108_run0 := by decide +kernel

private theorem box29512_10_gram108_run : box29512_10_gram104_right.bind (run row29512Orientation.signs 18 0x6184648164876184768161a5a685a184a174647276818740a78464828742428081408130) = box29512_10_gram108_run0 :=
  box29512_10_gram108_run0_eq

private def box29512_10_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram108_run0 0 0 4 8 (-87465267356618) false).map Grid.toRows)
private def box29512_10_gram108_left : Option (Grid 12) := box29512_10_gram108_leftRows.map Grid.ofRows
private theorem box29512_10_gram108_left_eq : splitChild? row29512Orientation.signs box29512_10_gram108_run0 0 0 4 8 (-87465267356618) false = box29512_10_gram108_left := by decide +kernel

private def box29512_10_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram108_run0 0 0 4 8 (-87465267356618) true).map Grid.toRows)
private def box29512_10_gram108_right : Option (Grid 12) := box29512_10_gram108_rightRows.map Grid.ofRows
private theorem box29512_10_gram108_right_eq : splitChild? row29512Orientation.signs box29512_10_gram108_run0 0 0 4 8 (-87465267356618) true = box29512_10_gram108_right := by decide +kernel

private def box29512_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram108_left.bind (run row29512Orientation.signs 9 0x61a5a6516184648761a5a684a18487408140))).map Grid.toRows)
private def box29512_10_gram109_run0 : Option (Grid 12) := box29512_10_gram109_run0Rows.map Grid.ofRows
private theorem box29512_10_gram109_run0_eq : (box29512_10_gram108_left.bind (run row29512Orientation.signs 9 0x61a5a6516184648761a5a684a18487408140)) = box29512_10_gram109_run0 := by decide +kernel

private theorem box29512_10_gram109_run : box29512_10_gram108_left.bind (run row29512Orientation.signs 9 0x61a5a6516184648761a5a684a18487408140) = box29512_10_gram109_run0 :=
  box29512_10_gram109_run0_eq

private def box29512_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram109_run0 0 0 0 8 (202250006311198) false).map Grid.toRows)
private def box29512_10_gram109_left : Option (Grid 12) := box29512_10_gram109_leftRows.map Grid.ofRows
private theorem box29512_10_gram109_left_eq : splitChild? row29512Orientation.signs box29512_10_gram109_run0 0 0 0 8 (202250006311198) false = box29512_10_gram109_left := by decide +kernel

private def box29512_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram109_run0 0 0 0 8 (202250006311198) true).map Grid.toRows)
private def box29512_10_gram109_right : Option (Grid 12) := box29512_10_gram109_rightRows.map Grid.ofRows
private theorem box29512_10_gram109_right_eq : splitChild? row29512Orientation.signs box29512_10_gram109_run0 0 0 0 8 (202250006311198) true = box29512_10_gram109_right := by decide +kernel

private def box29512_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram109_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_10_gram110_run0 : Option (Grid 12) := box29512_10_gram110_run0Rows.map Grid.ofRows
private theorem box29512_10_gram110_run0_eq : (box29512_10_gram109_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_10_gram110_run0 := by decide +kernel

private theorem box29512_10_gram110_run : box29512_10_gram109_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_10_gram110_run0 :=
  box29512_10_gram110_run0_eq

def box29512_10_gram110 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_10_gram110_checked : box29512_10_gram110.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram109_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram110_run (by decide +kernel)

private def box29512_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram109_right.bind (run row29512Orientation.signs 19 0x8274876464818671876161a5a165a6847684a184718461846472874286426481428087408140))).map Grid.toRows)
private def box29512_10_gram111_run0 : Option (Grid 12) := box29512_10_gram111_run0Rows.map Grid.ofRows
private theorem box29512_10_gram111_run0_eq : (box29512_10_gram109_right.bind (run row29512Orientation.signs 19 0x8274876464818671876161a5a165a6847684a184718461846472874286426481428087408140)) = box29512_10_gram111_run0 := by decide +kernel

private theorem box29512_10_gram111_run : box29512_10_gram109_right.bind (run row29512Orientation.signs 19 0x8274876464818671876161a5a165a6847684a184718461846472874286426481428087408140) = box29512_10_gram111_run0 :=
  box29512_10_gram111_run0_eq

def box29512_10_gram111 : Tree 12 := .close 19 0x8274876464818671876161a5a165a6847684a184718461846472874286426481428087408140
private theorem box29512_10_gram111_checked : box29512_10_gram111.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram109_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram111_run (by decide +kernel)

def box29512_10_gram109 : Tree 12 := .split 9 0x61a5a6516184648761a5a684a18487408140 0 8 (202250006311198) box29512_10_gram110 box29512_10_gram111
private theorem box29512_10_gram109_checked : box29512_10_gram109.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram108_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram109_run box29512_10_gram109_left_eq box29512_10_gram109_right_eq box29512_10_gram110_checked box29512_10_gram111_checked

private def box29512_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram108_right.bind (run row29512Orientation.signs 32 0x976176b996b797b6768471848791978176b996b7648797b676847184879196b797b676849681648196b797b661a5768496816481a65196b7648797b661a576846184978196816481a65196b7648797b661a5a6847684a184718461849183978196816481874083408140))).map Grid.toRows)
private def box29512_10_gram112_run0 : Option (Grid 12) := box29512_10_gram112_run0Rows.map Grid.ofRows
private theorem box29512_10_gram112_run0_eq : (box29512_10_gram108_right.bind (run row29512Orientation.signs 32 0x976176b996b797b6768471848791978176b996b7648797b676847184879196b797b676849681648196b797b661a5768496816481a65196b7648797b661a576846184978196816481a65196b7648797b661a5a6847684a184718461849183978196816481874083408140)) = box29512_10_gram112_run0 := by decide +kernel

private def box29512_10_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram112_run0.bind (run row29512Orientation.signs 21 0x976176b996b797b6768471848791978176b996b7648797b676847184879196b797b676849681648196b7))).map Grid.toRows)
private def box29512_10_gram112_run32 : Option (Grid 12) := box29512_10_gram112_run32Rows.map Grid.ofRows
private theorem box29512_10_gram112_run32_eq : (box29512_10_gram112_run0.bind (run row29512Orientation.signs 21 0x976176b996b797b6768471848791978176b996b7648797b676847184879196b797b676849681648196b7)) = box29512_10_gram112_run32 := by decide +kernel

private theorem box29512_10_gram112_run : box29512_10_gram108_right.bind (run row29512Orientation.signs 53 0x976176b996b797b6768471848791978176b996b7648797b676847184879196b797b676849681648196b797b661a5768496816481a65196b7648797b661a576846184978196816481a65196b7648797b661a5a6847684a184718461849183978196816481874083408140) = box29512_10_gram112_run32 :=
  run_from_eq row29512Orientation.signs 32 21 0x976176b996b797b6768471848791978176b996b7648797b676847184879196b797b676849681648196b797b661a5768496816481a65196b7648797b661a576846184978196816481a65196b7648797b661a5a6847684a184718461849183978196816481874083408140 box29512_10_gram112_run0_eq (box29512_10_gram112_run32_eq)

def box29512_10_gram112 : Tree 12 := .close 53 0x976176b996b797b6768471848791978176b996b7648797b676847184879196b797b676849681648196b797b661a5768496816481a65196b7648797b661a576846184978196816481a65196b7648797b661a5a6847684a184718461849183978196816481874083408140
private theorem box29512_10_gram112_checked : box29512_10_gram112.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram108_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram112_run (by decide +kernel)

def box29512_10_gram108 : Tree 12 := .split 18 0x6184648164876184768161a5a685a184a174647276818740a78464828742428081408130 4 8 (-87465267356618) box29512_10_gram109 box29512_10_gram112
private theorem box29512_10_gram108_checked : box29512_10_gram108.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram104_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram108_run box29512_10_gram108_left_eq box29512_10_gram108_right_eq box29512_10_gram109_checked box29512_10_gram112_checked

def box29512_10_gram104 : Tree 12 := .split 0 0x0 0 8 (196648334507622) box29512_10_gram105 box29512_10_gram108
private theorem box29512_10_gram104_checked : box29512_10_gram104.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram103_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram104_run box29512_10_gram104_left_eq box29512_10_gram104_right_eq box29512_10_gram105_checked box29512_10_gram108_checked

private def box29512_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram103_right.bind (run row29512Orientation.signs 2 0x87424280))).map Grid.toRows)
private def box29512_10_gram113_run0 : Option (Grid 12) := box29512_10_gram113_run0Rows.map Grid.ofRows
private theorem box29512_10_gram113_run0_eq : (box29512_10_gram103_right.bind (run row29512Orientation.signs 2 0x87424280)) = box29512_10_gram113_run0 := by decide +kernel

private theorem box29512_10_gram113_run : box29512_10_gram103_right.bind (run row29512Orientation.signs 2 0x87424280) = box29512_10_gram113_run0 :=
  box29512_10_gram113_run0_eq

private def box29512_10_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram113_run0 0 0 0 8 (196648334507622) false).map Grid.toRows)
private def box29512_10_gram113_left : Option (Grid 12) := box29512_10_gram113_leftRows.map Grid.ofRows
private theorem box29512_10_gram113_left_eq : splitChild? row29512Orientation.signs box29512_10_gram113_run0 0 0 0 8 (196648334507622) false = box29512_10_gram113_left := by decide +kernel

private def box29512_10_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram113_run0 0 0 0 8 (196648334507622) true).map Grid.toRows)
private def box29512_10_gram113_right : Option (Grid 12) := box29512_10_gram113_rightRows.map Grid.ofRows
private theorem box29512_10_gram113_right_eq : splitChild? row29512Orientation.signs box29512_10_gram113_run0 0 0 0 8 (196648334507622) true = box29512_10_gram113_right := by decide +kernel

private def box29512_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram113_left.bind (run row29512Orientation.signs 27 0x876464818671876176b996b7648797b661a596817681a65161a5a184a653978163816320a1876187a685a78471848740834081408130))).map Grid.toRows)
private def box29512_10_gram114_run0 : Option (Grid 12) := box29512_10_gram114_run0Rows.map Grid.ofRows
private theorem box29512_10_gram114_run0_eq : (box29512_10_gram113_left.bind (run row29512Orientation.signs 27 0x876464818671876176b996b7648797b661a596817681a65161a5a184a653978163816320a1876187a685a78471848740834081408130)) = box29512_10_gram114_run0 := by decide +kernel

private theorem box29512_10_gram114_run : box29512_10_gram113_left.bind (run row29512Orientation.signs 27 0x876464818671876176b996b7648797b661a596817681a65161a5a184a653978163816320a1876187a685a78471848740834081408130) = box29512_10_gram114_run0 :=
  box29512_10_gram114_run0_eq

def box29512_10_gram114 : Tree 12 := .close 27 0x876464818671876176b996b7648797b661a596817681a65161a5a184a653978163816320a1876187a685a78471848740834081408130
private theorem box29512_10_gram114_checked : box29512_10_gram114.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram113_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram114_run (by decide +kernel)

private def box29512_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram113_right.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b6a65196b797b66184968196b797b6768496b764877684618496816481648761a597816481a140a13061877184a084a08276818740a685a28487314280834081408130))).map Grid.toRows)
private def box29512_10_gram115_run0 : Option (Grid 12) := box29512_10_gram115_run0Rows.map Grid.ofRows
private theorem box29512_10_gram115_run0_eq : (box29512_10_gram113_right.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b6a65196b797b66184968196b797b6768496b764877684618496816481648761a597816481a140a13061877184a084a08276818740a685a28487314280834081408130)) = box29512_10_gram115_run0 := by decide +kernel

private def box29512_10_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram115_run0.bind (run row29512Orientation.signs 9 0x96b797b696b797b696b797b696b797b6a651))).map Grid.toRows)
private def box29512_10_gram115_run32 : Option (Grid 12) := box29512_10_gram115_run32Rows.map Grid.ofRows
private theorem box29512_10_gram115_run32_eq : (box29512_10_gram115_run0.bind (run row29512Orientation.signs 9 0x96b797b696b797b696b797b696b797b6a651)) = box29512_10_gram115_run32 := by decide +kernel

private theorem box29512_10_gram115_run : box29512_10_gram113_right.bind (run row29512Orientation.signs 41 0x96b797b696b797b696b797b696b797b6a65196b797b66184968196b797b6768496b764877684618496816481648761a597816481a140a13061877184a084a08276818740a685a28487314280834081408130) = box29512_10_gram115_run32 :=
  run_from_eq row29512Orientation.signs 32 9 0x96b797b696b797b696b797b696b797b6a65196b797b66184968196b797b6768496b764877684618496816481648761a597816481a140a13061877184a084a08276818740a685a28487314280834081408130 box29512_10_gram115_run0_eq (box29512_10_gram115_run32_eq)

private def box29512_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram115_run32 0 0 4 8 (-75999894903460) false).map Grid.toRows)
private def box29512_10_gram115_left : Option (Grid 12) := box29512_10_gram115_leftRows.map Grid.ofRows
private theorem box29512_10_gram115_left_eq : splitChild? row29512Orientation.signs box29512_10_gram115_run32 0 0 4 8 (-75999894903460) false = box29512_10_gram115_left := by decide +kernel

private def box29512_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram115_run32 0 0 4 8 (-75999894903460) true).map Grid.toRows)
private def box29512_10_gram115_right : Option (Grid 12) := box29512_10_gram115_rightRows.map Grid.ofRows
private theorem box29512_10_gram115_right_eq : splitChild? row29512Orientation.signs box29512_10_gram115_run32 0 0 4 8 (-75999894903460) true = box29512_10_gram115_right := by decide +kernel

private def box29512_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram115_left.bind (run row29512Orientation.signs 20 0x76b996b797b67684879197819681648196b797b661a57684a1847184918397819681648183408140))).map Grid.toRows)
private def box29512_10_gram116_run0 : Option (Grid 12) := box29512_10_gram116_run0Rows.map Grid.ofRows
private theorem box29512_10_gram116_run0_eq : (box29512_10_gram115_left.bind (run row29512Orientation.signs 20 0x76b996b797b67684879197819681648196b797b661a57684a1847184918397819681648183408140)) = box29512_10_gram116_run0 := by decide +kernel

private theorem box29512_10_gram116_run : box29512_10_gram115_left.bind (run row29512Orientation.signs 20 0x76b996b797b67684879197819681648196b797b661a57684a1847184918397819681648183408140) = box29512_10_gram116_run0 :=
  box29512_10_gram116_run0_eq

def box29512_10_gram116 : Tree 12 := .close 20 0x76b996b797b67684879197819681648196b797b661a57684a1847184918397819681648183408140
private theorem box29512_10_gram116_checked : box29512_10_gram116.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram115_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram116_run (by decide +kernel)

private def box29512_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram115_right.bind (run row29512Orientation.signs 13 0x867176b996b797b661a57684a184718497819681648187408140))).map Grid.toRows)
private def box29512_10_gram117_run0 : Option (Grid 12) := box29512_10_gram117_run0Rows.map Grid.ofRows
private theorem box29512_10_gram117_run0_eq : (box29512_10_gram115_right.bind (run row29512Orientation.signs 13 0x867176b996b797b661a57684a184718497819681648187408140)) = box29512_10_gram117_run0 := by decide +kernel

private theorem box29512_10_gram117_run : box29512_10_gram115_right.bind (run row29512Orientation.signs 13 0x867176b996b797b661a57684a184718497819681648187408140) = box29512_10_gram117_run0 :=
  box29512_10_gram117_run0_eq

def box29512_10_gram117 : Tree 12 := .close 13 0x867176b996b797b661a57684a184718497819681648187408140
private theorem box29512_10_gram117_checked : box29512_10_gram117.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram115_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram117_run (by decide +kernel)

def box29512_10_gram115 : Tree 12 := .split 41 0x96b797b696b797b696b797b696b797b6a65196b797b66184968196b797b6768496b764877684618496816481648761a597816481a140a13061877184a084a08276818740a685a28487314280834081408130 4 8 (-75999894903460) box29512_10_gram116 box29512_10_gram117
private theorem box29512_10_gram115_checked : box29512_10_gram115.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram113_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram115_run box29512_10_gram115_left_eq box29512_10_gram115_right_eq box29512_10_gram116_checked box29512_10_gram117_checked

def box29512_10_gram113 : Tree 12 := .split 2 0x87424280 0 8 (196648334507622) box29512_10_gram114 box29512_10_gram115
private theorem box29512_10_gram113_checked : box29512_10_gram113.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram103_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram113_run box29512_10_gram113_left_eq box29512_10_gram113_right_eq box29512_10_gram114_checked box29512_10_gram115_checked

def box29512_10_gram103 : Tree 12 := .split 1 0x8320 4 8 (-81732581130039) box29512_10_gram104 box29512_10_gram113
private theorem box29512_10_gram103_checked : box29512_10_gram103.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram99_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram103_run box29512_10_gram103_left_eq box29512_10_gram103_right_eq box29512_10_gram104_checked box29512_10_gram113_checked

def box29512_10_gram99 : Tree 12 := .split 0 0x0 0 8 (185444990900470) box29512_10_gram100 box29512_10_gram103
theorem box29512_10_gram99_checked : box29512_10_gram99.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram99_run box29512_10_gram99_left_eq box29512_10_gram99_right_eq box29512_10_gram100_checked box29512_10_gram103_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
