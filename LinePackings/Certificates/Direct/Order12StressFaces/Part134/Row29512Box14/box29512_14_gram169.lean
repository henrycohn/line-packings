module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_14_gram169_run : box29512_14_gram149_right.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram149_right :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram149_right

private def box29512_14_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram149_right 0 0 0 8 (198291177810516) false).map Grid.toRows)
private def box29512_14_gram169_left : Option (Grid 12) := box29512_14_gram169_leftRows.map Grid.ofRows
private theorem box29512_14_gram169_left_eq : splitChild? row29512Orientation.signs box29512_14_gram149_right 0 0 0 8 (198291177810516) false = box29512_14_gram169_left := by decide +kernel

private def box29512_14_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram149_right 0 0 0 8 (198291177810516) true).map Grid.toRows)
private def box29512_14_gram169_right : Option (Grid 12) := box29512_14_gram169_rightRows.map Grid.ofRows
private theorem box29512_14_gram169_right_eq : splitChild? row29512Orientation.signs box29512_14_gram149_right 0 0 0 8 (198291177810516) true = box29512_14_gram169_right := by decide +kernel

private def box29512_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram169_left.bind (run row29512Orientation.signs 11 0xa187a685a78464727681874087314280834081408130))).map Grid.toRows)
private def box29512_14_gram170_run0 : Option (Grid 12) := box29512_14_gram170_run0Rows.map Grid.ofRows
private theorem box29512_14_gram170_run0_eq : (box29512_14_gram169_left.bind (run row29512Orientation.signs 11 0xa187a685a78464727681874087314280834081408130)) = box29512_14_gram170_run0 := by decide +kernel

private theorem box29512_14_gram170_run : box29512_14_gram169_left.bind (run row29512Orientation.signs 11 0xa187a685a78464727681874087314280834081408130) = box29512_14_gram170_run0 :=
  box29512_14_gram170_run0_eq

private def box29512_14_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram170_run0 0 0 4 8 (-79558347738528) false).map Grid.toRows)
private def box29512_14_gram170_left : Option (Grid 12) := box29512_14_gram170_leftRows.map Grid.ofRows
private theorem box29512_14_gram170_left_eq : splitChild? row29512Orientation.signs box29512_14_gram170_run0 0 0 4 8 (-79558347738528) false = box29512_14_gram170_left := by decide +kernel

private def box29512_14_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram170_run0 0 0 4 8 (-79558347738528) true).map Grid.toRows)
private def box29512_14_gram170_right : Option (Grid 12) := box29512_14_gram170_rightRows.map Grid.ofRows
private theorem box29512_14_gram170_right_eq : splitChild? row29512Orientation.signs box29512_14_gram170_run0 0 0 4 8 (-79558347738528) true = box29512_14_gram170_right := by decide +kernel

private def box29512_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram170_left.bind (run row29512Orientation.signs 23 0xb58661a585a46184a65154a0648761a5768461846481a651504161a5618454a16487a1847184a084918383408140))).map Grid.toRows)
private def box29512_14_gram171_run0 : Option (Grid 12) := box29512_14_gram171_run0Rows.map Grid.ofRows
private theorem box29512_14_gram171_run0_eq : (box29512_14_gram170_left.bind (run row29512Orientation.signs 23 0xb58661a585a46184a65154a0648761a5768461846481a651504161a5618454a16487a1847184a084918383408140)) = box29512_14_gram171_run0 := by decide +kernel

private theorem box29512_14_gram171_run : box29512_14_gram170_left.bind (run row29512Orientation.signs 23 0xb58661a585a46184a65154a0648761a5768461846481a651504161a5618454a16487a1847184a084918383408140) = box29512_14_gram171_run0 :=
  box29512_14_gram171_run0_eq

private def box29512_14_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram171_run0 0 0 0 8 (192772055844521) false).map Grid.toRows)
private def box29512_14_gram171_left : Option (Grid 12) := box29512_14_gram171_leftRows.map Grid.ofRows
private theorem box29512_14_gram171_left_eq : splitChild? row29512Orientation.signs box29512_14_gram171_run0 0 0 0 8 (192772055844521) false = box29512_14_gram171_left := by decide +kernel

private def box29512_14_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram171_run0 0 0 0 8 (192772055844521) true).map Grid.toRows)
private def box29512_14_gram171_right : Option (Grid 12) := box29512_14_gram171_rightRows.map Grid.ofRows
private theorem box29512_14_gram171_right_eq : splitChild? row29512Orientation.signs box29512_14_gram171_run0 0 0 0 8 (192772055844521) true = box29512_14_gram171_right := by decide +kernel

private def box29512_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram171_left.bind (run row29512Orientation.signs 32 0x61b996b7b19797b6b18661a576848642b891978196816481a65196b797b6b18661a5b165a165a6847684a184718461849183647287428642978196816481b8714280874083408140))).map Grid.toRows)
private def box29512_14_gram172_run0 : Option (Grid 12) := box29512_14_gram172_run0Rows.map Grid.ofRows
private theorem box29512_14_gram172_run0_eq : (box29512_14_gram171_left.bind (run row29512Orientation.signs 32 0x61b996b7b19797b6b18661a576848642b891978196816481a65196b797b6b18661a5b165a165a6847684a184718461849183647287428642978196816481b8714280874083408140)) = box29512_14_gram172_run0 := by decide +kernel

private def box29512_14_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram172_run0.bind (run row29512Orientation.signs 4 0x61b996b7b19797b6))).map Grid.toRows)
private def box29512_14_gram172_run32 : Option (Grid 12) := box29512_14_gram172_run32Rows.map Grid.ofRows
private theorem box29512_14_gram172_run32_eq : (box29512_14_gram172_run0.bind (run row29512Orientation.signs 4 0x61b996b7b19797b6)) = box29512_14_gram172_run32 := by decide +kernel

private theorem box29512_14_gram172_run : box29512_14_gram171_left.bind (run row29512Orientation.signs 36 0x61b996b7b19797b6b18661a576848642b891978196816481a65196b797b6b18661a5b165a165a6847684a184718461849183647287428642978196816481b8714280874083408140) = box29512_14_gram172_run32 :=
  run_from_eq row29512Orientation.signs 32 4 0x61b996b7b19797b6b18661a576848642b891978196816481a65196b797b6b18661a5b165a165a6847684a184718461849183647287428642978196816481b8714280874083408140 box29512_14_gram172_run0_eq (box29512_14_gram172_run32_eq)

def box29512_14_gram172 : Tree 12 := .close 36 0x61b996b7b19797b6b18661a576848642b891978196816481a65196b797b6b18661a5b165a165a6847684a184718461849183647287428642978196816481b8714280874083408140
private theorem box29512_14_gram172_checked : box29512_14_gram172.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram171_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram172_run (by decide +kernel)

private def box29512_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram171_right.bind (run row29512Orientation.signs 14 0x76b996b797b676849781968191836472874286426481428083408140))).map Grid.toRows)
private def box29512_14_gram173_run0 : Option (Grid 12) := box29512_14_gram173_run0Rows.map Grid.ofRows
private theorem box29512_14_gram173_run0_eq : (box29512_14_gram171_right.bind (run row29512Orientation.signs 14 0x76b996b797b676849781968191836472874286426481428083408140)) = box29512_14_gram173_run0 := by decide +kernel

private theorem box29512_14_gram173_run : box29512_14_gram171_right.bind (run row29512Orientation.signs 14 0x76b996b797b676849781968191836472874286426481428083408140) = box29512_14_gram173_run0 :=
  box29512_14_gram173_run0_eq

def box29512_14_gram173 : Tree 12 := .close 14 0x76b996b797b676849781968191836472874286426481428083408140
private theorem box29512_14_gram173_checked : box29512_14_gram173.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram171_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram173_run (by decide +kernel)

def box29512_14_gram171 : Tree 12 := .split 23 0xb58661a585a46184a65154a0648761a5768461846481a651504161a5618454a16487a1847184a084918383408140 0 8 (192772055844521) box29512_14_gram172 box29512_14_gram173
private theorem box29512_14_gram171_checked : box29512_14_gram171.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram170_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram171_run box29512_14_gram171_left_eq box29512_14_gram171_right_eq box29512_14_gram172_checked box29512_14_gram173_checked

private def box29512_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram170_right.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b6768496b7648797b661a5a65196b797b6768461849681648196b7648797b661a5a65196b797b661a57684618496816481a65196b7648797b661a57684a65196b7648797b6768461849681648196b7648761a5a68476849781648161a5a184718461849183874083408140))).map Grid.toRows)
private def box29512_14_gram174_run0 : Option (Grid 12) := box29512_14_gram174_run0Rows.map Grid.ofRows
private theorem box29512_14_gram174_run0_eq : (box29512_14_gram170_right.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b6768496b7648797b661a5a65196b797b6768461849681648196b7648797b661a5a65196b797b661a57684618496816481a65196b7648797b661a57684a65196b7648797b6768461849681648196b7648761a5a68476849781648161a5a184718461849183874083408140)) = box29512_14_gram174_run0 := by decide +kernel

private def box29512_14_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram174_run0.bind (run row29512Orientation.signs 29 0x96b797b696b797b696b797b696b797b6768496b7648797b661a5a65196b797b6768461849681648196b7648797b661a5a65196b797b661a57684))).map Grid.toRows)
private def box29512_14_gram174_run32 : Option (Grid 12) := box29512_14_gram174_run32Rows.map Grid.ofRows
private theorem box29512_14_gram174_run32_eq : (box29512_14_gram174_run0.bind (run row29512Orientation.signs 29 0x96b797b696b797b696b797b696b797b6768496b7648797b661a5a65196b797b6768461849681648196b7648797b661a5a65196b797b661a57684)) = box29512_14_gram174_run32 := by decide +kernel

private theorem box29512_14_gram174_run : box29512_14_gram170_right.bind (run row29512Orientation.signs 61 0x96b797b696b797b696b797b696b797b6768496b7648797b661a5a65196b797b6768461849681648196b7648797b661a5a65196b797b661a57684618496816481a65196b7648797b661a57684a65196b7648797b6768461849681648196b7648761a5a68476849781648161a5a184718461849183874083408140) = box29512_14_gram174_run32 :=
  run_from_eq row29512Orientation.signs 32 29 0x96b797b696b797b696b797b696b797b6768496b7648797b661a5a65196b797b6768461849681648196b7648797b661a5a65196b797b661a57684618496816481a65196b7648797b661a57684a65196b7648797b6768461849681648196b7648761a5a68476849781648161a5a184718461849183874083408140 box29512_14_gram174_run0_eq (box29512_14_gram174_run32_eq)

private def box29512_14_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram174_run32 0 0 0 8 (192772055844521) false).map Grid.toRows)
private def box29512_14_gram174_left : Option (Grid 12) := box29512_14_gram174_leftRows.map Grid.ofRows
private theorem box29512_14_gram174_left_eq : splitChild? row29512Orientation.signs box29512_14_gram174_run32 0 0 0 8 (192772055844521) false = box29512_14_gram174_left := by decide +kernel

private def box29512_14_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram174_run32 0 0 0 8 (192772055844521) true).map Grid.toRows)
private def box29512_14_gram174_right : Option (Grid 12) := box29512_14_gram174_rightRows.map Grid.ofRows
private theorem box29512_14_gram174_right_eq : splitChild? row29512Orientation.signs box29512_14_gram174_run32 0 0 0 8 (192772055844521) true = box29512_14_gram174_right := by decide +kernel

private def box29512_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram174_left.bind (run row29512Orientation.signs 22 0x9681867176b996b797b661a5a6847684a1847184618491836472874286429781968164814280874083408140))).map Grid.toRows)
private def box29512_14_gram175_run0 : Option (Grid 12) := box29512_14_gram175_run0Rows.map Grid.ofRows
private theorem box29512_14_gram175_run0_eq : (box29512_14_gram174_left.bind (run row29512Orientation.signs 22 0x9681867176b996b797b661a5a6847684a1847184618491836472874286429781968164814280874083408140)) = box29512_14_gram175_run0 := by decide +kernel

private theorem box29512_14_gram175_run : box29512_14_gram174_left.bind (run row29512Orientation.signs 22 0x9681867176b996b797b661a5a6847684a1847184618491836472874286429781968164814280874083408140) = box29512_14_gram175_run0 :=
  box29512_14_gram175_run0_eq

def box29512_14_gram175 : Tree 12 := .close 22 0x9681867176b996b797b661a5a6847684a1847184618491836472874286429781968164814280874083408140
private theorem box29512_14_gram175_checked : box29512_14_gram175.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram174_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram175_run (by decide +kernel)

private def box29512_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram174_right.bind (run row29512Orientation.signs 17 0x918797b6968176b996b797b676849183647287428642978196816481428083408140))).map Grid.toRows)
private def box29512_14_gram176_run0 : Option (Grid 12) := box29512_14_gram176_run0Rows.map Grid.ofRows
private theorem box29512_14_gram176_run0_eq : (box29512_14_gram174_right.bind (run row29512Orientation.signs 17 0x918797b6968176b996b797b676849183647287428642978196816481428083408140)) = box29512_14_gram176_run0 := by decide +kernel

private theorem box29512_14_gram176_run : box29512_14_gram174_right.bind (run row29512Orientation.signs 17 0x918797b6968176b996b797b676849183647287428642978196816481428083408140) = box29512_14_gram176_run0 :=
  box29512_14_gram176_run0_eq

def box29512_14_gram176 : Tree 12 := .close 17 0x918797b6968176b996b797b676849183647287428642978196816481428083408140
private theorem box29512_14_gram176_checked : box29512_14_gram176.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram174_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram176_run (by decide +kernel)

def box29512_14_gram174 : Tree 12 := .split 61 0x96b797b696b797b696b797b696b797b6768496b7648797b661a5a65196b797b6768461849681648196b7648797b661a5a65196b797b661a57684618496816481a65196b7648797b661a57684a65196b7648797b6768461849681648196b7648761a5a68476849781648161a5a184718461849183874083408140 0 8 (192772055844521) box29512_14_gram175 box29512_14_gram176
private theorem box29512_14_gram174_checked : box29512_14_gram174.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram170_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram174_run box29512_14_gram174_left_eq box29512_14_gram174_right_eq box29512_14_gram175_checked box29512_14_gram176_checked

def box29512_14_gram170 : Tree 12 := .split 11 0xa187a685a78464727681874087314280834081408130 4 8 (-79558347738528) box29512_14_gram171 box29512_14_gram174
private theorem box29512_14_gram170_checked : box29512_14_gram170.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram169_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram170_run box29512_14_gram170_left_eq box29512_14_gram170_right_eq box29512_14_gram171_checked box29512_14_gram174_checked

private def box29512_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram169_right.bind (run row29512Orientation.signs 10 0xa1747681a685a784874064828742428081408130))).map Grid.toRows)
private def box29512_14_gram177_run0 : Option (Grid 12) := box29512_14_gram177_run0Rows.map Grid.ofRows
private theorem box29512_14_gram177_run0_eq : (box29512_14_gram169_right.bind (run row29512Orientation.signs 10 0xa1747681a685a784874064828742428081408130)) = box29512_14_gram177_run0 := by decide +kernel

private theorem box29512_14_gram177_run : box29512_14_gram169_right.bind (run row29512Orientation.signs 10 0xa1747681a685a784874064828742428081408130) = box29512_14_gram177_run0 :=
  box29512_14_gram177_run0_eq

private def box29512_14_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram177_run0 0 0 4 8 (-79558347738528) false).map Grid.toRows)
private def box29512_14_gram177_left : Option (Grid 12) := box29512_14_gram177_leftRows.map Grid.ofRows
private theorem box29512_14_gram177_left_eq : splitChild? row29512Orientation.signs box29512_14_gram177_run0 0 0 4 8 (-79558347738528) false = box29512_14_gram177_left := by decide +kernel

private def box29512_14_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram177_run0 0 0 4 8 (-79558347738528) true).map Grid.toRows)
private def box29512_14_gram177_right : Option (Grid 12) := box29512_14_gram177_rightRows.map Grid.ofRows
private theorem box29512_14_gram177_right_eq : splitChild? row29512Orientation.signs box29512_14_gram177_run0 0 0 4 8 (-79558347738528) true = box29512_14_gram177_right := by decide +kernel

private def box29512_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram177_left.bind (run row29512Orientation.signs 2 0x61a5a184))).map Grid.toRows)
private def box29512_14_gram178_run0 : Option (Grid 12) := box29512_14_gram178_run0Rows.map Grid.ofRows
private theorem box29512_14_gram178_run0_eq : (box29512_14_gram177_left.bind (run row29512Orientation.signs 2 0x61a5a184)) = box29512_14_gram178_run0 := by decide +kernel

private theorem box29512_14_gram178_run : box29512_14_gram177_left.bind (run row29512Orientation.signs 2 0x61a5a184) = box29512_14_gram178_run0 :=
  box29512_14_gram178_run0_eq

private def box29512_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram178_run0 0 0 0 8 (203810299776511) false).map Grid.toRows)
private def box29512_14_gram178_left : Option (Grid 12) := box29512_14_gram178_leftRows.map Grid.ofRows
private theorem box29512_14_gram178_left_eq : splitChild? row29512Orientation.signs box29512_14_gram178_run0 0 0 0 8 (203810299776511) false = box29512_14_gram178_left := by decide +kernel

private def box29512_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram178_run0 0 0 0 8 (203810299776511) true).map Grid.toRows)
private def box29512_14_gram178_right : Option (Grid 12) := box29512_14_gram178_rightRows.map Grid.ofRows
private theorem box29512_14_gram178_right_eq : splitChild? row29512Orientation.signs box29512_14_gram178_run0 0 0 0 8 (203810299776511) true = box29512_14_gram178_right := by decide +kernel

private def box29512_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram178_left.bind (run row29512Orientation.signs 30 0x76b996b797b6768464729681648176b996b797b661a576848642978196816481a65161a5a684a1847184618491836472874264814280874083408140))).map Grid.toRows)
private def box29512_14_gram179_run0 : Option (Grid 12) := box29512_14_gram179_run0Rows.map Grid.ofRows
private theorem box29512_14_gram179_run0_eq : (box29512_14_gram178_left.bind (run row29512Orientation.signs 30 0x76b996b797b6768464729681648176b996b797b661a576848642978196816481a65161a5a684a1847184618491836472874264814280874083408140)) = box29512_14_gram179_run0 := by decide +kernel

private theorem box29512_14_gram179_run : box29512_14_gram178_left.bind (run row29512Orientation.signs 30 0x76b996b797b6768464729681648176b996b797b661a576848642978196816481a65161a5a684a1847184618491836472874264814280874083408140) = box29512_14_gram179_run0 :=
  box29512_14_gram179_run0_eq

def box29512_14_gram179 : Tree 12 := .close 30 0x76b996b797b6768464729681648176b996b797b661a576848642978196816481a65161a5a684a1847184618491836472874264814280874083408140
private theorem box29512_14_gram179_checked : box29512_14_gram179.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram178_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram179_run (by decide +kernel)

private def box29512_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram178_right.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b696b797b69681a651768461848642648196b76487768461849781648161a5a184718461849183647287424280874083408140))).map Grid.toRows)
private def box29512_14_gram180_run0 : Option (Grid 12) := box29512_14_gram180_run0Rows.map Grid.ofRows
private theorem box29512_14_gram180_run0_eq : (box29512_14_gram178_right.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b696b797b69681a651768461848642648196b76487768461849781648161a5a184718461849183647287424280874083408140)) = box29512_14_gram180_run0 := by decide +kernel

private def box29512_14_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram180_run0.bind (run row29512Orientation.signs 1 0x96b7))).map Grid.toRows)
private def box29512_14_gram180_run32 : Option (Grid 12) := box29512_14_gram180_run32Rows.map Grid.ofRows
private theorem box29512_14_gram180_run32_eq : (box29512_14_gram180_run0.bind (run row29512Orientation.signs 1 0x96b7)) = box29512_14_gram180_run32 := by decide +kernel

private theorem box29512_14_gram180_run : box29512_14_gram178_right.bind (run row29512Orientation.signs 33 0x96b797b696b797b696b797b696b797b696b797b69681a651768461848642648196b76487768461849781648161a5a184718461849183647287424280874083408140) = box29512_14_gram180_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x96b797b696b797b696b797b696b797b696b797b69681a651768461848642648196b76487768461849781648161a5a184718461849183647287424280874083408140 box29512_14_gram180_run0_eq (box29512_14_gram180_run32_eq)

private def box29512_14_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram180_run32 0 0 4 8 (-82379458042963) false).map Grid.toRows)
private def box29512_14_gram180_left : Option (Grid 12) := box29512_14_gram180_leftRows.map Grid.ofRows
private theorem box29512_14_gram180_left_eq : splitChild? row29512Orientation.signs box29512_14_gram180_run32 0 0 4 8 (-82379458042963) false = box29512_14_gram180_left := by decide +kernel

private def box29512_14_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram180_run32 0 0 4 8 (-82379458042963) true).map Grid.toRows)
private def box29512_14_gram180_right : Option (Grid 12) := box29512_14_gram180_rightRows.map Grid.ofRows
private theorem box29512_14_gram180_right_eq : splitChild? row29512Orientation.signs box29512_14_gram180_run32 0 0 4 8 (-82379458042963) true = box29512_14_gram180_right := by decide +kernel

private def box29512_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram180_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681718491838742864264814280874083408140))).map Grid.toRows)
private def box29512_14_gram181_run0 : Option (Grid 12) := box29512_14_gram181_run0Rows.map Grid.ofRows
private theorem box29512_14_gram181_run0_eq : (box29512_14_gram180_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681718491838742864264814280874083408140)) = box29512_14_gram181_run0 := by decide +kernel

private theorem box29512_14_gram181_run : box29512_14_gram180_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681718491838742864264814280874083408140) = box29512_14_gram181_run0 :=
  box29512_14_gram181_run0_eq

def box29512_14_gram181 : Tree 12 := .close 15 0x76b996b797b6768497819681718491838742864264814280874083408140
private theorem box29512_14_gram181_checked : box29512_14_gram181.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram180_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram181_run (by decide +kernel)

private def box29512_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram180_right.bind (run row29512Orientation.signs 29 0x619896b797b661a5768464728642978196816481a65176b996b797b661a57684a184718461849183647287428642978196816481428083408140))).map Grid.toRows)
private def box29512_14_gram182_run0 : Option (Grid 12) := box29512_14_gram182_run0Rows.map Grid.ofRows
private theorem box29512_14_gram182_run0_eq : (box29512_14_gram180_right.bind (run row29512Orientation.signs 29 0x619896b797b661a5768464728642978196816481a65176b996b797b661a57684a184718461849183647287428642978196816481428083408140)) = box29512_14_gram182_run0 := by decide +kernel

private theorem box29512_14_gram182_run : box29512_14_gram180_right.bind (run row29512Orientation.signs 29 0x619896b797b661a5768464728642978196816481a65176b996b797b661a57684a184718461849183647287428642978196816481428083408140) = box29512_14_gram182_run0 :=
  box29512_14_gram182_run0_eq

def box29512_14_gram182 : Tree 12 := .close 29 0x619896b797b661a5768464728642978196816481a65176b996b797b661a57684a184718461849183647287428642978196816481428083408140
private theorem box29512_14_gram182_checked : box29512_14_gram182.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram180_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram182_run (by decide +kernel)

def box29512_14_gram180 : Tree 12 := .split 33 0x96b797b696b797b696b797b696b797b696b797b69681a651768461848642648196b76487768461849781648161a5a184718461849183647287424280874083408140 4 8 (-82379458042963) box29512_14_gram181 box29512_14_gram182
private theorem box29512_14_gram180_checked : box29512_14_gram180.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram178_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram180_run box29512_14_gram180_left_eq box29512_14_gram180_right_eq box29512_14_gram181_checked box29512_14_gram182_checked

def box29512_14_gram178 : Tree 12 := .split 2 0x61a5a184 0 8 (203810299776511) box29512_14_gram179 box29512_14_gram180
private theorem box29512_14_gram178_checked : box29512_14_gram178.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram177_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram178_run box29512_14_gram178_left_eq box29512_14_gram178_right_eq box29512_14_gram179_checked box29512_14_gram180_checked

private def box29512_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram177_right.bind (run row29512Orientation.signs 4 0x768161a5a1848140))).map Grid.toRows)
private def box29512_14_gram183_run0 : Option (Grid 12) := box29512_14_gram183_run0Rows.map Grid.ofRows
private theorem box29512_14_gram183_run0_eq : (box29512_14_gram177_right.bind (run row29512Orientation.signs 4 0x768161a5a1848140)) = box29512_14_gram183_run0 := by decide +kernel

private theorem box29512_14_gram183_run : box29512_14_gram177_right.bind (run row29512Orientation.signs 4 0x768161a5a1848140) = box29512_14_gram183_run0 :=
  box29512_14_gram183_run0_eq

private def box29512_14_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram183_run0 0 0 0 8 (203810299776511) false).map Grid.toRows)
private def box29512_14_gram183_left : Option (Grid 12) := box29512_14_gram183_leftRows.map Grid.ofRows
private theorem box29512_14_gram183_left_eq : splitChild? row29512Orientation.signs box29512_14_gram183_run0 0 0 0 8 (203810299776511) false = box29512_14_gram183_left := by decide +kernel

private def box29512_14_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram183_run0 0 0 0 8 (203810299776511) true).map Grid.toRows)
private def box29512_14_gram183_right : Option (Grid 12) := box29512_14_gram183_rightRows.map Grid.ofRows
private theorem box29512_14_gram183_right_eq : splitChild? row29512Orientation.signs box29512_14_gram183_run0 0 0 0 8 (203810299776511) true = box29512_14_gram183_right := by decide +kernel

private def box29512_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram183_left.bind (run row29512Orientation.signs 23 0x8762867176b996b797b661a57684978196816481a65161a5a684a184718461849183647287426481428083408140))).map Grid.toRows)
private def box29512_14_gram184_run0 : Option (Grid 12) := box29512_14_gram184_run0Rows.map Grid.ofRows
private theorem box29512_14_gram184_run0_eq : (box29512_14_gram183_left.bind (run row29512Orientation.signs 23 0x8762867176b996b797b661a57684978196816481a65161a5a684a184718461849183647287426481428083408140)) = box29512_14_gram184_run0 := by decide +kernel

private theorem box29512_14_gram184_run : box29512_14_gram183_left.bind (run row29512Orientation.signs 23 0x8762867176b996b797b661a57684978196816481a65161a5a684a184718461849183647287426481428083408140) = box29512_14_gram184_run0 :=
  box29512_14_gram184_run0_eq

def box29512_14_gram184 : Tree 12 := .close 23 0x8762867176b996b797b661a57684978196816481a65161a5a684a184718461849183647287426481428083408140
private theorem box29512_14_gram184_checked : box29512_14_gram184.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram183_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram184_run (by decide +kernel)

private def box29512_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram183_right.bind (run row29512Orientation.signs 29 0x8764647264818671876176b996b797b676b996b797b696b797b6768497819681648161a5a1847184618491836472874264814280874083408140))).map Grid.toRows)
private def box29512_14_gram185_run0 : Option (Grid 12) := box29512_14_gram185_run0Rows.map Grid.ofRows
private theorem box29512_14_gram185_run0_eq : (box29512_14_gram183_right.bind (run row29512Orientation.signs 29 0x8764647264818671876176b996b797b676b996b797b696b797b6768497819681648161a5a1847184618491836472874264814280874083408140)) = box29512_14_gram185_run0 := by decide +kernel

private theorem box29512_14_gram185_run : box29512_14_gram183_right.bind (run row29512Orientation.signs 29 0x8764647264818671876176b996b797b676b996b797b696b797b6768497819681648161a5a1847184618491836472874264814280874083408140) = box29512_14_gram185_run0 :=
  box29512_14_gram185_run0_eq

def box29512_14_gram185 : Tree 12 := .close 29 0x8764647264818671876176b996b797b676b996b797b696b797b6768497819681648161a5a1847184618491836472874264814280874083408140
private theorem box29512_14_gram185_checked : box29512_14_gram185.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram183_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram185_run (by decide +kernel)

def box29512_14_gram183 : Tree 12 := .split 4 0x768161a5a1848140 0 8 (203810299776511) box29512_14_gram184 box29512_14_gram185
private theorem box29512_14_gram183_checked : box29512_14_gram183.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram177_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram183_run box29512_14_gram183_left_eq box29512_14_gram183_right_eq box29512_14_gram184_checked box29512_14_gram185_checked

def box29512_14_gram177 : Tree 12 := .split 10 0xa1747681a685a784874064828742428081408130 4 8 (-79558347738528) box29512_14_gram178 box29512_14_gram183
private theorem box29512_14_gram177_checked : box29512_14_gram177.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram169_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram177_run box29512_14_gram177_left_eq box29512_14_gram177_right_eq box29512_14_gram178_checked box29512_14_gram183_checked

def box29512_14_gram169 : Tree 12 := .split 0 0x0 0 8 (198291177810516) box29512_14_gram170 box29512_14_gram177
theorem box29512_14_gram169_checked : box29512_14_gram169.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram149_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram169_run box29512_14_gram169_left_eq box29512_14_gram169_right_eq box29512_14_gram170_checked box29512_14_gram177_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
