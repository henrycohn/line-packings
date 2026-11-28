module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

/-! # Gram checks for row 29512 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_13_gram166_run : box29512_13_gram56_right.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram56_right :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram56_right

private def box29512_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram56_right 0 0 0 8 (164640929912196) false).map Grid.toRows)
private def box29512_13_gram166_left : Option (Grid 12) := box29512_13_gram166_leftRows.map Grid.ofRows
private theorem box29512_13_gram166_left_eq : splitChild? row29512Orientation.signs box29512_13_gram56_right 0 0 0 8 (164640929912196) false = box29512_13_gram166_left := by decide +kernel

private def box29512_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram56_right 0 0 0 8 (164640929912196) true).map Grid.toRows)
private def box29512_13_gram166_right : Option (Grid 12) := box29512_13_gram166_rightRows.map Grid.ofRows
private theorem box29512_13_gram166_right_eq : splitChild? row29512Orientation.signs box29512_13_gram56_right 0 0 0 8 (164640929912196) true = box29512_13_gram166_right := by decide +kernel

private def box29512_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram166_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_13_gram167_run0 : Option (Grid 12) := box29512_13_gram167_run0Rows.map Grid.ofRows
private theorem box29512_13_gram167_run0_eq : (box29512_13_gram166_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_13_gram167_run0 := by decide +kernel

private theorem box29512_13_gram167_run : box29512_13_gram166_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_13_gram167_run0 :=
  box29512_13_gram167_run0_eq

private def box29512_13_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram167_run0 0 0 4 8 (-50342003818984) false).map Grid.toRows)
private def box29512_13_gram167_left : Option (Grid 12) := box29512_13_gram167_leftRows.map Grid.ofRows
private theorem box29512_13_gram167_left_eq : splitChild? row29512Orientation.signs box29512_13_gram167_run0 0 0 4 8 (-50342003818984) false = box29512_13_gram167_left := by decide +kernel

private def box29512_13_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram167_run0 0 0 4 8 (-50342003818984) true).map Grid.toRows)
private def box29512_13_gram167_right : Option (Grid 12) := box29512_13_gram167_rightRows.map Grid.ofRows
private theorem box29512_13_gram167_right_eq : splitChild? row29512Orientation.signs box29512_13_gram167_run0 0 0 4 8 (-50342003818984) true = box29512_13_gram167_right := by decide +kernel

private def box29512_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram167_left.bind (run row29512Orientation.signs 25 0xa165a18461846472648084704270817086408140714087206487a1877682708280728740a68587a4a740a082a28442808140))).map Grid.toRows)
private def box29512_13_gram168_run0 : Option (Grid 12) := box29512_13_gram168_run0Rows.map Grid.ofRows
private theorem box29512_13_gram168_run0_eq : (box29512_13_gram167_left.bind (run row29512Orientation.signs 25 0xa165a18461846472648084704270817086408140714087206487a1877682708280728740a68587a4a740a082a28442808140)) = box29512_13_gram168_run0 := by decide +kernel

private theorem box29512_13_gram168_run : box29512_13_gram167_left.bind (run row29512Orientation.signs 25 0xa165a18461846472648084704270817086408140714087206487a1877682708280728740a68587a4a740a082a28442808140) = box29512_13_gram168_run0 :=
  box29512_13_gram168_run0_eq

def box29512_13_gram168 : Tree 12 := .close 25 0xa165a18461846472648084704270817086408140714087206487a1877682708280728740a68587a4a740a082a28442808140
private theorem box29512_13_gram168_checked : box29512_13_gram168.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram167_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram168_run (by decide +kernel)

private def box29512_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram167_right.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_13_gram169_run0 : Option (Grid 12) := box29512_13_gram169_run0Rows.map Grid.ofRows
private theorem box29512_13_gram169_run0_eq : (box29512_13_gram167_right.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_13_gram169_run0 := by decide +kernel

private theorem box29512_13_gram169_run : box29512_13_gram167_right.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_13_gram169_run0 :=
  box29512_13_gram169_run0_eq

def box29512_13_gram169 : Tree 12 := .close 3 0x847242808740
private theorem box29512_13_gram169_checked : box29512_13_gram169.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram167_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram169_run (by decide +kernel)

def box29512_13_gram167 : Tree 12 := .split 1 0x8130 4 8 (-50342003818984) box29512_13_gram168 box29512_13_gram169
private theorem box29512_13_gram167_checked : box29512_13_gram167.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram166_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram167_run box29512_13_gram167_left_eq box29512_13_gram167_right_eq box29512_13_gram168_checked box29512_13_gram169_checked

private def box29512_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram166_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_13_gram170_run0 : Option (Grid 12) := box29512_13_gram170_run0Rows.map Grid.ofRows
private theorem box29512_13_gram170_run0_eq : (box29512_13_gram166_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_13_gram170_run0 := by decide +kernel

private theorem box29512_13_gram170_run : box29512_13_gram166_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_13_gram170_run0 :=
  box29512_13_gram170_run0_eq

private def box29512_13_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram170_run0 0 0 4 8 (-50342003818984) false).map Grid.toRows)
private def box29512_13_gram170_left : Option (Grid 12) := box29512_13_gram170_leftRows.map Grid.ofRows
private theorem box29512_13_gram170_left_eq : splitChild? row29512Orientation.signs box29512_13_gram170_run0 0 0 4 8 (-50342003818984) false = box29512_13_gram170_left := by decide +kernel

private def box29512_13_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram170_run0 0 0 4 8 (-50342003818984) true).map Grid.toRows)
private def box29512_13_gram170_right : Option (Grid 12) := box29512_13_gram170_rightRows.map Grid.ofRows
private theorem box29512_13_gram170_right_eq : splitChild? row29512Orientation.signs box29512_13_gram170_run0 0 0 4 8 (-50342003818984) true = box29512_13_gram170_right := by decide +kernel

private theorem box29512_13_gram171_run : box29512_13_gram170_left.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram170_left :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram170_left

private def box29512_13_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram170_left 0 0 0 8 (186800457873884) false).map Grid.toRows)
private def box29512_13_gram171_left : Option (Grid 12) := box29512_13_gram171_leftRows.map Grid.ofRows
private theorem box29512_13_gram171_left_eq : splitChild? row29512Orientation.signs box29512_13_gram170_left 0 0 0 8 (186800457873884) false = box29512_13_gram171_left := by decide +kernel

private def box29512_13_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram170_left 0 0 0 8 (186800457873884) true).map Grid.toRows)
private def box29512_13_gram171_right : Option (Grid 12) := box29512_13_gram171_rightRows.map Grid.ofRows
private theorem box29512_13_gram171_right_eq : splitChild? row29512Orientation.signs box29512_13_gram170_left 0 0 0 8 (186800457873884) true = box29512_13_gram171_right := by decide +kernel

private def box29512_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram171_left.bind (run row29512Orientation.signs 21 0x61a5a041a140a165648761877681648161a5a084a1876187a087a685a784718487408742428081408130))).map Grid.toRows)
private def box29512_13_gram172_run0 : Option (Grid 12) := box29512_13_gram172_run0Rows.map Grid.ofRows
private theorem box29512_13_gram172_run0_eq : (box29512_13_gram171_left.bind (run row29512Orientation.signs 21 0x61a5a041a140a165648761877681648161a5a084a1876187a087a685a784718487408742428081408130)) = box29512_13_gram172_run0 := by decide +kernel

private theorem box29512_13_gram172_run : box29512_13_gram171_left.bind (run row29512Orientation.signs 21 0x61a5a041a140a165648761877681648161a5a084a1876187a087a685a784718487408742428081408130) = box29512_13_gram172_run0 :=
  box29512_13_gram172_run0_eq

private def box29512_13_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram172_run0 0 0 4 8 (-61671859677312) false).map Grid.toRows)
private def box29512_13_gram172_left : Option (Grid 12) := box29512_13_gram172_leftRows.map Grid.ofRows
private theorem box29512_13_gram172_left_eq : splitChild? row29512Orientation.signs box29512_13_gram172_run0 0 0 4 8 (-61671859677312) false = box29512_13_gram172_left := by decide +kernel

private def box29512_13_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram172_run0 0 0 4 8 (-61671859677312) true).map Grid.toRows)
private def box29512_13_gram172_right : Option (Grid 12) := box29512_13_gram172_rightRows.map Grid.ofRows
private theorem box29512_13_gram172_right_eq : splitChild? row29512Orientation.signs box29512_13_gram172_run0 0 0 4 8 (-61671859677312) true = box29512_13_gram172_right := by decide +kernel

private def box29512_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram172_left.bind (run row29512Orientation.signs 32 0x903191b7b16590439781b5819481b871b19885a6b58661a5b16585a481a454a1b891b871a651a1406187b58661a5b165a16585a481a454a1a651a0416187b586b18661a5a16585a481a454a354a17681a651a341a140618761a5a1657684a18471846184a08464818140))).map Grid.toRows)
private def box29512_13_gram173_run0 : Option (Grid 12) := box29512_13_gram173_run0Rows.map Grid.ofRows
private theorem box29512_13_gram173_run0_eq : (box29512_13_gram172_left.bind (run row29512Orientation.signs 32 0x903191b7b16590439781b5819481b871b19885a6b58661a5b16585a481a454a1b891b871a651a1406187b58661a5b165a16585a481a454a1a651a0416187b586b18661a5a16585a481a454a354a17681a651a341a140618761a5a1657684a18471846184a08464818140)) = box29512_13_gram173_run0 := by decide +kernel

private def box29512_13_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram173_run0.bind (run row29512Orientation.signs 21 0x903191b7b16590439781b5819481b871b19885a6b58661a5b16585a481a454a1b891b871a651a1406187))).map Grid.toRows)
private def box29512_13_gram173_run32 : Option (Grid 12) := box29512_13_gram173_run32Rows.map Grid.ofRows
private theorem box29512_13_gram173_run32_eq : (box29512_13_gram173_run0.bind (run row29512Orientation.signs 21 0x903191b7b16590439781b5819481b871b19885a6b58661a5b16585a481a454a1b891b871a651a1406187)) = box29512_13_gram173_run32 := by decide +kernel

private theorem box29512_13_gram173_run : box29512_13_gram172_left.bind (run row29512Orientation.signs 53 0x903191b7b16590439781b5819481b871b19885a6b58661a5b16585a481a454a1b891b871a651a1406187b58661a5b165a16585a481a454a1a651a0416187b586b18661a5a16585a481a454a354a17681a651a341a140618761a5a1657684a18471846184a08464818140) = box29512_13_gram173_run32 :=
  run_from_eq row29512Orientation.signs 32 21 0x903191b7b16590439781b5819481b871b19885a6b58661a5b16585a481a454a1b891b871a651a1406187b58661a5b165a16585a481a454a1a651a0416187b586b18661a5a16585a481a454a354a17681a651a341a140618761a5a1657684a18471846184a08464818140 box29512_13_gram173_run0_eq (box29512_13_gram173_run32_eq)

def box29512_13_gram173 : Tree 12 := .close 53 0x903191b7b16590439781b5819481b871b19885a6b58661a5b16585a481a454a1b891b871a651a1406187b58661a5b165a16585a481a454a1a651a0416187b586b18661a5a16585a481a454a354a17681a651a341a140618761a5a1657684a18471846184a08464818140
private theorem box29512_13_gram173_checked : box29512_13_gram173.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram172_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram173_run (by decide +kernel)

private def box29512_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram172_right.bind (run row29512Orientation.signs 21 0x91b7b165b521b197b186b876b276b16597817681526161872187b58661a57684a1847184648187408140))).map Grid.toRows)
private def box29512_13_gram174_run0 : Option (Grid 12) := box29512_13_gram174_run0Rows.map Grid.ofRows
private theorem box29512_13_gram174_run0_eq : (box29512_13_gram172_right.bind (run row29512Orientation.signs 21 0x91b7b165b521b197b186b876b276b16597817681526161872187b58661a57684a1847184648187408140)) = box29512_13_gram174_run0 := by decide +kernel

private theorem box29512_13_gram174_run : box29512_13_gram172_right.bind (run row29512Orientation.signs 21 0x91b7b165b521b197b186b876b276b16597817681526161872187b58661a57684a1847184648187408140) = box29512_13_gram174_run0 :=
  box29512_13_gram174_run0_eq

def box29512_13_gram174 : Tree 12 := .close 21 0x91b7b165b521b197b186b876b276b16597817681526161872187b58661a57684a1847184648187408140
private theorem box29512_13_gram174_checked : box29512_13_gram174.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram172_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram174_run (by decide +kernel)

def box29512_13_gram172 : Tree 12 := .split 21 0x61a5a041a140a165648761877681648161a5a084a1876187a087a685a784718487408742428081408130 4 8 (-61671859677312) box29512_13_gram173 box29512_13_gram174
private theorem box29512_13_gram172_checked : box29512_13_gram172.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram171_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram172_run box29512_13_gram172_left_eq box29512_13_gram172_right_eq box29512_13_gram173_checked box29512_13_gram174_checked

private def box29512_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram171_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_13_gram175_run0 : Option (Grid 12) := box29512_13_gram175_run0Rows.map Grid.ofRows
private theorem box29512_13_gram175_run0_eq : (box29512_13_gram171_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_13_gram175_run0 := by decide +kernel

private theorem box29512_13_gram175_run : box29512_13_gram171_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_13_gram175_run0 :=
  box29512_13_gram175_run0_eq

private def box29512_13_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram175_run0 0 0 4 8 (-61671859677312) false).map Grid.toRows)
private def box29512_13_gram175_left : Option (Grid 12) := box29512_13_gram175_leftRows.map Grid.ofRows
private theorem box29512_13_gram175_left_eq : splitChild? row29512Orientation.signs box29512_13_gram175_run0 0 0 4 8 (-61671859677312) false = box29512_13_gram175_left := by decide +kernel

private def box29512_13_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram175_run0 0 0 4 8 (-61671859677312) true).map Grid.toRows)
private def box29512_13_gram175_right : Option (Grid 12) := box29512_13_gram175_rightRows.map Grid.ofRows
private theorem box29512_13_gram175_right_eq : splitChild? row29512Orientation.signs box29512_13_gram175_run0 0 0 4 8 (-61671859677312) true = box29512_13_gram175_right := by decide +kernel

private def box29512_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram175_left.bind (run row29512Orientation.signs 2 0x87424280))).map Grid.toRows)
private def box29512_13_gram176_run0 : Option (Grid 12) := box29512_13_gram176_run0Rows.map Grid.ofRows
private theorem box29512_13_gram176_run0_eq : (box29512_13_gram175_left.bind (run row29512Orientation.signs 2 0x87424280)) = box29512_13_gram176_run0 := by decide +kernel

private theorem box29512_13_gram176_run : box29512_13_gram175_left.bind (run row29512Orientation.signs 2 0x87424280) = box29512_13_gram176_run0 :=
  box29512_13_gram176_run0_eq

private def box29512_13_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram176_run0 0 0 0 8 (197880221854728) false).map Grid.toRows)
private def box29512_13_gram176_left : Option (Grid 12) := box29512_13_gram176_leftRows.map Grid.ofRows
private theorem box29512_13_gram176_left_eq : splitChild? row29512Orientation.signs box29512_13_gram176_run0 0 0 0 8 (197880221854728) false = box29512_13_gram176_left := by decide +kernel

private def box29512_13_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram176_run0 0 0 0 8 (197880221854728) true).map Grid.toRows)
private def box29512_13_gram176_right : Option (Grid 12) := box29512_13_gram176_rightRows.map Grid.ofRows
private theorem box29512_13_gram176_right_eq : splitChild? row29512Orientation.signs box29512_13_gram176_run0 0 0 0 8 (197880221854728) true = box29512_13_gram176_right := by decide +kernel

private def box29512_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram176_left.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b67684618496b76487968176816481648761a5a18497817681a187a685a7847184874081408130))).map Grid.toRows)
private def box29512_13_gram177_run0 : Option (Grid 12) := box29512_13_gram177_run0Rows.map Grid.ofRows
private theorem box29512_13_gram177_run0_eq : (box29512_13_gram176_left.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b67684618496b76487968176816481648761a5a18497817681a187a685a7847184874081408130)) = box29512_13_gram177_run0 := by decide +kernel

private def box29512_13_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram177_run0.bind (run row29512Orientation.signs 1 0x96b7))).map Grid.toRows)
private def box29512_13_gram177_run32 : Option (Grid 12) := box29512_13_gram177_run32Rows.map Grid.ofRows
private theorem box29512_13_gram177_run32_eq : (box29512_13_gram177_run0.bind (run row29512Orientation.signs 1 0x96b7)) = box29512_13_gram177_run32 := by decide +kernel

private theorem box29512_13_gram177_run : box29512_13_gram176_left.bind (run row29512Orientation.signs 33 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b67684618496b76487968176816481648761a5a18497817681a187a685a7847184874081408130) = box29512_13_gram177_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b67684618496b76487968176816481648761a5a18497817681a187a685a7847184874081408130 box29512_13_gram177_run0_eq (box29512_13_gram177_run32_eq)

private def box29512_13_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram177_run32 0 0 4 8 (-67336787606476) false).map Grid.toRows)
private def box29512_13_gram177_left : Option (Grid 12) := box29512_13_gram177_leftRows.map Grid.ofRows
private theorem box29512_13_gram177_left_eq : splitChild? row29512Orientation.signs box29512_13_gram177_run32 0 0 4 8 (-67336787606476) false = box29512_13_gram177_left := by decide +kernel

private def box29512_13_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram177_run32 0 0 4 8 (-67336787606476) true).map Grid.toRows)
private def box29512_13_gram177_right : Option (Grid 12) := box29512_13_gram177_rightRows.map Grid.ofRows
private theorem box29512_13_gram177_right_eq : splitChild? row29512Orientation.signs box29512_13_gram177_run32 0 0 4 8 (-67336787606476) true = box29512_13_gram177_right := by decide +kernel

private def box29512_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram177_left.bind (run row29512Orientation.signs 12 0x76b996b797b676849681648161a5a684a184918383408140))).map Grid.toRows)
private def box29512_13_gram178_run0 : Option (Grid 12) := box29512_13_gram178_run0Rows.map Grid.ofRows
private theorem box29512_13_gram178_run0_eq : (box29512_13_gram177_left.bind (run row29512Orientation.signs 12 0x76b996b797b676849681648161a5a684a184918383408140)) = box29512_13_gram178_run0 := by decide +kernel

private theorem box29512_13_gram178_run : box29512_13_gram177_left.bind (run row29512Orientation.signs 12 0x76b996b797b676849681648161a5a684a184918383408140) = box29512_13_gram178_run0 :=
  box29512_13_gram178_run0_eq

def box29512_13_gram178 : Tree 12 := .close 12 0x76b996b797b676849681648161a5a684a184918383408140
private theorem box29512_13_gram178_checked : box29512_13_gram178.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram177_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram178_run (by decide +kernel)

private def box29512_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram177_right.bind (run row29512Orientation.signs 16 0x8062867176b996b797b661a5a6847684a1847184608497819681648187408140))).map Grid.toRows)
private def box29512_13_gram179_run0 : Option (Grid 12) := box29512_13_gram179_run0Rows.map Grid.ofRows
private theorem box29512_13_gram179_run0_eq : (box29512_13_gram177_right.bind (run row29512Orientation.signs 16 0x8062867176b996b797b661a5a6847684a1847184608497819681648187408140)) = box29512_13_gram179_run0 := by decide +kernel

private theorem box29512_13_gram179_run : box29512_13_gram177_right.bind (run row29512Orientation.signs 16 0x8062867176b996b797b661a5a6847684a1847184608497819681648187408140) = box29512_13_gram179_run0 :=
  box29512_13_gram179_run0_eq

def box29512_13_gram179 : Tree 12 := .close 16 0x8062867176b996b797b661a5a6847684a1847184608497819681648187408140
private theorem box29512_13_gram179_checked : box29512_13_gram179.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram177_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram179_run (by decide +kernel)

def box29512_13_gram177 : Tree 12 := .split 33 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b67684618496b76487968176816481648761a5a18497817681a187a685a7847184874081408130 4 8 (-67336787606476) box29512_13_gram178 box29512_13_gram179
private theorem box29512_13_gram177_checked : box29512_13_gram177.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram176_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram177_run box29512_13_gram177_left_eq box29512_13_gram177_right_eq box29512_13_gram178_checked box29512_13_gram179_checked

private def box29512_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram176_right.bind (run row29512Orientation.signs 16 0x64877681648161a5a140a130a6857184a084a0828740a2848742428081408130))).map Grid.toRows)
private def box29512_13_gram180_run0 : Option (Grid 12) := box29512_13_gram180_run0Rows.map Grid.ofRows
private theorem box29512_13_gram180_run0_eq : (box29512_13_gram176_right.bind (run row29512Orientation.signs 16 0x64877681648161a5a140a130a6857184a084a0828740a2848742428081408130)) = box29512_13_gram180_run0 := by decide +kernel

private theorem box29512_13_gram180_run : box29512_13_gram176_right.bind (run row29512Orientation.signs 16 0x64877681648161a5a140a130a6857184a084a0828740a2848742428081408130) = box29512_13_gram180_run0 :=
  box29512_13_gram180_run0_eq

private def box29512_13_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram180_run0 0 0 4 8 (-67336787606476) false).map Grid.toRows)
private def box29512_13_gram180_left : Option (Grid 12) := box29512_13_gram180_leftRows.map Grid.ofRows
private theorem box29512_13_gram180_left_eq : splitChild? row29512Orientation.signs box29512_13_gram180_run0 0 0 4 8 (-67336787606476) false = box29512_13_gram180_left := by decide +kernel

private def box29512_13_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram180_run0 0 0 4 8 (-67336787606476) true).map Grid.toRows)
private def box29512_13_gram180_right : Option (Grid 12) := box29512_13_gram180_rightRows.map Grid.ofRows
private theorem box29512_13_gram180_right_eq : splitChild? row29512Orientation.signs box29512_13_gram180_run0 0 0 4 8 (-67336787606476) true = box29512_13_gram180_right := by decide +kernel

private def box29512_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram180_left.bind (run row29512Orientation.signs 19 0x96b797b696b797b696b797b6968196b776849781648161a5a184718461849183648183408140))).map Grid.toRows)
private def box29512_13_gram181_run0 : Option (Grid 12) := box29512_13_gram181_run0Rows.map Grid.ofRows
private theorem box29512_13_gram181_run0_eq : (box29512_13_gram180_left.bind (run row29512Orientation.signs 19 0x96b797b696b797b696b797b6968196b776849781648161a5a184718461849183648183408140)) = box29512_13_gram181_run0 := by decide +kernel

private theorem box29512_13_gram181_run : box29512_13_gram180_left.bind (run row29512Orientation.signs 19 0x96b797b696b797b696b797b6968196b776849781648161a5a184718461849183648183408140) = box29512_13_gram181_run0 :=
  box29512_13_gram181_run0_eq

private def box29512_13_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram181_run0 0 0 0 8 (203420103845150) false).map Grid.toRows)
private def box29512_13_gram181_left : Option (Grid 12) := box29512_13_gram181_leftRows.map Grid.ofRows
private theorem box29512_13_gram181_left_eq : splitChild? row29512Orientation.signs box29512_13_gram181_run0 0 0 0 8 (203420103845150) false = box29512_13_gram181_left := by decide +kernel

private def box29512_13_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram181_run0 0 0 0 8 (203420103845150) true).map Grid.toRows)
private def box29512_13_gram181_right : Option (Grid 12) := box29512_13_gram181_rightRows.map Grid.ofRows
private theorem box29512_13_gram181_right_eq : splitChild? row29512Orientation.signs box29512_13_gram181_run0 0 0 0 8 (203420103845150) true = box29512_13_gram181_right := by decide +kernel

private def box29512_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram181_left.bind (run row29512Orientation.signs 26 0x918797b67684647297819681648176b996b797b661a5a6847684a184718461849183647287429781968164814280874083408140))).map Grid.toRows)
private def box29512_13_gram182_run0 : Option (Grid 12) := box29512_13_gram182_run0Rows.map Grid.ofRows
private theorem box29512_13_gram182_run0_eq : (box29512_13_gram181_left.bind (run row29512Orientation.signs 26 0x918797b67684647297819681648176b996b797b661a5a6847684a184718461849183647287429781968164814280874083408140)) = box29512_13_gram182_run0 := by decide +kernel

private theorem box29512_13_gram182_run : box29512_13_gram181_left.bind (run row29512Orientation.signs 26 0x918797b67684647297819681648176b996b797b661a5a6847684a184718461849183647287429781968164814280874083408140) = box29512_13_gram182_run0 :=
  box29512_13_gram182_run0_eq

def box29512_13_gram182 : Tree 12 := .close 26 0x918797b67684647297819681648176b996b797b661a5a6847684a184718461849183647287429781968164814280874083408140
private theorem box29512_13_gram182_checked : box29512_13_gram182.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram181_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram182_run (by decide +kernel)

private def box29512_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram181_right.bind (run row29512Orientation.signs 11 0x76b996b797b676849781968191838742428083408140))).map Grid.toRows)
private def box29512_13_gram183_run0 : Option (Grid 12) := box29512_13_gram183_run0Rows.map Grid.ofRows
private theorem box29512_13_gram183_run0_eq : (box29512_13_gram181_right.bind (run row29512Orientation.signs 11 0x76b996b797b676849781968191838742428083408140)) = box29512_13_gram183_run0 := by decide +kernel

private theorem box29512_13_gram183_run : box29512_13_gram181_right.bind (run row29512Orientation.signs 11 0x76b996b797b676849781968191838742428083408140) = box29512_13_gram183_run0 :=
  box29512_13_gram183_run0_eq

def box29512_13_gram183 : Tree 12 := .close 11 0x76b996b797b676849781968191838742428083408140
private theorem box29512_13_gram183_checked : box29512_13_gram183.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram181_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram183_run (by decide +kernel)

def box29512_13_gram181 : Tree 12 := .split 19 0x96b797b696b797b696b797b6968196b776849781648161a5a184718461849183648183408140 0 8 (203420103845150) box29512_13_gram182 box29512_13_gram183
private theorem box29512_13_gram181_checked : box29512_13_gram181.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram180_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram181_run box29512_13_gram181_left_eq box29512_13_gram181_right_eq box29512_13_gram182_checked box29512_13_gram183_checked

private def box29512_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram180_right.bind (run row29512Orientation.signs 32 0x8671874076b996b797b676847184706287919781874076b996b7648797b6768471847062879176b996b797b696b797b676849681648196b797b66184608496b7648797b6768497819681648196b7648761a57684a18471846184918397816481874083408140))).map Grid.toRows)
private def box29512_13_gram184_run0 : Option (Grid 12) := box29512_13_gram184_run0Rows.map Grid.ofRows
private theorem box29512_13_gram184_run0_eq : (box29512_13_gram180_right.bind (run row29512Orientation.signs 32 0x8671874076b996b797b676847184706287919781874076b996b7648797b6768471847062879176b996b797b696b797b676849681648196b797b66184608496b7648797b6768497819681648196b7648761a57684a18471846184918397816481874083408140)) = box29512_13_gram184_run0 := by decide +kernel

private def box29512_13_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram184_run0.bind (run row29512Orientation.signs 19 0x8671874076b996b797b676847184706287919781874076b996b7648797b67684718470628791))).map Grid.toRows)
private def box29512_13_gram184_run32 : Option (Grid 12) := box29512_13_gram184_run32Rows.map Grid.ofRows
private theorem box29512_13_gram184_run32_eq : (box29512_13_gram184_run0.bind (run row29512Orientation.signs 19 0x8671874076b996b797b676847184706287919781874076b996b7648797b67684718470628791)) = box29512_13_gram184_run32 := by decide +kernel

private theorem box29512_13_gram184_run : box29512_13_gram180_right.bind (run row29512Orientation.signs 51 0x8671874076b996b797b676847184706287919781874076b996b7648797b6768471847062879176b996b797b696b797b676849681648196b797b66184608496b7648797b6768497819681648196b7648761a57684a18471846184918397816481874083408140) = box29512_13_gram184_run32 :=
  run_from_eq row29512Orientation.signs 32 19 0x8671874076b996b797b676847184706287919781874076b996b7648797b6768471847062879176b996b797b696b797b676849681648196b797b66184608496b7648797b6768497819681648196b7648761a57684a18471846184918397816481874083408140 box29512_13_gram184_run0_eq (box29512_13_gram184_run32_eq)

def box29512_13_gram184 : Tree 12 := .close 51 0x8671874076b996b797b676847184706287919781874076b996b7648797b6768471847062879176b996b797b696b797b676849681648196b797b66184608496b7648797b6768497819681648196b7648761a57684a18471846184918397816481874083408140
private theorem box29512_13_gram184_checked : box29512_13_gram184.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram180_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram184_run (by decide +kernel)

def box29512_13_gram180 : Tree 12 := .split 16 0x64877681648161a5a140a130a6857184a084a0828740a2848742428081408130 4 8 (-67336787606476) box29512_13_gram181 box29512_13_gram184
private theorem box29512_13_gram180_checked : box29512_13_gram180.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram176_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram180_run box29512_13_gram180_left_eq box29512_13_gram180_right_eq box29512_13_gram181_checked box29512_13_gram184_checked

def box29512_13_gram176 : Tree 12 := .split 2 0x87424280 0 8 (197880221854728) box29512_13_gram177 box29512_13_gram180
private theorem box29512_13_gram176_checked : box29512_13_gram176.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram175_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram176_run box29512_13_gram176_left_eq box29512_13_gram176_right_eq box29512_13_gram177_checked box29512_13_gram180_checked

private def box29512_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram175_right.bind (run row29512Orientation.signs 6 0xa074a7848740a28487424280))).map Grid.toRows)
private def box29512_13_gram185_run0 : Option (Grid 12) := box29512_13_gram185_run0Rows.map Grid.ofRows
private theorem box29512_13_gram185_run0_eq : (box29512_13_gram175_right.bind (run row29512Orientation.signs 6 0xa074a7848740a28487424280)) = box29512_13_gram185_run0 := by decide +kernel

private theorem box29512_13_gram185_run : box29512_13_gram175_right.bind (run row29512Orientation.signs 6 0xa074a7848740a28487424280) = box29512_13_gram185_run0 :=
  box29512_13_gram185_run0_eq

private def box29512_13_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram185_run0 0 0 0 8 (197880221854728) false).map Grid.toRows)
private def box29512_13_gram185_left : Option (Grid 12) := box29512_13_gram185_leftRows.map Grid.ofRows
private theorem box29512_13_gram185_left_eq : splitChild? row29512Orientation.signs box29512_13_gram185_run0 0 0 0 8 (197880221854728) false = box29512_13_gram185_left := by decide +kernel

private def box29512_13_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram185_run0 0 0 0 8 (197880221854728) true).map Grid.toRows)
private def box29512_13_gram185_right : Option (Grid 12) := box29512_13_gram185_rightRows.map Grid.ofRows
private theorem box29512_13_gram185_right_eq : splitChild? row29512Orientation.signs box29512_13_gram185_run0 0 0 0 8 (197880221854728) true = box29512_13_gram185_right := by decide +kernel

private def box29512_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram185_left.bind (run row29512Orientation.signs 32 0x903191b7b165b521b19797b6b276b1657684b1846184b174978196b7b497648797b6b896b58685a4768491439781968194816481548154a096b76487618785a6a684914354a1978176819481648161a5a18452a350a39143a672a340a1306487a28471842184a08490837682a08294816481428032808740834081408130))).map Grid.toRows)
private def box29512_13_gram186_run0 : Option (Grid 12) := box29512_13_gram186_run0Rows.map Grid.ofRows
private theorem box29512_13_gram186_run0_eq : (box29512_13_gram185_left.bind (run row29512Orientation.signs 32 0x903191b7b165b521b19797b6b276b1657684b1846184b174978196b7b497648797b6b896b58685a4768491439781968194816481548154a096b76487618785a6a684914354a1978176819481648161a5a18452a350a39143a672a340a1306487a28471842184a08490837682a08294816481428032808740834081408130)) = box29512_13_gram186_run0 := by decide +kernel

private def box29512_13_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram186_run0.bind (run row29512Orientation.signs 31 0x903191b7b165b521b19797b6b276b1657684b1846184b174978196b7b497648797b6b896b58685a4768491439781968194816481548154a096b764876187))).map Grid.toRows)
private def box29512_13_gram186_run32 : Option (Grid 12) := box29512_13_gram186_run32Rows.map Grid.ofRows
private theorem box29512_13_gram186_run32_eq : (box29512_13_gram186_run0.bind (run row29512Orientation.signs 31 0x903191b7b165b521b19797b6b276b1657684b1846184b174978196b7b497648797b6b896b58685a4768491439781968194816481548154a096b764876187)) = box29512_13_gram186_run32 := by decide +kernel

private theorem box29512_13_gram186_run : box29512_13_gram185_left.bind (run row29512Orientation.signs 63 0x903191b7b165b521b19797b6b276b1657684b1846184b174978196b7b497648797b6b896b58685a4768491439781968194816481548154a096b76487618785a6a684914354a1978176819481648161a5a18452a350a39143a672a340a1306487a28471842184a08490837682a08294816481428032808740834081408130) = box29512_13_gram186_run32 :=
  run_from_eq row29512Orientation.signs 32 31 0x903191b7b165b521b19797b6b276b1657684b1846184b174978196b7b497648797b6b896b58685a4768491439781968194816481548154a096b76487618785a6a684914354a1978176819481648161a5a18452a350a39143a672a340a1306487a28471842184a08490837682a08294816481428032808740834081408130 box29512_13_gram186_run0_eq (box29512_13_gram186_run32_eq)

def box29512_13_gram186 : Tree 12 := .close 63 0x903191b7b165b521b19797b6b276b1657684b1846184b174978196b7b497648797b6b896b58685a4768491439781968194816481548154a096b76487618785a6a684914354a1978176819481648161a5a18452a350a39143a672a340a1306487a28471842184a08490837682a08294816481428032808740834081408130
private theorem box29512_13_gram186_checked : box29512_13_gram186.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram185_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram186_run (by decide +kernel)

private def box29512_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram185_right.bind (run row29512Orientation.signs 10 0x61846487768161a5a140a1307184a08481408130))).map Grid.toRows)
private def box29512_13_gram187_run0 : Option (Grid 12) := box29512_13_gram187_run0Rows.map Grid.ofRows
private theorem box29512_13_gram187_run0_eq : (box29512_13_gram185_right.bind (run row29512Orientation.signs 10 0x61846487768161a5a140a1307184a08481408130)) = box29512_13_gram187_run0 := by decide +kernel

private theorem box29512_13_gram187_run : box29512_13_gram185_right.bind (run row29512Orientation.signs 10 0x61846487768161a5a140a1307184a08481408130) = box29512_13_gram187_run0 :=
  box29512_13_gram187_run0_eq

private def box29512_13_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram187_run0 0 0 4 8 (-56006931748148) false).map Grid.toRows)
private def box29512_13_gram187_left : Option (Grid 12) := box29512_13_gram187_leftRows.map Grid.ofRows
private theorem box29512_13_gram187_left_eq : splitChild? row29512Orientation.signs box29512_13_gram187_run0 0 0 4 8 (-56006931748148) false = box29512_13_gram187_left := by decide +kernel

private def box29512_13_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram187_run0 0 0 4 8 (-56006931748148) true).map Grid.toRows)
private def box29512_13_gram187_right : Option (Grid 12) := box29512_13_gram187_rightRows.map Grid.ofRows
private theorem box29512_13_gram187_right_eq : splitChild? row29512Orientation.signs box29512_13_gram187_run0 0 0 4 8 (-56006931748148) true = box29512_13_gram187_right := by decide +kernel

private def box29512_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram187_left.bind (run row29512Orientation.signs 32 0x70647082608264728762768164818671874076b996b797b676847062968176b996b7648797b676846184608497819681648196b7648761a5a6847684a18471846184918397816481428083408140))).map Grid.toRows)
private def box29512_13_gram188_run0 : Option (Grid 12) := box29512_13_gram188_run0Rows.map Grid.ofRows
private theorem box29512_13_gram188_run0_eq : (box29512_13_gram187_left.bind (run row29512Orientation.signs 32 0x70647082608264728762768164818671874076b996b797b676847062968176b996b7648797b676846184608497819681648196b7648761a5a6847684a18471846184918397816481428083408140)) = box29512_13_gram188_run0 := by decide +kernel

private def box29512_13_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram188_run0.bind (run row29512Orientation.signs 7 0x7064708260826472876276816481))).map Grid.toRows)
private def box29512_13_gram188_run32 : Option (Grid 12) := box29512_13_gram188_run32Rows.map Grid.ofRows
private theorem box29512_13_gram188_run32_eq : (box29512_13_gram188_run0.bind (run row29512Orientation.signs 7 0x7064708260826472876276816481)) = box29512_13_gram188_run32 := by decide +kernel

private theorem box29512_13_gram188_run : box29512_13_gram187_left.bind (run row29512Orientation.signs 39 0x70647082608264728762768164818671874076b996b797b676847062968176b996b7648797b676846184608497819681648196b7648761a5a6847684a18471846184918397816481428083408140) = box29512_13_gram188_run32 :=
  run_from_eq row29512Orientation.signs 32 7 0x70647082608264728762768164818671874076b996b797b676847062968176b996b7648797b676846184608497819681648196b7648761a5a6847684a18471846184918397816481428083408140 box29512_13_gram188_run0_eq (box29512_13_gram188_run32_eq)

def box29512_13_gram188 : Tree 12 := .close 39 0x70647082608264728762768164818671874076b996b797b676847062968176b996b7648797b676846184608497819681648196b7648761a5a6847684a18471846184918397816481428083408140
private theorem box29512_13_gram188_checked : box29512_13_gram188.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram187_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram188_run (by decide +kernel)

private def box29512_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram187_right.bind (run row29512Orientation.signs 22 0x76b996b797b6768476b996b7648797b6768497819681648196b761a5a1847184618491839781874083408140))).map Grid.toRows)
private def box29512_13_gram189_run0 : Option (Grid 12) := box29512_13_gram189_run0Rows.map Grid.ofRows
private theorem box29512_13_gram189_run0_eq : (box29512_13_gram187_right.bind (run row29512Orientation.signs 22 0x76b996b797b6768476b996b7648797b6768497819681648196b761a5a1847184618491839781874083408140)) = box29512_13_gram189_run0 := by decide +kernel

private theorem box29512_13_gram189_run : box29512_13_gram187_right.bind (run row29512Orientation.signs 22 0x76b996b797b6768476b996b7648797b6768497819681648196b761a5a1847184618491839781874083408140) = box29512_13_gram189_run0 :=
  box29512_13_gram189_run0_eq

def box29512_13_gram189 : Tree 12 := .close 22 0x76b996b797b6768476b996b7648797b6768497819681648196b761a5a1847184618491839781874083408140
private theorem box29512_13_gram189_checked : box29512_13_gram189.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram187_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram189_run (by decide +kernel)

def box29512_13_gram187 : Tree 12 := .split 10 0x61846487768161a5a140a1307184a08481408130 4 8 (-56006931748148) box29512_13_gram188 box29512_13_gram189
private theorem box29512_13_gram187_checked : box29512_13_gram187.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram185_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram187_run box29512_13_gram187_left_eq box29512_13_gram187_right_eq box29512_13_gram188_checked box29512_13_gram189_checked

def box29512_13_gram185 : Tree 12 := .split 6 0xa074a7848740a28487424280 0 8 (197880221854728) box29512_13_gram186 box29512_13_gram187
private theorem box29512_13_gram185_checked : box29512_13_gram185.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram175_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram185_run box29512_13_gram185_left_eq box29512_13_gram185_right_eq box29512_13_gram186_checked box29512_13_gram187_checked

def box29512_13_gram175 : Tree 12 := .split 1 0x8320 4 8 (-61671859677312) box29512_13_gram176 box29512_13_gram185
private theorem box29512_13_gram175_checked : box29512_13_gram175.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram171_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram175_run box29512_13_gram175_left_eq box29512_13_gram175_right_eq box29512_13_gram176_checked box29512_13_gram185_checked

def box29512_13_gram171 : Tree 12 := .split 0 0x0 0 8 (186800457873884) box29512_13_gram172 box29512_13_gram175
private theorem box29512_13_gram171_checked : box29512_13_gram171.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram170_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram171_run box29512_13_gram171_left_eq box29512_13_gram171_right_eq box29512_13_gram172_checked box29512_13_gram175_checked

private def box29512_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram170_right.bind (run row29512Orientation.signs 3 0xa374a074a784))).map Grid.toRows)
private def box29512_13_gram190_run0 : Option (Grid 12) := box29512_13_gram190_run0Rows.map Grid.ofRows
private theorem box29512_13_gram190_run0_eq : (box29512_13_gram170_right.bind (run row29512Orientation.signs 3 0xa374a074a784)) = box29512_13_gram190_run0 := by decide +kernel

private theorem box29512_13_gram190_run : box29512_13_gram170_right.bind (run row29512Orientation.signs 3 0xa374a074a784) = box29512_13_gram190_run0 :=
  box29512_13_gram190_run0_eq

private def box29512_13_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram190_run0 0 0 0 8 (186800457873884) false).map Grid.toRows)
private def box29512_13_gram190_left : Option (Grid 12) := box29512_13_gram190_leftRows.map Grid.ofRows
private theorem box29512_13_gram190_left_eq : splitChild? row29512Orientation.signs box29512_13_gram190_run0 0 0 0 8 (186800457873884) false = box29512_13_gram190_left := by decide +kernel

private def box29512_13_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram190_run0 0 0 0 8 (186800457873884) true).map Grid.toRows)
private def box29512_13_gram190_right : Option (Grid 12) := box29512_13_gram190_rightRows.map Grid.ofRows
private theorem box29512_13_gram190_right_eq : splitChild? row29512Orientation.signs box29512_13_gram190_run0 0 0 0 8 (186800457873884) true = box29512_13_gram190_right := by decide +kernel

private def box29512_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram190_left.bind (run row29512Orientation.signs 32 0x90419431903191b7b16571849083b5739143b5329781948175215321817021707340b397b27661a5718470848374327475a352a39473917397818470427032708170a7407340a140a287a1876187218771847084a78276827582a0828740a284a253874242803280834081408130))).map Grid.toRows)
private def box29512_13_gram191_run0 : Option (Grid 12) := box29512_13_gram191_run0Rows.map Grid.ofRows
private theorem box29512_13_gram191_run0_eq : (box29512_13_gram190_left.bind (run row29512Orientation.signs 32 0x90419431903191b7b16571849083b5739143b5329781948175215321817021707340b397b27661a5718470848374327475a352a39473917397818470427032708170a7407340a140a287a1876187218771847084a78276827582a0828740a284a253874242803280834081408130)) = box29512_13_gram191_run0 := by decide +kernel

private def box29512_13_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram191_run0.bind (run row29512Orientation.signs 23 0x90419431903191b7b16571849083b5739143b5329781948175215321817021707340b397b27661a5718470848374))).map Grid.toRows)
private def box29512_13_gram191_run32 : Option (Grid 12) := box29512_13_gram191_run32Rows.map Grid.ofRows
private theorem box29512_13_gram191_run32_eq : (box29512_13_gram191_run0.bind (run row29512Orientation.signs 23 0x90419431903191b7b16571849083b5739143b5329781948175215321817021707340b397b27661a5718470848374)) = box29512_13_gram191_run32 := by decide +kernel

private theorem box29512_13_gram191_run : box29512_13_gram190_left.bind (run row29512Orientation.signs 55 0x90419431903191b7b16571849083b5739143b5329781948175215321817021707340b397b27661a5718470848374327475a352a39473917397818470427032708170a7407340a140a287a1876187218771847084a78276827582a0828740a284a253874242803280834081408130) = box29512_13_gram191_run32 :=
  run_from_eq row29512Orientation.signs 32 23 0x90419431903191b7b16571849083b5739143b5329781948175215321817021707340b397b27661a5718470848374327475a352a39473917397818470427032708170a7407340a140a287a1876187218771847084a78276827582a0828740a284a253874242803280834081408130 box29512_13_gram191_run0_eq (box29512_13_gram191_run32_eq)

def box29512_13_gram191 : Tree 12 := .close 55 0x90419431903191b7b16571849083b5739143b5329781948175215321817021707340b397b27661a5718470848374327475a352a39473917397818470427032708170a7407340a140a287a1876187218771847084a78276827582a0828740a284a253874242803280834081408130
private theorem box29512_13_gram191_checked : box29512_13_gram191.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram190_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram191_run (by decide +kernel)

private def box29512_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram190_right.bind (run row29512Orientation.signs 13 0x874087a4a740a082213042a8a284a25342803280834081308320))).map Grid.toRows)
private def box29512_13_gram192_run0 : Option (Grid 12) := box29512_13_gram192_run0Rows.map Grid.ofRows
private theorem box29512_13_gram192_run0_eq : (box29512_13_gram190_right.bind (run row29512Orientation.signs 13 0x874087a4a740a082213042a8a284a25342803280834081308320)) = box29512_13_gram192_run0 := by decide +kernel

private theorem box29512_13_gram192_run : box29512_13_gram190_right.bind (run row29512Orientation.signs 13 0x874087a4a740a082213042a8a284a25342803280834081308320) = box29512_13_gram192_run0 :=
  box29512_13_gram192_run0_eq

private def box29512_13_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram192_run0 0 0 4 8 (-39012147960656) false).map Grid.toRows)
private def box29512_13_gram192_left : Option (Grid 12) := box29512_13_gram192_leftRows.map Grid.ofRows
private theorem box29512_13_gram192_left_eq : splitChild? row29512Orientation.signs box29512_13_gram192_run0 0 0 4 8 (-39012147960656) false = box29512_13_gram192_left := by decide +kernel

private def box29512_13_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram192_run0 0 0 4 8 (-39012147960656) true).map Grid.toRows)
private def box29512_13_gram192_right : Option (Grid 12) := box29512_13_gram192_rightRows.map Grid.ofRows
private theorem box29512_13_gram192_right_eq : splitChild? row29512Orientation.signs box29512_13_gram192_run0 0 0 4 8 (-39012147960656) true = box29512_13_gram192_right := by decide +kernel

private def box29512_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram192_left.bind (run row29512Orientation.signs 12 0x7681a140a130a084a082a2847184a2534280328083408140))).map Grid.toRows)
private def box29512_13_gram193_run0 : Option (Grid 12) := box29512_13_gram193_run0Rows.map Grid.ofRows
private theorem box29512_13_gram193_run0_eq : (box29512_13_gram192_left.bind (run row29512Orientation.signs 12 0x7681a140a130a084a082a2847184a2534280328083408140)) = box29512_13_gram193_run0 := by decide +kernel

private theorem box29512_13_gram193_run : box29512_13_gram192_left.bind (run row29512Orientation.signs 12 0x7681a140a130a084a082a2847184a2534280328083408140) = box29512_13_gram193_run0 :=
  box29512_13_gram193_run0_eq

private def box29512_13_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram193_run0 0 0 0 8 (197880221854728) false).map Grid.toRows)
private def box29512_13_gram193_left : Option (Grid 12) := box29512_13_gram193_leftRows.map Grid.ofRows
private theorem box29512_13_gram193_left_eq : splitChild? row29512Orientation.signs box29512_13_gram193_run0 0 0 0 8 (197880221854728) false = box29512_13_gram193_left := by decide +kernel

private def box29512_13_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram193_run0 0 0 0 8 (197880221854728) true).map Grid.toRows)
private def box29512_13_gram193_right : Option (Grid 12) := box29512_13_gram193_rightRows.map Grid.ofRows
private theorem box29512_13_gram193_right_eq : splitChild? row29512Orientation.signs box29512_13_gram193_run0 0 0 0 8 (197880221854728) true = box29512_13_gram193_right := by decide +kernel

private def box29512_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram193_left.bind (run row29512Orientation.signs 31 0x91b7b165b521b197b276b165b17452a391439781768194812170b4976187b58661a5a284a184718421847084914397817681948142803280874083408140))).map Grid.toRows)
private def box29512_13_gram194_run0 : Option (Grid 12) := box29512_13_gram194_run0Rows.map Grid.ofRows
private theorem box29512_13_gram194_run0_eq : (box29512_13_gram193_left.bind (run row29512Orientation.signs 31 0x91b7b165b521b197b276b165b17452a391439781768194812170b4976187b58661a5a284a184718421847084914397817681948142803280874083408140)) = box29512_13_gram194_run0 := by decide +kernel

private theorem box29512_13_gram194_run : box29512_13_gram193_left.bind (run row29512Orientation.signs 31 0x91b7b165b521b197b276b165b17452a391439781768194812170b4976187b58661a5a284a184718421847084914397817681948142803280874083408140) = box29512_13_gram194_run0 :=
  box29512_13_gram194_run0_eq

def box29512_13_gram194 : Tree 12 := .close 31 0x91b7b165b521b197b276b165b17452a391439781768194812170b4976187b58661a5a284a184718421847084914397817681948142803280874083408140
private theorem box29512_13_gram194_checked : box29512_13_gram194.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram193_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram194_run (by decide +kernel)

private def box29512_13_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram193_right.bind (run row29512Orientation.signs 6 0x6184648761a5a18464818140))).map Grid.toRows)
private def box29512_13_gram195_run0 : Option (Grid 12) := box29512_13_gram195_run0Rows.map Grid.ofRows
private theorem box29512_13_gram195_run0_eq : (box29512_13_gram193_right.bind (run row29512Orientation.signs 6 0x6184648761a5a18464818140)) = box29512_13_gram195_run0 := by decide +kernel

private theorem box29512_13_gram195_run : box29512_13_gram193_right.bind (run row29512Orientation.signs 6 0x6184648761a5a18464818140) = box29512_13_gram195_run0 :=
  box29512_13_gram195_run0_eq

private def box29512_13_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram195_run0 0 0 4 8 (-44677075889820) false).map Grid.toRows)
private def box29512_13_gram195_left : Option (Grid 12) := box29512_13_gram195_leftRows.map Grid.ofRows
private theorem box29512_13_gram195_left_eq : splitChild? row29512Orientation.signs box29512_13_gram195_run0 0 0 4 8 (-44677075889820) false = box29512_13_gram195_left := by decide +kernel

private def box29512_13_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram195_run0 0 0 4 8 (-44677075889820) true).map Grid.toRows)
private def box29512_13_gram195_right : Option (Grid 12) := box29512_13_gram195_rightRows.map Grid.ofRows
private theorem box29512_13_gram195_right_eq : splitChild? row29512Orientation.signs box29512_13_gram195_run0 0 0 4 8 (-44677075889820) true = box29512_13_gram195_right := by decide +kernel

private def box29512_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram195_left.bind (run row29512Orientation.signs 20 0x867176b996b797b6768497819681648196b7648761a57684a1847184618491439781948164818140))).map Grid.toRows)
private def box29512_13_gram196_run0 : Option (Grid 12) := box29512_13_gram196_run0Rows.map Grid.ofRows
private theorem box29512_13_gram196_run0_eq : (box29512_13_gram195_left.bind (run row29512Orientation.signs 20 0x867176b996b797b6768497819681648196b7648761a57684a1847184618491439781948164818140)) = box29512_13_gram196_run0 := by decide +kernel

private theorem box29512_13_gram196_run : box29512_13_gram195_left.bind (run row29512Orientation.signs 20 0x867176b996b797b6768497819681648196b7648761a57684a1847184618491439781948164818140) = box29512_13_gram196_run0 :=
  box29512_13_gram196_run0_eq

def box29512_13_gram196 : Tree 12 := .close 20 0x867176b996b797b6768497819681648196b7648761a57684a1847184618491439781948164818140
private theorem box29512_13_gram196_checked : box29512_13_gram196.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram195_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram196_run (by decide +kernel)

private def box29512_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram195_right.bind (run row29512Orientation.signs 20 0x867176b996b797b6768497819681648196b761a57684a18471846184914397819481648187408140))).map Grid.toRows)
private def box29512_13_gram197_run0 : Option (Grid 12) := box29512_13_gram197_run0Rows.map Grid.ofRows
private theorem box29512_13_gram197_run0_eq : (box29512_13_gram195_right.bind (run row29512Orientation.signs 20 0x867176b996b797b6768497819681648196b761a57684a18471846184914397819481648187408140)) = box29512_13_gram197_run0 := by decide +kernel

private theorem box29512_13_gram197_run : box29512_13_gram195_right.bind (run row29512Orientation.signs 20 0x867176b996b797b6768497819681648196b761a57684a18471846184914397819481648187408140) = box29512_13_gram197_run0 :=
  box29512_13_gram197_run0_eq

def box29512_13_gram197 : Tree 12 := .close 20 0x867176b996b797b6768497819681648196b761a57684a18471846184914397819481648187408140
private theorem box29512_13_gram197_checked : box29512_13_gram197.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram195_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram197_run (by decide +kernel)

def box29512_13_gram195 : Tree 12 := .split 6 0x6184648761a5a18464818140 4 8 (-44677075889820) box29512_13_gram196 box29512_13_gram197
private theorem box29512_13_gram195_checked : box29512_13_gram195.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram193_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram195_run box29512_13_gram195_left_eq box29512_13_gram195_right_eq box29512_13_gram196_checked box29512_13_gram197_checked

def box29512_13_gram193 : Tree 12 := .split 12 0x7681a140a130a084a082a2847184a2534280328083408140 0 8 (197880221854728) box29512_13_gram194 box29512_13_gram195
private theorem box29512_13_gram193_checked : box29512_13_gram193.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram192_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram193_run box29512_13_gram193_left_eq box29512_13_gram193_right_eq box29512_13_gram194_checked box29512_13_gram195_checked

private def box29512_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram192_right.bind (run row29512Orientation.signs 30 0x842042a8a2535321325052a350415021217054a885a652a6a284a67221904270a784a2847184708485a3904376829481928142814280874083408140))).map Grid.toRows)
private def box29512_13_gram198_run0 : Option (Grid 12) := box29512_13_gram198_run0Rows.map Grid.ofRows
private theorem box29512_13_gram198_run0_eq : (box29512_13_gram192_right.bind (run row29512Orientation.signs 30 0x842042a8a2535321325052a350415021217054a885a652a6a284a67221904270a784a2847184708485a3904376829481928142814280874083408140)) = box29512_13_gram198_run0 := by decide +kernel

private theorem box29512_13_gram198_run : box29512_13_gram192_right.bind (run row29512Orientation.signs 30 0x842042a8a2535321325052a350415021217054a885a652a6a284a67221904270a784a2847184708485a3904376829481928142814280874083408140) = box29512_13_gram198_run0 :=
  box29512_13_gram198_run0_eq

def box29512_13_gram198 : Tree 12 := .close 30 0x842042a8a2535321325052a350415021217054a885a652a6a284a67221904270a784a2847184708485a3904376829481928142814280874083408140
private theorem box29512_13_gram198_checked : box29512_13_gram198.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram192_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram198_run (by decide +kernel)

def box29512_13_gram192 : Tree 12 := .split 13 0x874087a4a740a082213042a8a284a25342803280834081308320 4 8 (-39012147960656) box29512_13_gram193 box29512_13_gram198
private theorem box29512_13_gram192_checked : box29512_13_gram192.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram190_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram192_run box29512_13_gram192_left_eq box29512_13_gram192_right_eq box29512_13_gram193_checked box29512_13_gram198_checked

def box29512_13_gram190 : Tree 12 := .split 3 0xa374a074a784 0 8 (186800457873884) box29512_13_gram191 box29512_13_gram192
private theorem box29512_13_gram190_checked : box29512_13_gram190.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram170_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram190_run box29512_13_gram190_left_eq box29512_13_gram190_right_eq box29512_13_gram191_checked box29512_13_gram192_checked

def box29512_13_gram170 : Tree 12 := .split 1 0x8320 4 8 (-50342003818984) box29512_13_gram171 box29512_13_gram190
private theorem box29512_13_gram170_checked : box29512_13_gram170.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram166_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram170_run box29512_13_gram170_left_eq box29512_13_gram170_right_eq box29512_13_gram171_checked box29512_13_gram190_checked

def box29512_13_gram166 : Tree 12 := .split 0 0x0 0 8 (164640929912196) box29512_13_gram167 box29512_13_gram170
theorem box29512_13_gram166_checked : box29512_13_gram166.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram166_run box29512_13_gram166_left_eq box29512_13_gram166_right_eq box29512_13_gram167_checked box29512_13_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
