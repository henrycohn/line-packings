module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram122_right.bind (run row5620Orientation.signs 3 0x937676939073))).map Grid.toRows)
private def box5620_14_gram162_run0 : Option (Grid 12) := box5620_14_gram162_run0Rows.map Grid.ofRows
private theorem box5620_14_gram162_run0_eq : (box5620_14_gram122_right.bind (run row5620Orientation.signs 3 0x937676939073)) = box5620_14_gram162_run0 := by decide +kernel

private theorem box5620_14_gram162_run : box5620_14_gram122_right.bind (run row5620Orientation.signs 3 0x937676939073) = box5620_14_gram162_run0 :=
  box5620_14_gram162_run0_eq

private def box5620_14_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram162_run0 0 0 1 9 (69023356678470) false).map Grid.toRows)
private def box5620_14_gram162_left : Option (Grid 12) := box5620_14_gram162_leftRows.map Grid.ofRows
private theorem box5620_14_gram162_left_eq : splitChild? row5620Orientation.signs box5620_14_gram162_run0 0 0 1 9 (69023356678470) false = box5620_14_gram162_left := by decide +kernel

private def box5620_14_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram162_run0 0 0 1 9 (69023356678470) true).map Grid.toRows)
private def box5620_14_gram162_right : Option (Grid 12) := box5620_14_gram162_rightRows.map Grid.ofRows
private theorem box5620_14_gram162_right_eq : splitChild? row5620Orientation.signs box5620_14_gram162_run0 0 0 1 9 (69023356678470) true = box5620_14_gram162_right := by decide +kernel

private theorem box5620_14_gram163_run : box5620_14_gram162_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram162_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram162_left

private def box5620_14_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram162_left 0 0 3 9 (-163427755955483) false).map Grid.toRows)
private def box5620_14_gram163_left : Option (Grid 12) := box5620_14_gram163_leftRows.map Grid.ofRows
private theorem box5620_14_gram163_left_eq : splitChild? row5620Orientation.signs box5620_14_gram162_left 0 0 3 9 (-163427755955483) false = box5620_14_gram163_left := by decide +kernel

private def box5620_14_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram162_left 0 0 3 9 (-163427755955483) true).map Grid.toRows)
private def box5620_14_gram163_right : Option (Grid 12) := box5620_14_gram163_rightRows.map Grid.ofRows
private theorem box5620_14_gram163_right_eq : splitChild? row5620Orientation.signs box5620_14_gram162_left 0 0 3 9 (-163427755955483) true = box5620_14_gram163_right := by decide +kernel

private def box5620_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram163_left.bind (run row5620Orientation.signs 8 0x72a57590729095a0a297a097907672a570939763a0635062769172909130931065a7a697a397609790767693907397639063))).map Grid.toRows)
private def box5620_14_gram164_run0 : Option (Grid 12) := box5620_14_gram164_run0Rows.map Grid.ofRows
private theorem box5620_14_gram164_run0_eq : (box5620_14_gram163_left.bind (run row5620Orientation.signs 8 0x72a57590729095a0a297a097907672a570939763a0635062769172909130931065a7a697a397609790767693907397639063)) = box5620_14_gram164_run0 := by decide +kernel

private def box5620_14_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram164_run0.bind (run row5620Orientation.signs 8 0x72a57590729095a0a297a097907672a570939763a0635062769172909130931065a7))).map Grid.toRows)
private def box5620_14_gram164_run8 : Option (Grid 12) := box5620_14_gram164_run8Rows.map Grid.ofRows
private theorem box5620_14_gram164_run8_eq : (box5620_14_gram164_run0.bind (run row5620Orientation.signs 8 0x72a57590729095a0a297a097907672a570939763a0635062769172909130931065a7)) = box5620_14_gram164_run8 := by decide +kernel

private def box5620_14_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram164_run8.bind (run row5620Orientation.signs 8 0x72a57590729095a0a297a097907672a57093))).map Grid.toRows)
private def box5620_14_gram164_run16 : Option (Grid 12) := box5620_14_gram164_run16Rows.map Grid.ofRows
private theorem box5620_14_gram164_run16_eq : (box5620_14_gram164_run8.bind (run row5620Orientation.signs 8 0x72a57590729095a0a297a097907672a57093)) = box5620_14_gram164_run16 := by decide +kernel

private def box5620_14_gram164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram164_run16.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_14_gram164_run24 : Option (Grid 12) := box5620_14_gram164_run24Rows.map Grid.ofRows
private theorem box5620_14_gram164_run24_eq : (box5620_14_gram164_run16.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_14_gram164_run24 := by decide +kernel

private theorem box5620_14_gram164_run : box5620_14_gram163_left.bind (run row5620Orientation.signs 25 0x72a57590729095a0a297a097907672a570939763a0635062769172909130931065a7a697a397609790767693907397639063) = box5620_14_gram164_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x72a57590729095a0a297a097907672a570939763a0635062769172909130931065a7a697a397609790767693907397639063 box5620_14_gram164_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x72a57590729095a0a297a097907672a570939763a0635062769172909130931065a7 box5620_14_gram164_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x72a57590729095a0a297a097907672a57093 box5620_14_gram164_run16_eq (box5620_14_gram164_run24_eq)))

def box5620_14_gram164 : Tree 12 := .close 25 0x72a57590729095a0a297a097907672a570939763a0635062769172909130931065a7a697a397609790767693907397639063
private theorem box5620_14_gram164_checked : box5620_14_gram164.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram163_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram164_run (by decide +kernel)

private def box5620_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram163_right.bind (run row5620Orientation.signs 3 0x839676939063))).map Grid.toRows)
private def box5620_14_gram165_run0 : Option (Grid 12) := box5620_14_gram165_run0Rows.map Grid.ofRows
private theorem box5620_14_gram165_run0_eq : (box5620_14_gram163_right.bind (run row5620Orientation.signs 3 0x839676939063)) = box5620_14_gram165_run0 := by decide +kernel

private theorem box5620_14_gram165_run : box5620_14_gram163_right.bind (run row5620Orientation.signs 3 0x839676939063) = box5620_14_gram165_run0 :=
  box5620_14_gram165_run0_eq

private def box5620_14_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram165_run0 0 0 7 9 (-51347244694185) false).map Grid.toRows)
private def box5620_14_gram165_left : Option (Grid 12) := box5620_14_gram165_leftRows.map Grid.ofRows
private theorem box5620_14_gram165_left_eq : splitChild? row5620Orientation.signs box5620_14_gram165_run0 0 0 7 9 (-51347244694185) false = box5620_14_gram165_left := by decide +kernel

private def box5620_14_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram165_run0 0 0 7 9 (-51347244694185) true).map Grid.toRows)
private def box5620_14_gram165_right : Option (Grid 12) := box5620_14_gram165_rightRows.map Grid.ofRows
private theorem box5620_14_gram165_right_eq : splitChild? row5620Orientation.signs box5620_14_gram165_run0 0 0 7 9 (-51347244694185) true = box5620_14_gram165_right := by decide +kernel

private def box5620_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram165_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_14_gram166_run0 : Option (Grid 12) := box5620_14_gram166_run0Rows.map Grid.ofRows
private theorem box5620_14_gram166_run0_eq : (box5620_14_gram165_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_14_gram166_run0 := by decide +kernel

private theorem box5620_14_gram166_run : box5620_14_gram165_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_14_gram166_run0 :=
  box5620_14_gram166_run0_eq

private def box5620_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram166_run0 0 0 1 9 (48900859468590) false).map Grid.toRows)
private def box5620_14_gram166_left : Option (Grid 12) := box5620_14_gram166_leftRows.map Grid.ofRows
private theorem box5620_14_gram166_left_eq : splitChild? row5620Orientation.signs box5620_14_gram166_run0 0 0 1 9 (48900859468590) false = box5620_14_gram166_left := by decide +kernel

private def box5620_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram166_run0 0 0 1 9 (48900859468590) true).map Grid.toRows)
private def box5620_14_gram166_right : Option (Grid 12) := box5620_14_gram166_rightRows.map Grid.ofRows
private theorem box5620_14_gram166_right_eq : splitChild? row5620Orientation.signs box5620_14_gram166_run0 0 0 1 9 (48900859468590) true = box5620_14_gram166_right := by decide +kernel

private def box5620_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram166_left.bind (run row5620Orientation.signs 7 0xa06365a7a6976197609771967691))).map Grid.toRows)
private def box5620_14_gram167_run0 : Option (Grid 12) := box5620_14_gram167_run0Rows.map Grid.ofRows
private theorem box5620_14_gram167_run0_eq : (box5620_14_gram166_left.bind (run row5620Orientation.signs 7 0xa06365a7a6976197609771967691)) = box5620_14_gram167_run0 := by decide +kernel

private theorem box5620_14_gram167_run : box5620_14_gram166_left.bind (run row5620Orientation.signs 7 0xa06365a7a6976197609771967691) = box5620_14_gram167_run0 :=
  box5620_14_gram167_run0_eq

private def box5620_14_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram167_run0 0 0 3 9 (-146785355814064) false).map Grid.toRows)
private def box5620_14_gram167_left : Option (Grid 12) := box5620_14_gram167_leftRows.map Grid.ofRows
private theorem box5620_14_gram167_left_eq : splitChild? row5620Orientation.signs box5620_14_gram167_run0 0 0 3 9 (-146785355814064) false = box5620_14_gram167_left := by decide +kernel

private def box5620_14_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram167_run0 0 0 3 9 (-146785355814064) true).map Grid.toRows)
private def box5620_14_gram167_right : Option (Grid 12) := box5620_14_gram167_rightRows.map Grid.ofRows
private theorem box5620_14_gram167_right_eq : splitChild? row5620Orientation.signs box5620_14_gram167_run0 0 0 3 9 (-146785355814064) true = box5620_14_gram167_right := by decide +kernel

private def box5620_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram167_left.bind (run row5620Orientation.signs 4 0x5062709390739063))).map Grid.toRows)
private def box5620_14_gram168_run0 : Option (Grid 12) := box5620_14_gram168_run0Rows.map Grid.ofRows
private theorem box5620_14_gram168_run0_eq : (box5620_14_gram167_left.bind (run row5620Orientation.signs 4 0x5062709390739063)) = box5620_14_gram168_run0 := by decide +kernel

private theorem box5620_14_gram168_run : box5620_14_gram167_left.bind (run row5620Orientation.signs 4 0x5062709390739063) = box5620_14_gram168_run0 :=
  box5620_14_gram168_run0_eq

private def box5620_14_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram168_run0 0 0 7 9 (-62631685911922) false).map Grid.toRows)
private def box5620_14_gram168_left : Option (Grid 12) := box5620_14_gram168_leftRows.map Grid.ofRows
private theorem box5620_14_gram168_left_eq : splitChild? row5620Orientation.signs box5620_14_gram168_run0 0 0 7 9 (-62631685911922) false = box5620_14_gram168_left := by decide +kernel

private def box5620_14_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram168_run0 0 0 7 9 (-62631685911922) true).map Grid.toRows)
private def box5620_14_gram168_right : Option (Grid 12) := box5620_14_gram168_rightRows.map Grid.ofRows
private theorem box5620_14_gram168_right_eq : splitChild? row5620Orientation.signs box5620_14_gram168_run0 0 0 7 9 (-62631685911922) true = box5620_14_gram168_right := by decide +kernel

private def box5620_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram168_left.bind (run row5620Orientation.signs 8 0x72a5a295a291926195a0759072902190a1735062926195a065a7a697a397a0976097))).map Grid.toRows)
private def box5620_14_gram169_run0 : Option (Grid 12) := box5620_14_gram169_run0Rows.map Grid.ofRows
private theorem box5620_14_gram169_run0_eq : (box5620_14_gram168_left.bind (run row5620Orientation.signs 8 0x72a5a295a291926195a0759072902190a1735062926195a065a7a697a397a0976097)) = box5620_14_gram169_run0 := by decide +kernel

private def box5620_14_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram169_run0.bind (run row5620Orientation.signs 8 0x72a5a295a291926195a0759072902190a173))).map Grid.toRows)
private def box5620_14_gram169_run8 : Option (Grid 12) := box5620_14_gram169_run8Rows.map Grid.ofRows
private theorem box5620_14_gram169_run8_eq : (box5620_14_gram169_run0.bind (run row5620Orientation.signs 8 0x72a5a295a291926195a0759072902190a173)) = box5620_14_gram169_run8 := by decide +kernel

private def box5620_14_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram169_run8.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_14_gram169_run16 : Option (Grid 12) := box5620_14_gram169_run16Rows.map Grid.ofRows
private theorem box5620_14_gram169_run16_eq : (box5620_14_gram169_run8.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_14_gram169_run16 := by decide +kernel

private theorem box5620_14_gram169_run : box5620_14_gram168_left.bind (run row5620Orientation.signs 17 0x72a5a295a291926195a0759072902190a1735062926195a065a7a697a397a0976097) = box5620_14_gram169_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x72a5a295a291926195a0759072902190a1735062926195a065a7a697a397a0976097 box5620_14_gram169_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x72a5a295a291926195a0759072902190a173 box5620_14_gram169_run8_eq (box5620_14_gram169_run16_eq))

def box5620_14_gram169 : Tree 12 := .close 17 0x72a5a295a291926195a0759072902190a1735062926195a065a7a697a397a0976097
private theorem box5620_14_gram169_checked : box5620_14_gram169.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram168_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram169_run (by decide +kernel)

private def box5620_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram168_right.bind (run row5620Orientation.signs 8 0x72a5a295a2919261759072902190a197a173506295a06197a09790767093609390737691))).map Grid.toRows)
private def box5620_14_gram170_run0 : Option (Grid 12) := box5620_14_gram170_run0Rows.map Grid.ofRows
private theorem box5620_14_gram170_run0_eq : (box5620_14_gram168_right.bind (run row5620Orientation.signs 8 0x72a5a295a2919261759072902190a197a173506295a06197a09790767093609390737691)) = box5620_14_gram170_run0 := by decide +kernel

private def box5620_14_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram170_run0.bind (run row5620Orientation.signs 8 0x72a5a295a2919261759072902190a197a1735062))).map Grid.toRows)
private def box5620_14_gram170_run8 : Option (Grid 12) := box5620_14_gram170_run8Rows.map Grid.ofRows
private theorem box5620_14_gram170_run8_eq : (box5620_14_gram170_run0.bind (run row5620Orientation.signs 8 0x72a5a295a2919261759072902190a197a1735062)) = box5620_14_gram170_run8 := by decide +kernel

private def box5620_14_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram170_run8.bind (run row5620Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5620_14_gram170_run16 : Option (Grid 12) := box5620_14_gram170_run16Rows.map Grid.ofRows
private theorem box5620_14_gram170_run16_eq : (box5620_14_gram170_run8.bind (run row5620Orientation.signs 2 0x72a5a295)) = box5620_14_gram170_run16 := by decide +kernel

private theorem box5620_14_gram170_run : box5620_14_gram168_right.bind (run row5620Orientation.signs 18 0x72a5a295a2919261759072902190a197a173506295a06197a09790767093609390737691) = box5620_14_gram170_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x72a5a295a2919261759072902190a197a173506295a06197a09790767093609390737691 box5620_14_gram170_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x72a5a295a2919261759072902190a197a1735062 box5620_14_gram170_run8_eq (box5620_14_gram170_run16_eq))

def box5620_14_gram170 : Tree 12 := .close 18 0x72a5a295a2919261759072902190a197a173506295a06197a09790767093609390737691
private theorem box5620_14_gram170_checked : box5620_14_gram170.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram168_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram170_run (by decide +kernel)

def box5620_14_gram168 : Tree 12 := .split 4 0x5062709390739063 7 9 (-62631685911922) box5620_14_gram169 box5620_14_gram170
private theorem box5620_14_gram168_checked : box5620_14_gram168.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram167_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram168_run box5620_14_gram168_left_eq box5620_14_gram168_right_eq box5620_14_gram169_checked box5620_14_gram170_checked

private def box5620_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram167_right.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192759072a5a29595a27590a29595a2a29172902190a29595a25062a2919261219060977093a173926190312190a3979063))).map Grid.toRows)
private def box5620_14_gram171_run0 : Option (Grid 12) := box5620_14_gram171_run0Rows.map Grid.ofRows
private theorem box5620_14_gram171_run0_eq : (box5620_14_gram167_right.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192759072a5a29595a27590a29595a2a29172902190a29595a25062a2919261219060977093a173926190312190a3979063)) = box5620_14_gram171_run0 := by decide +kernel

private def box5620_14_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run0.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192759072a5a29595a27590a29595a2a29172902190a29595a25062a29192612190))).map Grid.toRows)
private def box5620_14_gram171_run8 : Option (Grid 12) := box5620_14_gram171_run8Rows.map Grid.ofRows
private theorem box5620_14_gram171_run8_eq : (box5620_14_gram171_run0.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192759072a5a29595a27590a29595a2a29172902190a29595a25062a29192612190)) = box5620_14_gram171_run8 := by decide +kernel

private def box5620_14_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run8.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192759072a5a29595a27590a29595a2a291))).map Grid.toRows)
private def box5620_14_gram171_run16 : Option (Grid 12) := box5620_14_gram171_run16Rows.map Grid.ofRows
private theorem box5620_14_gram171_run16_eq : (box5620_14_gram171_run8.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192759072a5a29595a27590a29595a2a291)) = box5620_14_gram171_run16 := by decide +kernel

private def box5620_14_gram171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run16.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192))).map Grid.toRows)
private def box5620_14_gram171_run24 : Option (Grid 12) := box5620_14_gram171_run24Rows.map Grid.ofRows
private theorem box5620_14_gram171_run24_eq : (box5620_14_gram171_run16.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192)) = box5620_14_gram171_run24 := by decide +kernel

private def box5620_14_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run24.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a2919261))).map Grid.toRows)
private def box5620_14_gram171_run32 : Option (Grid 12) := box5620_14_gram171_run32Rows.map Grid.ofRows
private theorem box5620_14_gram171_run32_eq : (box5620_14_gram171_run24.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a2919261)) = box5620_14_gram171_run32 := by decide +kernel

private def box5620_14_gram171_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run32.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197))).map Grid.toRows)
private def box5620_14_gram171_run40 : Option (Grid 12) := box5620_14_gram171_run40Rows.map Grid.ofRows
private theorem box5620_14_gram171_run40_eq : (box5620_14_gram171_run32.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197)) = box5620_14_gram171_run40 := by decide +kernel

private def box5620_14_gram171_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run40.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a2))).map Grid.toRows)
private def box5620_14_gram171_run48 : Option (Grid 12) := box5620_14_gram171_run48Rows.map Grid.ofRows
private theorem box5620_14_gram171_run48_eq : (box5620_14_gram171_run40.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a2)) = box5620_14_gram171_run48 := by decide +kernel

private def box5620_14_gram171_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run48.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261))).map Grid.toRows)
private def box5620_14_gram171_run56 : Option (Grid 12) := box5620_14_gram171_run56Rows.map Grid.ofRows
private theorem box5620_14_gram171_run56_eq : (box5620_14_gram171_run48.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261)) = box5620_14_gram171_run56 := by decide +kernel

private def box5620_14_gram171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run56.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197))).map Grid.toRows)
private def box5620_14_gram171_run64 : Option (Grid 12) := box5620_14_gram171_run64Rows.map Grid.ofRows
private theorem box5620_14_gram171_run64_eq : (box5620_14_gram171_run56.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197)) = box5620_14_gram171_run64 := by decide +kernel

private def box5620_14_gram171_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run64.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a271929072))).map Grid.toRows)
private def box5620_14_gram171_run72 : Option (Grid 12) := box5620_14_gram171_run72Rows.map Grid.ofRows
private theorem box5620_14_gram171_run72_eq : (box5620_14_gram171_run64.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a271929072)) = box5620_14_gram171_run72 := by decide +kernel

private def box5620_14_gram171_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run72.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a2919261703175902190))).map Grid.toRows)
private def box5620_14_gram171_run80 : Option (Grid 12) := box5620_14_gram171_run80Rows.map Grid.ofRows
private theorem box5620_14_gram171_run80_eq : (box5620_14_gram171_run72.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a2919261703175902190)) = box5620_14_gram171_run80 := by decide +kernel

private def box5620_14_gram171_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run80.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2))).map Grid.toRows)
private def box5620_14_gram171_run88 : Option (Grid 12) := box5620_14_gram171_run88Rows.map Grid.ofRows
private theorem box5620_14_gram171_run88_eq : (box5620_14_gram171_run80.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2)) = box5620_14_gram171_run88 := by decide +kernel

private def box5620_14_gram171_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run88.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261))).map Grid.toRows)
private def box5620_14_gram171_run96 : Option (Grid 12) := box5620_14_gram171_run96Rows.map Grid.ofRows
private theorem box5620_14_gram171_run96_eq : (box5620_14_gram171_run88.bind (run row5620Orientation.signs 8 0x619772a5a295917395a2719290725062a2919261)) = box5620_14_gram171_run96 := by decide +kernel

private def box5620_14_gram171_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_run96.bind (run row5620Orientation.signs 2 0x619772a5))).map Grid.toRows)
private def box5620_14_gram171_run104 : Option (Grid 12) := box5620_14_gram171_run104Rows.map Grid.ofRows
private theorem box5620_14_gram171_run104_eq : (box5620_14_gram171_run96.bind (run row5620Orientation.signs 2 0x619772a5)) = box5620_14_gram171_run104 := by decide +kernel

private theorem box5620_14_gram171_run : box5620_14_gram167_right.bind (run row5620Orientation.signs 106 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192759072a5a29595a27590a29595a2a29172902190a29595a25062a2919261219060977093a173926190312190a3979063) = box5620_14_gram171_run104 :=
  run_from_eq row5620Orientation.signs 8 98 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192759072a5a29595a27590a29595a2a29172902190a29595a25062a2919261219060977093a173926190312190a3979063 box5620_14_gram171_run0_eq (run_from_eq row5620Orientation.signs 8 90 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192759072a5a29595a27590a29595a2a29172902190a29595a25062a29192612190 box5620_14_gram171_run8_eq (run_from_eq row5620Orientation.signs 8 82 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192759072a5a29595a27590a29595a2a291 box5620_14_gram171_run16_eq (run_from_eq row5620Orientation.signs 8 74 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192 box5620_14_gram171_run24_eq (run_from_eq row5620Orientation.signs 8 66 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a2919261 box5620_14_gram171_run32_eq (run_from_eq row5620Orientation.signs 8 58 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197 box5620_14_gram171_run40_eq (run_from_eq row5620Orientation.signs 8 50 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a2 box5620_14_gram171_run48_eq (run_from_eq row5620Orientation.signs 8 42 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261 box5620_14_gram171_run56_eq (run_from_eq row5620Orientation.signs 8 34 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197 box5620_14_gram171_run64_eq (run_from_eq row5620Orientation.signs 8 26 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a271929072 box5620_14_gram171_run72_eq (run_from_eq row5620Orientation.signs 8 18 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a2919261703175902190 box5620_14_gram171_run80_eq (run_from_eq row5620Orientation.signs 8 10 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2 box5620_14_gram171_run88_eq (run_from_eq row5620Orientation.signs 8 2 0x619772a5a295917395a2719290725062a2919261 box5620_14_gram171_run96_eq (box5620_14_gram171_run104_eq)))))))))))))

private def box5620_14_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram171_run104 0 0 7 9 (-62631685911922) false).map Grid.toRows)
private def box5620_14_gram171_left : Option (Grid 12) := box5620_14_gram171_leftRows.map Grid.ofRows
private theorem box5620_14_gram171_left_eq : splitChild? row5620Orientation.signs box5620_14_gram171_run104 0 0 7 9 (-62631685911922) false = box5620_14_gram171_left := by decide +kernel

private def box5620_14_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram171_run104 0 0 7 9 (-62631685911922) true).map Grid.toRows)
private def box5620_14_gram171_right : Option (Grid 12) := box5620_14_gram171_rightRows.map Grid.ofRows
private theorem box5620_14_gram171_right_eq : splitChild? row5620Orientation.signs box5620_14_gram171_run104 0 0 7 9 (-62631685911922) true = box5620_14_gram171_right := by decide +kernel

private def box5620_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_left.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a291926195a07590a197a09771939173a063))).map Grid.toRows)
private def box5620_14_gram172_run0 : Option (Grid 12) := box5620_14_gram172_run0Rows.map Grid.ofRows
private theorem box5620_14_gram172_run0_eq : (box5620_14_gram171_left.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a291926195a07590a197a09771939173a063)) = box5620_14_gram172_run0 := by decide +kernel

private def box5620_14_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram172_run0.bind (run row5620Orientation.signs 6 0x32103297219772a5a295a291))).map Grid.toRows)
private def box5620_14_gram172_run8 : Option (Grid 12) := box5620_14_gram172_run8Rows.map Grid.ofRows
private theorem box5620_14_gram172_run8_eq : (box5620_14_gram172_run0.bind (run row5620Orientation.signs 6 0x32103297219772a5a295a291)) = box5620_14_gram172_run8 := by decide +kernel

private theorem box5620_14_gram172_run : box5620_14_gram171_left.bind (run row5620Orientation.signs 14 0x32103297219772a5a295a291926195a07590a197a09771939173a063) = box5620_14_gram172_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x32103297219772a5a295a291926195a07590a197a09771939173a063 box5620_14_gram172_run0_eq (box5620_14_gram172_run8_eq)

def box5620_14_gram172 : Tree 12 := .close 14 0x32103297219772a5a295a291926195a07590a197a09771939173a063
private theorem box5620_14_gram172_checked : box5620_14_gram172.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram171_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram172_run (by decide +kernel)

private def box5620_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram171_right.bind (run row5620Orientation.signs 8 0x97209210219772a5a295907395a29072a29172919261759021909270))).map Grid.toRows)
private def box5620_14_gram173_run0 : Option (Grid 12) := box5620_14_gram173_run0Rows.map Grid.ofRows
private theorem box5620_14_gram173_run0_eq : (box5620_14_gram171_right.bind (run row5620Orientation.signs 8 0x97209210219772a5a295907395a29072a29172919261759021909270)) = box5620_14_gram173_run0 := by decide +kernel

private def box5620_14_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram173_run0.bind (run row5620Orientation.signs 6 0x97209210219772a5a2959073))).map Grid.toRows)
private def box5620_14_gram173_run8 : Option (Grid 12) := box5620_14_gram173_run8Rows.map Grid.ofRows
private theorem box5620_14_gram173_run8_eq : (box5620_14_gram173_run0.bind (run row5620Orientation.signs 6 0x97209210219772a5a2959073)) = box5620_14_gram173_run8 := by decide +kernel

private theorem box5620_14_gram173_run : box5620_14_gram171_right.bind (run row5620Orientation.signs 14 0x97209210219772a5a295907395a29072a29172919261759021909270) = box5620_14_gram173_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x97209210219772a5a295907395a29072a29172919261759021909270 box5620_14_gram173_run0_eq (box5620_14_gram173_run8_eq)

def box5620_14_gram173 : Tree 12 := .close 14 0x97209210219772a5a295907395a29072a29172919261759021909270
private theorem box5620_14_gram173_checked : box5620_14_gram173.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram171_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram173_run (by decide +kernel)

def box5620_14_gram171 : Tree 12 := .split 106 0x619772a5a295917395a2719290725062a2919261759072902190609772a5a295917395a2719290725062a29192617031759021906197609772a5a295917395a2719290725062a291926170317590729021906197609772a5a295917395a27192a2919261903170317590219072a5a295917395a271925062a29192619031759021906197609772a5a295917395a27192a291926190317031759072a5a295917395a27192759072a5a29595a27590a29595a2a29172902190a29595a25062a2919261219060977093a173926190312190a3979063 7 9 (-62631685911922) box5620_14_gram172 box5620_14_gram173
private theorem box5620_14_gram171_checked : box5620_14_gram171.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram167_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram171_run box5620_14_gram171_left_eq box5620_14_gram171_right_eq box5620_14_gram172_checked box5620_14_gram173_checked

def box5620_14_gram167 : Tree 12 := .split 7 0xa06365a7a6976197609771967691 3 9 (-146785355814064) box5620_14_gram168 box5620_14_gram171
private theorem box5620_14_gram167_checked : box5620_14_gram167.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram166_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram167_run box5620_14_gram167_left_eq box5620_14_gram167_right_eq box5620_14_gram168_checked box5620_14_gram171_checked

private def box5620_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram166_right.bind (run row5620Orientation.signs 4 0x4290819443914091))).map Grid.toRows)
private def box5620_14_gram174_run0 : Option (Grid 12) := box5620_14_gram174_run0Rows.map Grid.ofRows
private theorem box5620_14_gram174_run0_eq : (box5620_14_gram166_right.bind (run row5620Orientation.signs 4 0x4290819443914091)) = box5620_14_gram174_run0 := by decide +kernel

private theorem box5620_14_gram174_run : box5620_14_gram166_right.bind (run row5620Orientation.signs 4 0x4290819443914091) = box5620_14_gram174_run0 :=
  box5620_14_gram174_run0_eq

private def box5620_14_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram174_run0 0 0 3 9 (-146785355814064) false).map Grid.toRows)
private def box5620_14_gram174_left : Option (Grid 12) := box5620_14_gram174_leftRows.map Grid.ofRows
private theorem box5620_14_gram174_left_eq : splitChild? row5620Orientation.signs box5620_14_gram174_run0 0 0 3 9 (-146785355814064) false = box5620_14_gram174_left := by decide +kernel

private def box5620_14_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram174_run0 0 0 3 9 (-146785355814064) true).map Grid.toRows)
private def box5620_14_gram174_right : Option (Grid 12) := box5620_14_gram174_rightRows.map Grid.ofRows
private theorem box5620_14_gram174_right_eq : splitChild? row5620Orientation.signs box5620_14_gram174_run0 0 0 3 9 (-146785355814064) true = box5620_14_gram174_right := by decide +kernel

private def box5620_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram174_left.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b29182914291984142908130b984b483b183b973b073804380628291409121906097b38787968396819476939073906398434391))).map Grid.toRows)
private def box5620_14_gram175_run0 : Option (Grid 12) := box5620_14_gram175_run0Rows.map Grid.ofRows
private theorem box5620_14_gram175_run0_eq : (box5620_14_gram174_left.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b29182914291984142908130b984b483b183b973b073804380628291409121906097b38787968396819476939073906398434391)) = box5620_14_gram175_run0 := by decide +kernel

private def box5620_14_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram175_run0.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b29182914291984142908130b984b483b183b973b073804380628291409121906097b387))).map Grid.toRows)
private def box5620_14_gram175_run8 : Option (Grid 12) := box5620_14_gram175_run8Rows.map Grid.ofRows
private theorem box5620_14_gram175_run8_eq : (box5620_14_gram175_run0.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b29182914291984142908130b984b483b183b973b073804380628291409121906097b387)) = box5620_14_gram175_run8 := by decide +kernel

private def box5620_14_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram175_run8.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b29182914291984142908130b984b483b183b973))).map Grid.toRows)
private def box5620_14_gram175_run16 : Option (Grid 12) := box5620_14_gram175_run16Rows.map Grid.ofRows
private theorem box5620_14_gram175_run16_eq : (box5620_14_gram175_run8.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b29182914291984142908130b984b483b183b973)) = box5620_14_gram175_run16 := by decide +kernel

private def box5620_14_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram175_run16.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b2918291))).map Grid.toRows)
private def box5620_14_gram175_run24 : Option (Grid 12) := box5620_14_gram175_run24Rows.map Grid.ofRows
private theorem box5620_14_gram175_run24_eq : (box5620_14_gram175_run16.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b2918291)) = box5620_14_gram175_run24 := by decide +kernel

private def box5620_14_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram175_run24.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b984))).map Grid.toRows)
private def box5620_14_gram175_run32 : Option (Grid 12) := box5620_14_gram175_run32Rows.map Grid.ofRows
private theorem box5620_14_gram175_run32_eq : (box5620_14_gram175_run24.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b984)) = box5620_14_gram175_run32 := by decide +kernel

private def box5620_14_gram175_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram175_run32.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8))).map Grid.toRows)
private def box5620_14_gram175_run40 : Option (Grid 12) := box5620_14_gram175_run40Rows.map Grid.ofRows
private theorem box5620_14_gram175_run40_eq : (box5620_14_gram175_run32.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b9819841b29072902190b980813072b8)) = box5620_14_gram175_run40 := by decide +kernel

private def box5620_14_gram175_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram175_run40.bind (run row5620Orientation.signs 5 0xb984b483b492b9724291))).map Grid.toRows)
private def box5620_14_gram175_run48 : Option (Grid 12) := box5620_14_gram175_run48Rows.map Grid.ofRows
private theorem box5620_14_gram175_run48_eq : (box5620_14_gram175_run40.bind (run row5620Orientation.signs 5 0xb984b483b492b9724291)) = box5620_14_gram175_run48 := by decide +kernel

private theorem box5620_14_gram175_run : box5620_14_gram174_left.bind (run row5620Orientation.signs 53 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b29182914291984142908130b984b483b183b973b073804380628291409121906097b38787968396819476939073906398434391) = box5620_14_gram175_run48 :=
  run_from_eq row5620Orientation.signs 8 45 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b29182914291984142908130b984b483b183b973b073804380628291409121906097b38787968396819476939073906398434391 box5620_14_gram175_run0_eq (run_from_eq row5620Orientation.signs 8 37 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b29182914291984142908130b984b483b183b973b073804380628291409121906097b387 box5620_14_gram175_run8_eq (run_from_eq row5620Orientation.signs 8 29 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b29182914291984142908130b984b483b183b973 box5620_14_gram175_run16_eq (run_from_eq row5620Orientation.signs 8 21 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b2918291 box5620_14_gram175_run24_eq (run_from_eq row5620Orientation.signs 8 13 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b984 box5620_14_gram175_run32_eq (run_from_eq row5620Orientation.signs 8 5 0xb984b483b492b9724291b9819841b29072902190b980813072b8 box5620_14_gram175_run40_eq (box5620_14_gram175_run48_eq))))))

def box5620_14_gram175 : Tree 12 := .close 53 0xb984b483b492b9724291b9819841b29072902190b980813072b8b397b097b3878796839692868294b98487b34283b083b043b1928062b29182914291984142908130b984b483b183b973b073804380628291409121906097b38787968396819476939073906398434391
private theorem box5620_14_gram175_checked : box5620_14_gram175.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram174_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram175_run (by decide +kernel)

private def box5620_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram174_right.bind (run row5620Orientation.signs 8 0x2130321021303210a06372902130a697a397329670939063))).map Grid.toRows)
private def box5620_14_gram176_run0 : Option (Grid 12) := box5620_14_gram176_run0Rows.map Grid.ofRows
private theorem box5620_14_gram176_run0_eq : (box5620_14_gram174_right.bind (run row5620Orientation.signs 8 0x2130321021303210a06372902130a697a397329670939063)) = box5620_14_gram176_run0 := by decide +kernel

private def box5620_14_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram176_run0.bind (run row5620Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
private def box5620_14_gram176_run8 : Option (Grid 12) := box5620_14_gram176_run8Rows.map Grid.ofRows
private theorem box5620_14_gram176_run8_eq : (box5620_14_gram176_run0.bind (run row5620Orientation.signs 4 0x2130321021303210)) = box5620_14_gram176_run8 := by decide +kernel

private theorem box5620_14_gram176_run : box5620_14_gram174_right.bind (run row5620Orientation.signs 12 0x2130321021303210a06372902130a697a397329670939063) = box5620_14_gram176_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x2130321021303210a06372902130a697a397329670939063 box5620_14_gram176_run0_eq (box5620_14_gram176_run8_eq)

private def box5620_14_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram176_run8 0 0 7 9 (-62631685911922) false).map Grid.toRows)
private def box5620_14_gram176_left : Option (Grid 12) := box5620_14_gram176_leftRows.map Grid.ofRows
private theorem box5620_14_gram176_left_eq : splitChild? row5620Orientation.signs box5620_14_gram176_run8 0 0 7 9 (-62631685911922) false = box5620_14_gram176_left := by decide +kernel

private def box5620_14_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram176_run8 0 0 7 9 (-62631685911922) true).map Grid.toRows)
private def box5620_14_gram176_right : Option (Grid 12) := box5620_14_gram176_rightRows.map Grid.ofRows
private theorem box5620_14_gram176_right_eq : splitChild? row5620Orientation.signs box5620_14_gram176_run8 0 0 7 9 (-62631685911922) true = box5620_14_gram176_right := by decide +kernel

private def box5620_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram176_left.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a06371929072607295a075902130a297329772a5506265a7a29772a57590a295a29195a0a1737163a063506265a7a697a397a09760977693))).map Grid.toRows)
private def box5620_14_gram177_run0 : Option (Grid 12) := box5620_14_gram177_run0Rows.map Grid.ofRows
private theorem box5620_14_gram177_run0_eq : (box5620_14_gram176_left.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a06371929072607295a075902130a297329772a5506265a7a29772a57590a295a29195a0a1737163a063506265a7a697a397a09760977693)) = box5620_14_gram177_run0 := by decide +kernel

private def box5620_14_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram177_run0.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a06371929072607295a075902130a297329772a5506265a7a29772a57590a295a29195a0a1737163))).map Grid.toRows)
private def box5620_14_gram177_run8 : Option (Grid 12) := box5620_14_gram177_run8Rows.map Grid.ofRows
private theorem box5620_14_gram177_run8_eq : (box5620_14_gram177_run0.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a06371929072607295a075902130a297329772a5506265a7a29772a57590a295a29195a0a1737163)) = box5620_14_gram177_run8 := by decide +kernel

private def box5620_14_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram177_run8.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a06371929072607295a075902130a297329772a5506265a7))).map Grid.toRows)
private def box5620_14_gram177_run16 : Option (Grid 12) := box5620_14_gram177_run16Rows.map Grid.ofRows
private theorem box5620_14_gram177_run16_eq : (box5620_14_gram177_run8.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a06371929072607295a075902130a297329772a5506265a7)) = box5620_14_gram177_run16 := by decide +kernel

private def box5620_14_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram177_run16.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a063719290726072))).map Grid.toRows)
private def box5620_14_gram177_run24 : Option (Grid 12) := box5620_14_gram177_run24Rows.map Grid.ofRows
private theorem box5620_14_gram177_run24_eq : (box5620_14_gram177_run16.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a063719290726072)) = box5620_14_gram177_run24 := by decide +kernel

private def box5620_14_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram177_run24.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297))).map Grid.toRows)
private def box5620_14_gram177_run32 : Option (Grid 12) := box5620_14_gram177_run32Rows.map Grid.ofRows
private theorem box5620_14_gram177_run32_eq : (box5620_14_gram177_run24.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297)) = box5620_14_gram177_run32 := by decide +kernel

private def box5620_14_gram177_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram177_run32.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a2959072))).map Grid.toRows)
private def box5620_14_gram177_run40 : Option (Grid 12) := box5620_14_gram177_run40Rows.map Grid.ofRows
private theorem box5620_14_gram177_run40_eq : (box5620_14_gram177_run32.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a2959072)) = box5620_14_gram177_run40 := by decide +kernel

private def box5620_14_gram177_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram177_run40.bind (run row5620Orientation.signs 1 0x7132))).map Grid.toRows)
private def box5620_14_gram177_run48 : Option (Grid 12) := box5620_14_gram177_run48Rows.map Grid.ofRows
private theorem box5620_14_gram177_run48_eq : (box5620_14_gram177_run40.bind (run row5620Orientation.signs 1 0x7132)) = box5620_14_gram177_run48 := by decide +kernel

private theorem box5620_14_gram177_run : box5620_14_gram176_left.bind (run row5620Orientation.signs 49 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a06371929072607295a075902130a297329772a5506265a7a29772a57590a295a29195a0a1737163a063506265a7a697a397a09760977693) = box5620_14_gram177_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a06371929072607295a075902130a297329772a5506265a7a29772a57590a295a29195a0a1737163a063506265a7a697a397a09760977693 box5620_14_gram177_run0_eq (run_from_eq row5620Orientation.signs 8 33 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a06371929072607295a075902130a297329772a5506265a7a29772a57590a295a29195a0a1737163 box5620_14_gram177_run8_eq (run_from_eq row5620Orientation.signs 8 25 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a06371929072607295a075902130a297329772a5506265a7 box5620_14_gram177_run16_eq (run_from_eq row5620Orientation.signs 8 17 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a063719290726072 box5620_14_gram177_run24_eq (run_from_eq row5620Orientation.signs 8 9 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297 box5620_14_gram177_run32_eq (run_from_eq row5620Orientation.signs 8 1 0x71327290213032103297927672a5a2959072 box5620_14_gram177_run40_eq (box5620_14_gram177_run48_eq))))))

def box5620_14_gram177 : Tree 12 := .close 49 0x71327290213032103297927672a5a295907295a075907290927021303210a2973297a09772a5a2957093a06371929072607295a075902130a297329772a5506265a7a29772a57590a295a29195a0a1737163a063506265a7a697a397a09760977693
private theorem box5620_14_gram177_checked : box5620_14_gram177.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram176_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram177_run (by decide +kernel)

private def box5620_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram176_right.bind (run row5620Orientation.signs 8 0x506295a065a77590506265a775908162806295a042308276a173a0635062729065a7a697a397a0976097879671967693a09370939073))).map Grid.toRows)
private def box5620_14_gram178_run0 : Option (Grid 12) := box5620_14_gram178_run0Rows.map Grid.ofRows
private theorem box5620_14_gram178_run0_eq : (box5620_14_gram176_right.bind (run row5620Orientation.signs 8 0x506295a065a77590506265a775908162806295a042308276a173a0635062729065a7a697a397a0976097879671967693a09370939073)) = box5620_14_gram178_run0 := by decide +kernel

private def box5620_14_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram178_run0.bind (run row5620Orientation.signs 8 0x506295a065a77590506265a775908162806295a042308276a173a0635062729065a7a697a397))).map Grid.toRows)
private def box5620_14_gram178_run8 : Option (Grid 12) := box5620_14_gram178_run8Rows.map Grid.ofRows
private theorem box5620_14_gram178_run8_eq : (box5620_14_gram178_run0.bind (run row5620Orientation.signs 8 0x506295a065a77590506265a775908162806295a042308276a173a0635062729065a7a697a397)) = box5620_14_gram178_run8 := by decide +kernel

private def box5620_14_gram178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram178_run8.bind (run row5620Orientation.signs 8 0x506295a065a77590506265a775908162806295a04230))).map Grid.toRows)
private def box5620_14_gram178_run16 : Option (Grid 12) := box5620_14_gram178_run16Rows.map Grid.ofRows
private theorem box5620_14_gram178_run16_eq : (box5620_14_gram178_run8.bind (run row5620Orientation.signs 8 0x506295a065a77590506265a775908162806295a04230)) = box5620_14_gram178_run16 := by decide +kernel

private def box5620_14_gram178_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram178_run16.bind (run row5620Orientation.signs 3 0x506295a065a7))).map Grid.toRows)
private def box5620_14_gram178_run24 : Option (Grid 12) := box5620_14_gram178_run24Rows.map Grid.ofRows
private theorem box5620_14_gram178_run24_eq : (box5620_14_gram178_run16.bind (run row5620Orientation.signs 3 0x506295a065a7)) = box5620_14_gram178_run24 := by decide +kernel

private theorem box5620_14_gram178_run : box5620_14_gram176_right.bind (run row5620Orientation.signs 27 0x506295a065a77590506265a775908162806295a042308276a173a0635062729065a7a697a397a0976097879671967693a09370939073) = box5620_14_gram178_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x506295a065a77590506265a775908162806295a042308276a173a0635062729065a7a697a397a0976097879671967693a09370939073 box5620_14_gram178_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x506295a065a77590506265a775908162806295a042308276a173a0635062729065a7a697a397 box5620_14_gram178_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x506295a065a77590506265a775908162806295a04230 box5620_14_gram178_run16_eq (box5620_14_gram178_run24_eq)))

private def box5620_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram178_run24 0 0 1 9 (58962108073530) false).map Grid.toRows)
private def box5620_14_gram178_left : Option (Grid 12) := box5620_14_gram178_leftRows.map Grid.ofRows
private theorem box5620_14_gram178_left_eq : splitChild? row5620Orientation.signs box5620_14_gram178_run24 0 0 1 9 (58962108073530) false = box5620_14_gram178_left := by decide +kernel

private def box5620_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram178_run24 0 0 1 9 (58962108073530) true).map Grid.toRows)
private def box5620_14_gram178_right : Option (Grid 12) := box5620_14_gram178_rightRows.map Grid.ofRows
private theorem box5620_14_gram178_right_eq : splitChild? row5620Orientation.signs box5620_14_gram178_run24 0 0 1 9 (58962108073530) true = box5620_14_gram178_right := by decide +kernel

private def box5620_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram178_left.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295759021909270a29772a5a295a29195a075902190))).map Grid.toRows)
private def box5620_14_gram179_run0 : Option (Grid 12) := box5620_14_gram179_run0Rows.map Grid.ofRows
private theorem box5620_14_gram179_run0_eq : (box5620_14_gram178_left.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295759021909270a29772a5a295a29195a075902190)) = box5620_14_gram179_run0 := by decide +kernel

private def box5620_14_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram179_run0.bind (run row5620Orientation.signs 8 0x321032972197927672a5a29575902190))).map Grid.toRows)
private def box5620_14_gram179_run8 : Option (Grid 12) := box5620_14_gram179_run8Rows.map Grid.ofRows
private theorem box5620_14_gram179_run8_eq : (box5620_14_gram179_run0.bind (run row5620Orientation.signs 8 0x321032972197927672a5a29575902190)) = box5620_14_gram179_run8 := by decide +kernel

private theorem box5620_14_gram179_run : box5620_14_gram178_left.bind (run row5620Orientation.signs 16 0x321032972197927672a5a295759021909270a29772a5a295a29195a075902190) = box5620_14_gram179_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x321032972197927672a5a295759021909270a29772a5a295a29195a075902190 box5620_14_gram179_run0_eq (box5620_14_gram179_run8_eq)

def box5620_14_gram179 : Tree 12 := .close 16 0x321032972197927672a5a295759021909270a29772a5a295a29195a075902190
private theorem box5620_14_gram179_checked : box5620_14_gram179.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram178_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram179_run (by decide +kernel)

private def box5620_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram178_right.bind (run row5620Orientation.signs 8 0x219492844283429198419821432132408130213083b78796329692868294819442838243804343914291809140919841))).map Grid.toRows)
private def box5620_14_gram180_run0 : Option (Grid 12) := box5620_14_gram180_run0Rows.map Grid.ofRows
private theorem box5620_14_gram180_run0_eq : (box5620_14_gram178_right.bind (run row5620Orientation.signs 8 0x219492844283429198419821432132408130213083b78796329692868294819442838243804343914291809140919841)) = box5620_14_gram180_run0 := by decide +kernel

private def box5620_14_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram180_run0.bind (run row5620Orientation.signs 8 0x219492844283429198419821432132408130213083b787963296928682948194))).map Grid.toRows)
private def box5620_14_gram180_run8 : Option (Grid 12) := box5620_14_gram180_run8Rows.map Grid.ofRows
private theorem box5620_14_gram180_run8_eq : (box5620_14_gram180_run0.bind (run row5620Orientation.signs 8 0x219492844283429198419821432132408130213083b787963296928682948194)) = box5620_14_gram180_run8 := by decide +kernel

private def box5620_14_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram180_run8.bind (run row5620Orientation.signs 8 0x21949284428342919841982143213240))).map Grid.toRows)
private def box5620_14_gram180_run16 : Option (Grid 12) := box5620_14_gram180_run16Rows.map Grid.ofRows
private theorem box5620_14_gram180_run16_eq : (box5620_14_gram180_run8.bind (run row5620Orientation.signs 8 0x21949284428342919841982143213240)) = box5620_14_gram180_run16 := by decide +kernel

private theorem box5620_14_gram180_run : box5620_14_gram178_right.bind (run row5620Orientation.signs 24 0x219492844283429198419821432132408130213083b78796329692868294819442838243804343914291809140919841) = box5620_14_gram180_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x219492844283429198419821432132408130213083b78796329692868294819442838243804343914291809140919841 box5620_14_gram180_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x219492844283429198419821432132408130213083b787963296928682948194 box5620_14_gram180_run8_eq (box5620_14_gram180_run16_eq))

def box5620_14_gram180 : Tree 12 := .close 24 0x219492844283429198419821432132408130213083b78796329692868294819442838243804343914291809140919841
private theorem box5620_14_gram180_checked : box5620_14_gram180.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram178_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram180_run (by decide +kernel)

def box5620_14_gram178 : Tree 12 := .split 27 0x506295a065a77590506265a775908162806295a042308276a173a0635062729065a7a697a397a0976097879671967693a09370939073 1 9 (58962108073530) box5620_14_gram179 box5620_14_gram180
private theorem box5620_14_gram178_checked : box5620_14_gram178.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram176_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram178_run box5620_14_gram178_left_eq box5620_14_gram178_right_eq box5620_14_gram179_checked box5620_14_gram180_checked

def box5620_14_gram176 : Tree 12 := .split 12 0x2130321021303210a06372902130a697a397329670939063 7 9 (-62631685911922) box5620_14_gram177 box5620_14_gram178
private theorem box5620_14_gram176_checked : box5620_14_gram176.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram174_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram176_run box5620_14_gram176_left_eq box5620_14_gram176_right_eq box5620_14_gram177_checked box5620_14_gram178_checked

def box5620_14_gram174 : Tree 12 := .split 4 0x4290819443914091 3 9 (-146785355814064) box5620_14_gram175 box5620_14_gram176
private theorem box5620_14_gram174_checked : box5620_14_gram174.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram166_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram174_run box5620_14_gram174_left_eq box5620_14_gram174_right_eq box5620_14_gram175_checked box5620_14_gram176_checked

def box5620_14_gram166 : Tree 12 := .split 1 0xa397 1 9 (48900859468590) box5620_14_gram167 box5620_14_gram174
private theorem box5620_14_gram166_checked : box5620_14_gram166.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram165_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram166_run box5620_14_gram166_left_eq box5620_14_gram166_right_eq box5620_14_gram167_checked box5620_14_gram174_checked

private def box5620_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram165_right.bind (run row5620Orientation.signs 8 0xa0638063a697a3976097b387879690769073607371637691))).map Grid.toRows)
private def box5620_14_gram181_run0 : Option (Grid 12) := box5620_14_gram181_run0Rows.map Grid.ofRows
private theorem box5620_14_gram181_run0_eq : (box5620_14_gram165_right.bind (run row5620Orientation.signs 8 0xa0638063a697a3976097b387879690769073607371637691)) = box5620_14_gram181_run0 := by decide +kernel

private def box5620_14_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram181_run0.bind (run row5620Orientation.signs 4 0xa0638063a697a397))).map Grid.toRows)
private def box5620_14_gram181_run8 : Option (Grid 12) := box5620_14_gram181_run8Rows.map Grid.ofRows
private theorem box5620_14_gram181_run8_eq : (box5620_14_gram181_run0.bind (run row5620Orientation.signs 4 0xa0638063a697a397)) = box5620_14_gram181_run8 := by decide +kernel

private theorem box5620_14_gram181_run : box5620_14_gram165_right.bind (run row5620Orientation.signs 12 0xa0638063a697a3976097b387879690769073607371637691) = box5620_14_gram181_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0xa0638063a697a3976097b387879690769073607371637691 box5620_14_gram181_run0_eq (box5620_14_gram181_run8_eq)

private def box5620_14_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram181_run8 0 0 3 9 (-146785355814064) false).map Grid.toRows)
private def box5620_14_gram181_left : Option (Grid 12) := box5620_14_gram181_leftRows.map Grid.ofRows
private theorem box5620_14_gram181_left_eq : splitChild? row5620Orientation.signs box5620_14_gram181_run8 0 0 3 9 (-146785355814064) false = box5620_14_gram181_left := by decide +kernel

private def box5620_14_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram181_run8 0 0 3 9 (-146785355814064) true).map Grid.toRows)
private def box5620_14_gram181_right : Option (Grid 12) := box5620_14_gram181_rightRows.map Grid.ofRows
private theorem box5620_14_gram181_right_eq : splitChild? row5620Orientation.signs box5620_14_gram181_run8 0 0 3 9 (-146785355814064) true = box5620_14_gram181_right := by decide +kernel

private def box5620_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram181_left.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972506243914091729071909130613065a7a697a3976097b38787968396729691769076769370936093b973907397639843))).map Grid.toRows)
private def box5620_14_gram182_run0 : Option (Grid 12) := box5620_14_gram182_run0Rows.map Grid.ofRows
private theorem box5620_14_gram182_run0_eq : (box5620_14_gram181_left.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972506243914091729071909130613065a7a697a3976097b38787968396729691769076769370936093b973907397639843)) = box5620_14_gram182_run0 := by decide +kernel

private def box5620_14_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram182_run0.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972506243914091729071909130613065a7a697a3976097b3878796839672969176))).map Grid.toRows)
private def box5620_14_gram182_run8 : Option (Grid 12) := box5620_14_gram182_run8Rows.map Grid.ofRows
private theorem box5620_14_gram182_run8_eq : (box5620_14_gram182_run0.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972506243914091729071909130613065a7a697a3976097b3878796839672969176)) = box5620_14_gram182_run8 := by decide +kernel

private def box5620_14_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram182_run8.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972506243914091729071909130613065a7))).map Grid.toRows)
private def box5620_14_gram182_run16 : Option (Grid 12) := box5620_14_gram182_run16Rows.map Grid.ofRows
private theorem box5620_14_gram182_run16_eq : (box5620_14_gram182_run8.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972506243914091729071909130613065a7)) = box5620_14_gram182_run16 := by decide +kernel

private def box5620_14_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram182_run16.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972))).map Grid.toRows)
private def box5620_14_gram182_run24 : Option (Grid 12) := box5620_14_gram182_run24Rows.map Grid.ofRows
private theorem box5620_14_gram182_run24_eq : (box5620_14_gram182_run16.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972)) = box5620_14_gram182_run24 := by decide +kernel

private def box5620_14_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram182_run24.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b3))).map Grid.toRows)
private def box5620_14_gram182_run32 : Option (Grid 12) := box5620_14_gram182_run32Rows.map Grid.ofRows
private theorem box5620_14_gram182_run32_eq : (box5620_14_gram182_run24.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b3)) = box5620_14_gram182_run32 := by decide +kernel

private def box5620_14_gram182_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram182_run32.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a097))).map Grid.toRows)
private def box5620_14_gram182_run40 : Option (Grid 12) := box5620_14_gram182_run40Rows.map Grid.ofRows
private theorem box5620_14_gram182_run40_eq : (box5620_14_gram182_run32.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a097)) = box5620_14_gram182_run40 := by decide +kernel

private def box5620_14_gram182_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram182_run40.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a290))).map Grid.toRows)
private def box5620_14_gram182_run48 : Option (Grid 12) := box5620_14_gram182_run48Rows.map Grid.ofRows
private theorem box5620_14_gram182_run48_eq : (box5620_14_gram182_run40.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a290)) = box5620_14_gram182_run48 := by decide +kernel

private def box5620_14_gram182_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram182_run48.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3))).map Grid.toRows)
private def box5620_14_gram182_run56 : Option (Grid 12) := box5620_14_gram182_run56Rows.map Grid.ofRows
private theorem box5620_14_gram182_run56_eq : (box5620_14_gram182_run48.bind (run row5620Orientation.signs 8 0x972072b882b7b297927672a5b294b98487b3)) = box5620_14_gram182_run56 := by decide +kernel

private def box5620_14_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram182_run56.bind (run row5620Orientation.signs 1 0x9720))).map Grid.toRows)
private def box5620_14_gram182_run64 : Option (Grid 12) := box5620_14_gram182_run64Rows.map Grid.ofRows
private theorem box5620_14_gram182_run64_eq : (box5620_14_gram182_run56.bind (run row5620Orientation.signs 1 0x9720)) = box5620_14_gram182_run64 := by decide +kernel

private theorem box5620_14_gram182_run : box5620_14_gram181_left.bind (run row5620Orientation.signs 65 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972506243914091729071909130613065a7a697a3976097b38787968396729691769076769370936093b973907397639843) = box5620_14_gram182_run64 :=
  run_from_eq row5620Orientation.signs 8 57 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972506243914091729071909130613065a7a697a3976097b38787968396729691769076769370936093b973907397639843 box5620_14_gram182_run0_eq (run_from_eq row5620Orientation.signs 8 49 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972506243914091729071909130613065a7a697a3976097b3878796839672969176 box5620_14_gram182_run8_eq (run_from_eq row5620Orientation.signs 8 41 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972506243914091729071909130613065a7 box5620_14_gram182_run16_eq (run_from_eq row5620Orientation.signs 8 33 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972 box5620_14_gram182_run24_eq (run_from_eq row5620Orientation.signs 8 25 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b3 box5620_14_gram182_run32_eq (run_from_eq row5620Orientation.signs 8 17 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a097 box5620_14_gram182_run40_eq (run_from_eq row5620Orientation.signs 8 9 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a290 box5620_14_gram182_run48_eq (run_from_eq row5620Orientation.signs 8 1 0x972072b882b7b297927672a5b294b98487b3 box5620_14_gram182_run56_eq (box5620_14_gram182_run64_eq))))))))

def box5620_14_gram182 : Tree 12 := .close 65 0x972072b882b7b297927672a5b294b98487b3b4834283b9724391b291a2617590a2907290429032902190913061309520a0976097b3879276827691769076b98487b37093b483b183b173a173a0738143b972506243914091729071909130613065a7a697a3976097b38787968396729691769076769370936093b973907397639843
private theorem box5620_14_gram182_checked : box5620_14_gram182.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram181_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram182_run (by decide +kernel)

private def box5620_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram181_right.bind (run row5620Orientation.signs 8 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210b38787b380624290213032106197b38792768276917672a5506240917290213065a78796329671967693809370939063))).map Grid.toRows)
private def box5620_14_gram183_run0 : Option (Grid 12) := box5620_14_gram183_run0Rows.map Grid.ofRows
private theorem box5620_14_gram183_run0_eq : (box5620_14_gram181_right.bind (run row5620Orientation.signs 8 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210b38787b380624290213032106197b38792768276917672a5506240917290213065a78796329671967693809370939063)) = box5620_14_gram183_run0 := by decide +kernel

private def box5620_14_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram183_run0.bind (run row5620Orientation.signs 8 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210b38787b380624290213032106197b38792768276917672a55062409172902130))).map Grid.toRows)
private def box5620_14_gram183_run8 : Option (Grid 12) := box5620_14_gram183_run8Rows.map Grid.ofRows
private theorem box5620_14_gram183_run8_eq : (box5620_14_gram183_run0.bind (run row5620Orientation.signs 8 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210b38787b380624290213032106197b38792768276917672a55062409172902130)) = box5620_14_gram183_run8 := by decide +kernel

private def box5620_14_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram183_run8.bind (run row5620Orientation.signs 8 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210b38787b380624290213032106197b387))).map Grid.toRows)
private def box5620_14_gram183_run16 : Option (Grid 12) := box5620_14_gram183_run16Rows.map Grid.ofRows
private theorem box5620_14_gram183_run16_eq : (box5620_14_gram183_run8.bind (run row5620Orientation.signs 8 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210b38787b380624290213032106197b387)) = box5620_14_gram183_run16 := by decide +kernel

private def box5620_14_gram183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram183_run16.bind (run row5620Orientation.signs 8 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210))).map Grid.toRows)
private def box5620_14_gram183_run24 : Option (Grid 12) := box5620_14_gram183_run24Rows.map Grid.ofRows
private theorem box5620_14_gram183_run24_eq : (box5620_14_gram183_run16.bind (run row5620Orientation.signs 8 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210)) = box5620_14_gram183_run24 := by decide +kernel

private def box5620_14_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram183_run24.bind (run row5620Orientation.signs 8 0xb3878396819487b39870b387839687b39870b387839687b398703210))).map Grid.toRows)
private def box5620_14_gram183_run32 : Option (Grid 12) := box5620_14_gram183_run32Rows.map Grid.ofRows
private theorem box5620_14_gram183_run32_eq : (box5620_14_gram183_run24.bind (run row5620Orientation.signs 8 0xb3878396819487b39870b387839687b39870b387839687b398703210)) = box5620_14_gram183_run32 := by decide +kernel

private def box5620_14_gram183_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram183_run32.bind (run row5620Orientation.signs 6 0xb3878396819487b39870b387))).map Grid.toRows)
private def box5620_14_gram183_run40 : Option (Grid 12) := box5620_14_gram183_run40Rows.map Grid.ofRows
private theorem box5620_14_gram183_run40_eq : (box5620_14_gram183_run32.bind (run row5620Orientation.signs 6 0xb3878396819487b39870b387)) = box5620_14_gram183_run40 := by decide +kernel

private theorem box5620_14_gram183_run : box5620_14_gram181_right.bind (run row5620Orientation.signs 46 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210b38787b380624290213032106197b38792768276917672a5506240917290213065a78796329671967693809370939063) = box5620_14_gram183_run40 :=
  run_from_eq row5620Orientation.signs 8 38 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210b38787b380624290213032106197b38792768276917672a5506240917290213065a78796329671967693809370939063 box5620_14_gram183_run0_eq (run_from_eq row5620Orientation.signs 8 30 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210b38787b380624290213032106197b38792768276917672a55062409172902130 box5620_14_gram183_run8_eq (run_from_eq row5620Orientation.signs 8 22 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210b38787b380624290213032106197b387 box5620_14_gram183_run16_eq (run_from_eq row5620Orientation.signs 8 14 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210 box5620_14_gram183_run24_eq (run_from_eq row5620Orientation.signs 8 6 0xb3878396819487b39870b387839687b39870b387839687b398703210 box5620_14_gram183_run32_eq (box5620_14_gram183_run40_eq)))))

private def box5620_14_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram183_run40 0 0 1 9 (53352378361585) false).map Grid.toRows)
private def box5620_14_gram183_left : Option (Grid 12) := box5620_14_gram183_leftRows.map Grid.ofRows
private theorem box5620_14_gram183_left_eq : splitChild? row5620Orientation.signs box5620_14_gram183_run40 0 0 1 9 (53352378361585) false = box5620_14_gram183_left := by decide +kernel

private def box5620_14_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram183_run40 0 0 1 9 (53352378361585) true).map Grid.toRows)
private def box5620_14_gram183_right : Option (Grid 12) := box5620_14_gram183_rightRows.map Grid.ofRows
private theorem box5620_14_gram183_right_eq : splitChild? row5620Orientation.signs box5620_14_gram183_run40 0 0 1 9 (53352378361585) true = box5620_14_gram183_right := by decide +kernel

private def box5620_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram183_left.bind (run row5620Orientation.signs 8 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a2619261726143217590729042902190952083b7a697a1976197b387879671969276917690764283a173607376914391429140919761))).map Grid.toRows)
private def box5620_14_gram184_run0 : Option (Grid 12) := box5620_14_gram184_run0Rows.map Grid.ofRows
private theorem box5620_14_gram184_run0_eq : (box5620_14_gram183_left.bind (run row5620Orientation.signs 8 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a2619261726143217590729042902190952083b7a697a1976197b387879671969276917690764283a173607376914391429140919761)) = box5620_14_gram184_run0 := by decide +kernel

private def box5620_14_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram184_run0.bind (run row5620Orientation.signs 8 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a2619261726143217590729042902190952083b7a697a1976197b38787967196927691769076))).map Grid.toRows)
private def box5620_14_gram184_run8 : Option (Grid 12) := box5620_14_gram184_run8Rows.map Grid.ofRows
private theorem box5620_14_gram184_run8_eq : (box5620_14_gram184_run0.bind (run row5620Orientation.signs 8 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a2619261726143217590729042902190952083b7a697a1976197b38787967196927691769076)) = box5620_14_gram184_run8 := by decide +kernel

private def box5620_14_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram184_run8.bind (run row5620Orientation.signs 8 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a2619261726143217590729042902190952083b7a697))).map Grid.toRows)
private def box5620_14_gram184_run16 : Option (Grid 12) := box5620_14_gram184_run16Rows.map Grid.ofRows
private theorem box5620_14_gram184_run16_eq : (box5620_14_gram184_run8.bind (run row5620Orientation.signs 8 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a2619261726143217590729042902190952083b7a697)) = box5620_14_gram184_run16 := by decide +kernel

private def box5620_14_gram184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram184_run16.bind (run row5620Orientation.signs 8 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a26192617261))).map Grid.toRows)
private def box5620_14_gram184_run24 : Option (Grid 12) := box5620_14_gram184_run24Rows.map Grid.ofRows
private theorem box5620_14_gram184_run24_eq : (box5620_14_gram184_run16.bind (run row5620Orientation.signs 8 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a26192617261)) = box5620_14_gram184_run24 := by decide +kernel

private def box5620_14_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram184_run24.bind (run row5620Orientation.signs 7 0x72b882b7b297879672a5b294b984))).map Grid.toRows)
private def box5620_14_gram184_run32 : Option (Grid 12) := box5620_14_gram184_run32Rows.map Grid.ofRows
private theorem box5620_14_gram184_run32_eq : (box5620_14_gram184_run24.bind (run row5620Orientation.signs 7 0x72b882b7b297879672a5b294b984)) = box5620_14_gram184_run32 := by decide +kernel

private theorem box5620_14_gram184_run : box5620_14_gram183_left.bind (run row5620Orientation.signs 39 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a2619261726143217590729042902190952083b7a697a1976197b387879671969276917690764283a173607376914391429140919761) = box5620_14_gram184_run32 :=
  run_from_eq row5620Orientation.signs 8 31 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a2619261726143217590729042902190952083b7a697a1976197b387879671969276917690764283a173607376914391429140919761 box5620_14_gram184_run0_eq (run_from_eq row5620Orientation.signs 8 23 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a2619261726143217590729042902190952083b7a697a1976197b38787967196927691769076 box5620_14_gram184_run8_eq (run_from_eq row5620Orientation.signs 8 15 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a2619261726143217590729042902190952083b7a697 box5620_14_gram184_run16_eq (run_from_eq row5620Orientation.signs 8 7 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a26192617261 box5620_14_gram184_run24_eq (box5620_14_gram184_run32_eq))))

def box5620_14_gram184 : Tree 12 := .close 39 0x72b882b7b297879672a5b294b98487b3b483b972a2919761a2619261726143217590729042902190952083b7a697a1976197b387879671969276917690764283a173607376914391429140919761
private theorem box5620_14_gram184_checked : box5620_14_gram184.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram183_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram184_run (by decide +kernel)

private def box5620_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram183_right.bind (run row5620Orientation.signs 8 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b4834283b24382914291984172909870423081302130b38787968396729632969286819487b3b48380434391409198419870))).map Grid.toRows)
private def box5620_14_gram185_run0 : Option (Grid 12) := box5620_14_gram185_run0Rows.map Grid.ofRows
private theorem box5620_14_gram185_run0_eq : (box5620_14_gram183_right.bind (run row5620Orientation.signs 8 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b4834283b24382914291984172909870423081302130b38787968396729632969286819487b3b48380434391409198419870)) = box5620_14_gram185_run0 := by decide +kernel

private def box5620_14_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram185_run0.bind (run row5620Orientation.signs 8 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b4834283b24382914291984172909870423081302130b38787968396729632969286))).map Grid.toRows)
private def box5620_14_gram185_run8 : Option (Grid 12) := box5620_14_gram185_run8Rows.map Grid.ofRows
private theorem box5620_14_gram185_run8_eq : (box5620_14_gram185_run0.bind (run row5620Orientation.signs 8 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b4834283b24382914291984172909870423081302130b38787968396729632969286)) = box5620_14_gram185_run8 := by decide +kernel

private def box5620_14_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram185_run8.bind (run row5620Orientation.signs 8 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b4834283b243829142919841729098704230))).map Grid.toRows)
private def box5620_14_gram185_run16 : Option (Grid 12) := box5620_14_gram185_run16Rows.map Grid.ofRows
private theorem box5620_14_gram185_run16_eq : (box5620_14_gram185_run8.bind (run row5620Orientation.signs 8 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b4834283b243829142919841729098704230)) = box5620_14_gram185_run16 := by decide +kernel

private def box5620_14_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram185_run16.bind (run row5620Orientation.signs 8 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b483))).map Grid.toRows)
private def box5620_14_gram185_run24 : Option (Grid 12) := box5620_14_gram185_run24Rows.map Grid.ofRows
private theorem box5620_14_gram185_run24_eq : (box5620_14_gram185_run16.bind (run row5620Orientation.signs 8 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b483)) = box5620_14_gram185_run24 := by decide +kernel

private def box5620_14_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram185_run24.bind (run row5620Orientation.signs 8 0x8342429143219270213072b883b7b2978796))).map Grid.toRows)
private def box5620_14_gram185_run32 : Option (Grid 12) := box5620_14_gram185_run32Rows.map Grid.ofRows
private theorem box5620_14_gram185_run32_eq : (box5620_14_gram185_run24.bind (run row5620Orientation.signs 8 0x8342429143219270213072b883b7b2978796)) = box5620_14_gram185_run32 := by decide +kernel

private def box5620_14_gram185_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram185_run32.bind (run row5620Orientation.signs 1 0x8342))).map Grid.toRows)
private def box5620_14_gram185_run40 : Option (Grid 12) := box5620_14_gram185_run40Rows.map Grid.ofRows
private theorem box5620_14_gram185_run40_eq : (box5620_14_gram185_run32.bind (run row5620Orientation.signs 1 0x8342)) = box5620_14_gram185_run40 := by decide +kernel

private theorem box5620_14_gram185_run : box5620_14_gram183_right.bind (run row5620Orientation.signs 41 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b4834283b24382914291984172909870423081302130b38787968396729632969286819487b3b48380434391409198419870) = box5620_14_gram185_run40 :=
  run_from_eq row5620Orientation.signs 8 33 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b4834283b24382914291984172909870423081302130b38787968396729632969286819487b3b48380434391409198419870 box5620_14_gram185_run0_eq (run_from_eq row5620Orientation.signs 8 25 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b4834283b24382914291984172909870423081302130b38787968396729632969286 box5620_14_gram185_run8_eq (run_from_eq row5620Orientation.signs 8 17 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b4834283b243829142919841729098704230 box5620_14_gram185_run16_eq (run_from_eq row5620Orientation.signs 8 9 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b483 box5620_14_gram185_run24_eq (run_from_eq row5620Orientation.signs 8 1 0x8342429143219270213072b883b7b2978796 box5620_14_gram185_run32_eq (box5620_14_gram185_run40_eq)))))

def box5620_14_gram185 : Tree 12 := .close 41 0x8342429143219270213072b883b7b297879672963296928692768294b98487b3b4834283b24382914291984172909870423081302130b38787968396729632969286819487b3b48380434391409198419870
private theorem box5620_14_gram185_checked : box5620_14_gram185.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram183_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram185_run (by decide +kernel)

def box5620_14_gram183 : Tree 12 := .split 46 0xb3878396819487b39870b387839687b39870b387839687b398703210b387839687b3b9738162987021303210b38787b380624290213032106197b38792768276917672a5506240917290213065a78796329671967693809370939063 1 9 (53352378361585) box5620_14_gram184 box5620_14_gram185
private theorem box5620_14_gram183_checked : box5620_14_gram183.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram181_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram183_run box5620_14_gram183_left_eq box5620_14_gram183_right_eq box5620_14_gram184_checked box5620_14_gram185_checked

def box5620_14_gram181 : Tree 12 := .split 12 0xa0638063a697a3976097b387879690769073607371637691 3 9 (-146785355814064) box5620_14_gram182 box5620_14_gram183
private theorem box5620_14_gram181_checked : box5620_14_gram181.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram165_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram181_run box5620_14_gram181_left_eq box5620_14_gram181_right_eq box5620_14_gram182_checked box5620_14_gram183_checked

def box5620_14_gram165 : Tree 12 := .split 3 0x839676939063 7 9 (-51347244694185) box5620_14_gram166 box5620_14_gram181
private theorem box5620_14_gram165_checked : box5620_14_gram165.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram163_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram165_run box5620_14_gram165_left_eq box5620_14_gram165_right_eq box5620_14_gram166_checked box5620_14_gram181_checked

def box5620_14_gram163 : Tree 12 := .split 0 0x0 3 9 (-163427755955483) box5620_14_gram164 box5620_14_gram165
private theorem box5620_14_gram163_checked : box5620_14_gram163.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram162_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram163_run box5620_14_gram163_left_eq box5620_14_gram163_right_eq box5620_14_gram164_checked box5620_14_gram165_checked

private def box5620_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram162_right.bind (run row5620Orientation.signs 8 0x3210329692862186819498328261984193218130213032108396928621868194829198418130806282918031839681949321))).map Grid.toRows)
private def box5620_14_gram186_run0 : Option (Grid 12) := box5620_14_gram186_run0Rows.map Grid.ofRows
private theorem box5620_14_gram186_run0_eq : (box5620_14_gram162_right.bind (run row5620Orientation.signs 8 0x3210329692862186819498328261984193218130213032108396928621868194829198418130806282918031839681949321)) = box5620_14_gram186_run0 := by decide +kernel

private def box5620_14_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram186_run0.bind (run row5620Orientation.signs 8 0x32103296928621868194983282619841932181302130321083969286218681948291))).map Grid.toRows)
private def box5620_14_gram186_run8 : Option (Grid 12) := box5620_14_gram186_run8Rows.map Grid.ofRows
private theorem box5620_14_gram186_run8_eq : (box5620_14_gram186_run0.bind (run row5620Orientation.signs 8 0x32103296928621868194983282619841932181302130321083969286218681948291)) = box5620_14_gram186_run8 := by decide +kernel

private def box5620_14_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram186_run8.bind (run row5620Orientation.signs 8 0x321032969286218681949832826198419321))).map Grid.toRows)
private def box5620_14_gram186_run16 : Option (Grid 12) := box5620_14_gram186_run16Rows.map Grid.ofRows
private theorem box5620_14_gram186_run16_eq : (box5620_14_gram186_run8.bind (run row5620Orientation.signs 8 0x321032969286218681949832826198419321)) = box5620_14_gram186_run16 := by decide +kernel

private def box5620_14_gram186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram186_run16.bind (run row5620Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5620_14_gram186_run24 : Option (Grid 12) := box5620_14_gram186_run24Rows.map Grid.ofRows
private theorem box5620_14_gram186_run24_eq : (box5620_14_gram186_run16.bind (run row5620Orientation.signs 1 0x3210)) = box5620_14_gram186_run24 := by decide +kernel

private theorem box5620_14_gram186_run : box5620_14_gram162_right.bind (run row5620Orientation.signs 25 0x3210329692862186819498328261984193218130213032108396928621868194829198418130806282918031839681949321) = box5620_14_gram186_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x3210329692862186819498328261984193218130213032108396928621868194829198418130806282918031839681949321 box5620_14_gram186_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x32103296928621868194983282619841932181302130321083969286218681948291 box5620_14_gram186_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x321032969286218681949832826198419321 box5620_14_gram186_run16_eq (box5620_14_gram186_run24_eq)))

def box5620_14_gram186 : Tree 12 := .close 25 0x3210329692862186819498328261984193218130213032108396928621868194829198418130806282918031839681949321
private theorem box5620_14_gram186_checked : box5620_14_gram186.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram162_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram186_run (by decide +kernel)

def box5620_14_gram162 : Tree 12 := .split 3 0x937676939073 1 9 (69023356678470) box5620_14_gram163 box5620_14_gram186
theorem box5620_14_gram162_checked : box5620_14_gram162.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram122_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram162_run box5620_14_gram162_left_eq box5620_14_gram162_right_eq box5620_14_gram163_checked box5620_14_gram186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
