module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

/-! # Gram checks for row 27658 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram153_right.bind (run row27658Orientation.signs 9 0x975376535341403143509540547143715071))).map Grid.toRows)
private def box27658_10_gram163_run0 : Option (Grid 12) := box27658_10_gram163_run0Rows.map Grid.ofRows
private theorem box27658_10_gram163_run0_eq : (box27658_10_gram153_right.bind (run row27658Orientation.signs 9 0x975376535341403143509540547143715071)) = box27658_10_gram163_run0 := by decide +kernel

private theorem box27658_10_gram163_run : box27658_10_gram153_right.bind (run row27658Orientation.signs 9 0x975376535341403143509540547143715071) = box27658_10_gram163_run0 :=
  box27658_10_gram163_run0_eq

private def box27658_10_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram163_run0 0 0 0 7 (124583132639764) false).map Grid.toRows)
private def box27658_10_gram163_left : Option (Grid 12) := box27658_10_gram163_leftRows.map Grid.ofRows
private theorem box27658_10_gram163_left_eq : splitChild? row27658Orientation.signs box27658_10_gram163_run0 0 0 0 7 (124583132639764) false = box27658_10_gram163_left := by decide +kernel

private def box27658_10_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram163_run0 0 0 0 7 (124583132639764) true).map Grid.toRows)
private def box27658_10_gram163_right : Option (Grid 12) := box27658_10_gram163_rightRows.map Grid.ofRows
private theorem box27658_10_gram163_right_eq : splitChild? row27658Orientation.signs box27658_10_gram163_run0 0 0 0 7 (124583132639764) true = box27658_10_gram163_right := by decide +kernel

private theorem box27658_10_gram164_run : box27658_10_gram163_left.bind (run row27658Orientation.signs 0 0x0) = box27658_10_gram163_left :=
  run_from_zero row27658Orientation.signs 0 box27658_10_gram163_left

private def box27658_10_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram163_left 0 0 1 7 (-75281133145543) false).map Grid.toRows)
private def box27658_10_gram164_left : Option (Grid 12) := box27658_10_gram164_leftRows.map Grid.ofRows
private theorem box27658_10_gram164_left_eq : splitChild? row27658Orientation.signs box27658_10_gram163_left 0 0 1 7 (-75281133145543) false = box27658_10_gram164_left := by decide +kernel

private def box27658_10_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram163_left 0 0 1 7 (-75281133145543) true).map Grid.toRows)
private def box27658_10_gram164_right : Option (Grid 12) := box27658_10_gram164_rightRows.map Grid.ofRows
private theorem box27658_10_gram164_right_eq : splitChild? row27658Orientation.signs box27658_10_gram163_left 0 0 1 7 (-75281133145543) true = box27658_10_gram164_right := by decide +kernel

private def box27658_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram164_left.bind (run row27658Orientation.signs 15 0xb184b1939174425097409053534140319540b38484715471437150717310))).map Grid.toRows)
private def box27658_10_gram165_run0 : Option (Grid 12) := box27658_10_gram165_run0Rows.map Grid.ofRows
private theorem box27658_10_gram165_run0_eq : (box27658_10_gram164_left.bind (run row27658Orientation.signs 15 0xb184b1939174425097409053534140319540b38484715471437150717310)) = box27658_10_gram165_run0 := by decide +kernel

private theorem box27658_10_gram165_run : box27658_10_gram164_left.bind (run row27658Orientation.signs 15 0xb184b1939174425097409053534140319540b38484715471437150717310) = box27658_10_gram165_run0 :=
  box27658_10_gram165_run0_eq

private def box27658_10_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram165_run0 0 0 0 7 (119053292481493) false).map Grid.toRows)
private def box27658_10_gram165_left : Option (Grid 12) := box27658_10_gram165_leftRows.map Grid.ofRows
private theorem box27658_10_gram165_left_eq : splitChild? row27658Orientation.signs box27658_10_gram165_run0 0 0 0 7 (119053292481493) false = box27658_10_gram165_left := by decide +kernel

private def box27658_10_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram165_run0 0 0 0 7 (119053292481493) true).map Grid.toRows)
private def box27658_10_gram165_right : Option (Grid 12) := box27658_10_gram165_rightRows.map Grid.ofRows
private theorem box27658_10_gram165_right_eq : splitChild? row27658Orientation.signs box27658_10_gram165_run0 0 0 0 7 (119053292481493) true = box27658_10_gram165_right := by decide +kernel

private def box27658_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram165_left.bind (run row27658Orientation.signs 32 0xb296b621b296b621b296b193b6216197b2969174b193b6219270974095406197b296917492539053b621927097409540b193b296b2849174925390536132b281827152714271217097409540619791742174b283b6739053b781534182704270b74097409540b384b0845074b083807376324371407132707310))).map Grid.toRows)
private def box27658_10_gram166_run0 : Option (Grid 12) := box27658_10_gram166_run0Rows.map Grid.ofRows
private theorem box27658_10_gram166_run0_eq : (box27658_10_gram165_left.bind (run row27658Orientation.signs 32 0xb296b621b296b621b296b193b6216197b2969174b193b6219270974095406197b296917492539053b621927097409540b193b296b2849174925390536132b281827152714271217097409540619791742174b283b6739053b781534182704270b74097409540b384b0845074b083807376324371407132707310)) = box27658_10_gram166_run0 := by decide +kernel

private def box27658_10_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram166_run0.bind (run row27658Orientation.signs 29 0xb296b621b296b621b296b193b6216197b2969174b193b6219270974095406197b296917492539053b621927097409540b193b296b28491749253))).map Grid.toRows)
private def box27658_10_gram166_run32 : Option (Grid 12) := box27658_10_gram166_run32Rows.map Grid.ofRows
private theorem box27658_10_gram166_run32_eq : (box27658_10_gram166_run0.bind (run row27658Orientation.signs 29 0xb296b621b296b621b296b193b6216197b2969174b193b6219270974095406197b296917492539053b621927097409540b193b296b28491749253)) = box27658_10_gram166_run32 := by decide +kernel

private theorem box27658_10_gram166_run : box27658_10_gram165_left.bind (run row27658Orientation.signs 61 0xb296b621b296b621b296b193b6216197b2969174b193b6219270974095406197b296917492539053b621927097409540b193b296b2849174925390536132b281827152714271217097409540619791742174b283b6739053b781534182704270b74097409540b384b0845074b083807376324371407132707310) = box27658_10_gram166_run32 :=
  run_from_eq row27658Orientation.signs 32 29 0xb296b621b296b621b296b193b6216197b2969174b193b6219270974095406197b296917492539053b621927097409540b193b296b2849174925390536132b281827152714271217097409540619791742174b283b6739053b781534182704270b74097409540b384b0845074b083807376324371407132707310 box27658_10_gram166_run0_eq (box27658_10_gram166_run32_eq)

private def box27658_10_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram166_run32 0 0 1 7 (-78078974266748) false).map Grid.toRows)
private def box27658_10_gram166_left : Option (Grid 12) := box27658_10_gram166_leftRows.map Grid.ofRows
private theorem box27658_10_gram166_left_eq : splitChild? row27658Orientation.signs box27658_10_gram166_run32 0 0 1 7 (-78078974266748) false = box27658_10_gram166_left := by decide +kernel

private def box27658_10_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram166_run32 0 0 1 7 (-78078974266748) true).map Grid.toRows)
private def box27658_10_gram166_right : Option (Grid 12) := box27658_10_gram166_rightRows.map Grid.ofRows
private theorem box27658_10_gram166_right_eq : splitChild? row27658Orientation.signs box27658_10_gram166_run32 0 0 1 7 (-78078974266748) true = box27658_10_gram166_right := by decide +kernel

private def box27658_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram166_left.bind (run row27658Orientation.signs 32 0xb2a5a265b593526395626352954065bab5939253905365325341b62195406197b296b384b28450749253905376325471437182715271427150714071b621327021707310))).map Grid.toRows)
private def box27658_10_gram167_run0 : Option (Grid 12) := box27658_10_gram167_run0Rows.map Grid.ofRows
private theorem box27658_10_gram167_run0_eq : (box27658_10_gram166_left.bind (run row27658Orientation.signs 32 0xb2a5a265b593526395626352954065bab5939253905365325341b62195406197b296b384b28450749253905376325471437182715271427150714071b621327021707310)) = box27658_10_gram167_run0 := by decide +kernel

private def box27658_10_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram167_run0.bind (run row27658Orientation.signs 2 0xb2a5a265))).map Grid.toRows)
private def box27658_10_gram167_run32 : Option (Grid 12) := box27658_10_gram167_run32Rows.map Grid.ofRows
private theorem box27658_10_gram167_run32_eq : (box27658_10_gram167_run0.bind (run row27658Orientation.signs 2 0xb2a5a265)) = box27658_10_gram167_run32 := by decide +kernel

private theorem box27658_10_gram167_run : box27658_10_gram166_left.bind (run row27658Orientation.signs 34 0xb2a5a265b593526395626352954065bab5939253905365325341b62195406197b296b384b28450749253905376325471437182715271427150714071b621327021707310) = box27658_10_gram167_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0xb2a5a265b593526395626352954065bab5939253905365325341b62195406197b296b384b28450749253905376325471437182715271427150714071b621327021707310 box27658_10_gram167_run0_eq (box27658_10_gram167_run32_eq)

def box27658_10_gram167 : Tree 12 := .close 34 0xb2a5a265b593526395626352954065bab5939253905365325341b62195406197b296b384b28450749253905376325471437182715271427150714071b621327021707310
private theorem box27658_10_gram167_checked : box27658_10_gram167.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram166_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram167_run (by decide +kernel)

private def box27658_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram166_right.bind (run row27658Orientation.signs 32 0xb1626152b13265bab296b6a5b284b59392536532847182715341b621b3214270954065bab296b284b1845074b5938173925390536132847154715371437182715271427150714071b621327021707310))).map Grid.toRows)
private def box27658_10_gram168_run0 : Option (Grid 12) := box27658_10_gram168_run0Rows.map Grid.ofRows
private theorem box27658_10_gram168_run0_eq : (box27658_10_gram166_right.bind (run row27658Orientation.signs 32 0xb1626152b13265bab296b6a5b284b59392536532847182715341b621b3214270954065bab296b284b1845074b5938173925390536132847154715371437182715271427150714071b621327021707310)) = box27658_10_gram168_run0 := by decide +kernel

private def box27658_10_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram168_run0.bind (run row27658Orientation.signs 8 0xb1626152b13265bab296b6a5b284b593))).map Grid.toRows)
private def box27658_10_gram168_run32 : Option (Grid 12) := box27658_10_gram168_run32Rows.map Grid.ofRows
private theorem box27658_10_gram168_run32_eq : (box27658_10_gram168_run0.bind (run row27658Orientation.signs 8 0xb1626152b13265bab296b6a5b284b593)) = box27658_10_gram168_run32 := by decide +kernel

private theorem box27658_10_gram168_run : box27658_10_gram166_right.bind (run row27658Orientation.signs 40 0xb1626152b13265bab296b6a5b284b59392536532847182715341b621b3214270954065bab296b284b1845074b5938173925390536132847154715371437182715271427150714071b621327021707310) = box27658_10_gram168_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0xb1626152b13265bab296b6a5b284b59392536532847182715341b621b3214270954065bab296b284b1845074b5938173925390536132847154715371437182715271427150714071b621327021707310 box27658_10_gram168_run0_eq (box27658_10_gram168_run32_eq)

def box27658_10_gram168 : Tree 12 := .close 40 0xb1626152b13265bab296b6a5b284b59392536532847182715341b621b3214270954065bab296b284b1845074b5938173925390536132847154715371437182715271427150714071b621327021707310
private theorem box27658_10_gram168_checked : box27658_10_gram168.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram166_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram168_run (by decide +kernel)

def box27658_10_gram166 : Tree 12 := .split 61 0xb296b621b296b621b296b193b6216197b2969174b193b6219270974095406197b296917492539053b621927097409540b193b296b2849174925390536132b281827152714271217097409540619791742174b283b6739053b781534182704270b74097409540b384b0845074b083807376324371407132707310 1 7 (-78078974266748) box27658_10_gram167 box27658_10_gram168
private theorem box27658_10_gram166_checked : box27658_10_gram166.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram165_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram166_run box27658_10_gram166_left_eq box27658_10_gram166_right_eq box27658_10_gram167_checked box27658_10_gram168_checked

private def box27658_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram165_right.bind (run row27658Orientation.signs 17 0xb1939174b593b74097409540b0839053534140319540b38490534371507132707310))).map Grid.toRows)
private def box27658_10_gram169_run0 : Option (Grid 12) := box27658_10_gram169_run0Rows.map Grid.ofRows
private theorem box27658_10_gram169_run0_eq : (box27658_10_gram165_right.bind (run row27658Orientation.signs 17 0xb1939174b593b74097409540b0839053534140319540b38490534371507132707310)) = box27658_10_gram169_run0 := by decide +kernel

private theorem box27658_10_gram169_run : box27658_10_gram165_right.bind (run row27658Orientation.signs 17 0xb1939174b593b74097409540b0839053534140319540b38490534371507132707310) = box27658_10_gram169_run0 :=
  box27658_10_gram169_run0_eq

private def box27658_10_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram169_run0 0 0 1 7 (-78078974266748) false).map Grid.toRows)
private def box27658_10_gram169_left : Option (Grid 12) := box27658_10_gram169_leftRows.map Grid.ofRows
private theorem box27658_10_gram169_left_eq : splitChild? row27658Orientation.signs box27658_10_gram169_run0 0 0 1 7 (-78078974266748) false = box27658_10_gram169_left := by decide +kernel

private def box27658_10_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram169_run0 0 0 1 7 (-78078974266748) true).map Grid.toRows)
private def box27658_10_gram169_right : Option (Grid 12) := box27658_10_gram169_rightRows.map Grid.ofRows
private theorem box27658_10_gram169_right_eq : splitChild? row27658Orientation.signs box27658_10_gram169_run0 0 0 1 7 (-78078974266748) true = box27658_10_gram169_right := by decide +kernel

private def box27658_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram169_left.bind (run row27658Orientation.signs 25 0x21755263635265bab695b593527365325341954065bab695b384657352732173905376325471437150714071327021707310))).map Grid.toRows)
private def box27658_10_gram170_run0 : Option (Grid 12) := box27658_10_gram170_run0Rows.map Grid.ofRows
private theorem box27658_10_gram170_run0_eq : (box27658_10_gram169_left.bind (run row27658Orientation.signs 25 0x21755263635265bab695b593527365325341954065bab695b384657352732173905376325471437150714071327021707310)) = box27658_10_gram170_run0 := by decide +kernel

private theorem box27658_10_gram170_run : box27658_10_gram169_left.bind (run row27658Orientation.signs 25 0x21755263635265bab695b593527365325341954065bab695b384657352732173905376325471437150714071327021707310) = box27658_10_gram170_run0 :=
  box27658_10_gram170_run0_eq

def box27658_10_gram170 : Tree 12 := .close 25 0x21755263635265bab695b593527365325341954065bab695b384657352732173905376325471437150714071327021707310
private theorem box27658_10_gram170_checked : box27658_10_gram170.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram169_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram170_run (by decide +kernel)

private def box27658_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram169_right.bind (run row27658Orientation.signs 27 0x954065bab6959174b5939053653250319740954065bab695b593527390536532b781534140319540b384b18490538471547143715071))).map Grid.toRows)
private def box27658_10_gram171_run0 : Option (Grid 12) := box27658_10_gram171_run0Rows.map Grid.ofRows
private theorem box27658_10_gram171_run0_eq : (box27658_10_gram169_right.bind (run row27658Orientation.signs 27 0x954065bab6959174b5939053653250319740954065bab695b593527390536532b781534140319540b384b18490538471547143715071)) = box27658_10_gram171_run0 := by decide +kernel

private theorem box27658_10_gram171_run : box27658_10_gram169_right.bind (run row27658Orientation.signs 27 0x954065bab6959174b5939053653250319740954065bab695b593527390536532b781534140319540b384b18490538471547143715071) = box27658_10_gram171_run0 :=
  box27658_10_gram171_run0_eq

private def box27658_10_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram171_run0 0 0 0 7 (121818212560628) false).map Grid.toRows)
private def box27658_10_gram171_left : Option (Grid 12) := box27658_10_gram171_leftRows.map Grid.ofRows
private theorem box27658_10_gram171_left_eq : splitChild? row27658Orientation.signs box27658_10_gram171_run0 0 0 0 7 (121818212560628) false = box27658_10_gram171_left := by decide +kernel

private def box27658_10_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram171_run0 0 0 0 7 (121818212560628) true).map Grid.toRows)
private def box27658_10_gram171_right : Option (Grid 12) := box27658_10_gram171_rightRows.map Grid.ofRows
private theorem box27658_10_gram171_right_eq : splitChild? row27658Orientation.signs box27658_10_gram171_run0 0 0 0 7 (121818212560628) true = box27658_10_gram171_right := by decide +kernel

private def box27658_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram171_left.bind (run row27658Orientation.signs 27 0x721021b821b6b296b176b6a56175b284b593b193b283b673657382738173617321739253763253718271427032709170217097407310))).map Grid.toRows)
private def box27658_10_gram172_run0 : Option (Grid 12) := box27658_10_gram172_run0Rows.map Grid.ofRows
private theorem box27658_10_gram172_run0_eq : (box27658_10_gram171_left.bind (run row27658Orientation.signs 27 0x721021b821b6b296b176b6a56175b284b593b193b283b673657382738173617321739253763253718271427032709170217097407310)) = box27658_10_gram172_run0 := by decide +kernel

private theorem box27658_10_gram172_run : box27658_10_gram171_left.bind (run row27658Orientation.signs 27 0x721021b821b6b296b176b6a56175b284b593b193b283b673657382738173617321739253763253718271427032709170217097407310) = box27658_10_gram172_run0 :=
  box27658_10_gram172_run0_eq

def box27658_10_gram172 : Tree 12 := .close 27 0x721021b821b6b296b176b6a56175b284b593b193b283b673657382738173617321739253763253718271427032709170217097407310
private theorem box27658_10_gram172_checked : box27658_10_gram172.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram171_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram172_run (by decide +kernel)

private def box27658_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram171_right.bind (run row27658Orientation.signs 28 0xb176b6a56175b593b1936532b7815341954065bab5a6b176b6a5b6956175b384917465735273617390537632437150714071327097407310))).map Grid.toRows)
private def box27658_10_gram173_run0 : Option (Grid 12) := box27658_10_gram173_run0Rows.map Grid.ofRows
private theorem box27658_10_gram173_run0_eq : (box27658_10_gram171_right.bind (run row27658Orientation.signs 28 0xb176b6a56175b593b1936532b7815341954065bab5a6b176b6a5b6956175b384917465735273617390537632437150714071327097407310)) = box27658_10_gram173_run0 := by decide +kernel

private theorem box27658_10_gram173_run : box27658_10_gram171_right.bind (run row27658Orientation.signs 28 0xb176b6a56175b593b1936532b7815341954065bab5a6b176b6a5b6956175b384917465735273617390537632437150714071327097407310) = box27658_10_gram173_run0 :=
  box27658_10_gram173_run0_eq

def box27658_10_gram173 : Tree 12 := .close 28 0xb176b6a56175b593b1936532b7815341954065bab5a6b176b6a5b6956175b384917465735273617390537632437150714071327097407310
private theorem box27658_10_gram173_checked : box27658_10_gram173.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram171_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram173_run (by decide +kernel)

def box27658_10_gram171 : Tree 12 := .split 27 0x954065bab6959174b5939053653250319740954065bab695b593527390536532b781534140319540b384b18490538471547143715071 0 7 (121818212560628) box27658_10_gram172 box27658_10_gram173
private theorem box27658_10_gram171_checked : box27658_10_gram171.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram169_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram171_run box27658_10_gram171_left_eq box27658_10_gram171_right_eq box27658_10_gram172_checked box27658_10_gram173_checked

def box27658_10_gram169 : Tree 12 := .split 17 0xb1939174b593b74097409540b0839053534140319540b38490534371507132707310 1 7 (-78078974266748) box27658_10_gram170 box27658_10_gram171
private theorem box27658_10_gram169_checked : box27658_10_gram169.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram165_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram169_run box27658_10_gram169_left_eq box27658_10_gram169_right_eq box27658_10_gram170_checked box27658_10_gram171_checked

def box27658_10_gram165 : Tree 12 := .split 15 0xb184b1939174425097409053534140319540b38484715471437150717310 0 7 (119053292481493) box27658_10_gram166 box27658_10_gram169
private theorem box27658_10_gram165_checked : box27658_10_gram165.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram164_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram165_run box27658_10_gram165_left_eq box27658_10_gram165_right_eq box27658_10_gram166_checked box27658_10_gram169_checked

private def box27658_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram164_right.bind (run row27658Orientation.signs 25 0x9540b184b193905386729540b384917421744270974042539053407153414031435095407632847154714371507132707310))).map Grid.toRows)
private def box27658_10_gram174_run0 : Option (Grid 12) := box27658_10_gram174_run0Rows.map Grid.ofRows
private theorem box27658_10_gram174_run0_eq : (box27658_10_gram164_right.bind (run row27658Orientation.signs 25 0x9540b184b193905386729540b384917421744270974042539053407153414031435095407632847154714371507132707310)) = box27658_10_gram174_run0 := by decide +kernel

private theorem box27658_10_gram174_run : box27658_10_gram164_right.bind (run row27658Orientation.signs 25 0x9540b184b193905386729540b384917421744270974042539053407153414031435095407632847154714371507132707310) = box27658_10_gram174_run0 :=
  box27658_10_gram174_run0_eq

private def box27658_10_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram174_run0 0 0 0 7 (119053292481493) false).map Grid.toRows)
private def box27658_10_gram174_left : Option (Grid 12) := box27658_10_gram174_leftRows.map Grid.ofRows
private theorem box27658_10_gram174_left_eq : splitChild? row27658Orientation.signs box27658_10_gram174_run0 0 0 0 7 (119053292481493) false = box27658_10_gram174_left := by decide +kernel

private def box27658_10_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram174_run0 0 0 0 7 (119053292481493) true).map Grid.toRows)
private def box27658_10_gram174_right : Option (Grid 12) := box27658_10_gram174_rightRows.map Grid.ofRows
private theorem box27658_10_gram174_right_eq : splitChild? row27658Orientation.signs box27658_10_gram174_run0 0 0 0 7 (119053292481493) true = box27658_10_gram174_right := by decide +kernel

private def box27658_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram174_left.bind (run row27658Orientation.signs 32 0xb182b152813282b1b187b5a6b796b296b6a5b284b593b6839253653253418621b3214350954065ba86b96197b296b1849174925390538132847150715341b6219870827043509740b54095408130b296b284b184b0845074b283b0838173807392539053b6436472763261325371437182715271427140714270327021707310))).map Grid.toRows)
private def box27658_10_gram175_run0 : Option (Grid 12) := box27658_10_gram175_run0Rows.map Grid.ofRows
private theorem box27658_10_gram175_run0_eq : (box27658_10_gram174_left.bind (run row27658Orientation.signs 32 0xb182b152813282b1b187b5a6b796b296b6a5b284b593b6839253653253418621b3214350954065ba86b96197b296b1849174925390538132847150715341b6219870827043509740b54095408130b296b284b184b0845074b283b0838173807392539053b6436472763261325371437182715271427140714270327021707310)) = box27658_10_gram175_run0 := by decide +kernel

private def box27658_10_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram175_run0.bind (run row27658Orientation.signs 32 0xb182b152813282b1b187b5a6b796b296b6a5b284b593b6839253653253418621b3214350954065ba86b96197b296b1849174925390538132847150715341b621))).map Grid.toRows)
private def box27658_10_gram175_run32 : Option (Grid 12) := box27658_10_gram175_run32Rows.map Grid.ofRows
private theorem box27658_10_gram175_run32_eq : (box27658_10_gram175_run0.bind (run row27658Orientation.signs 32 0xb182b152813282b1b187b5a6b796b296b6a5b284b593b6839253653253418621b3214350954065ba86b96197b296b1849174925390538132847150715341b621)) = box27658_10_gram175_run32 := by decide +kernel

private theorem box27658_10_gram175_run : box27658_10_gram174_left.bind (run row27658Orientation.signs 64 0xb182b152813282b1b187b5a6b796b296b6a5b284b593b6839253653253418621b3214350954065ba86b96197b296b1849174925390538132847150715341b6219870827043509740b54095408130b296b284b184b0845074b283b0838173807392539053b6436472763261325371437182715271427140714270327021707310) = box27658_10_gram175_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0xb182b152813282b1b187b5a6b796b296b6a5b284b593b6839253653253418621b3214350954065ba86b96197b296b1849174925390538132847150715341b6219870827043509740b54095408130b296b284b184b0845074b283b0838173807392539053b6436472763261325371437182715271427140714270327021707310 box27658_10_gram175_run0_eq (box27658_10_gram175_run32_eq)

def box27658_10_gram175 : Tree 12 := .close 64 0xb182b152813282b1b187b5a6b796b296b6a5b284b593b6839253653253418621b3214350954065ba86b96197b296b1849174925390538132847150715341b6219870827043509740b54095408130b296b284b184b0845074b283b0838173807392539053b6436472763261325371437182715271427140714270327021707310
private theorem box27658_10_gram175_checked : box27658_10_gram175.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram174_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram175_run (by decide +kernel)

private def box27658_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram174_right.bind (run row27658Orientation.signs 29 0x98709740954090536132954090535341b2904270b7409540b384b08421745074b083617380739253905376324371807150714071427032707310))).map Grid.toRows)
private def box27658_10_gram176_run0 : Option (Grid 12) := box27658_10_gram176_run0Rows.map Grid.ofRows
private theorem box27658_10_gram176_run0_eq : (box27658_10_gram174_right.bind (run row27658Orientation.signs 29 0x98709740954090536132954090535341b2904270b7409540b384b08421745074b083617380739253905376324371807150714071427032707310)) = box27658_10_gram176_run0 := by decide +kernel

private theorem box27658_10_gram176_run : box27658_10_gram174_right.bind (run row27658Orientation.signs 29 0x98709740954090536132954090535341b2904270b7409540b384b08421745074b083617380739253905376324371807150714071427032707310) = box27658_10_gram176_run0 :=
  box27658_10_gram176_run0_eq

private def box27658_10_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram176_run0 0 0 1 7 (-72483292024338) false).map Grid.toRows)
private def box27658_10_gram176_left : Option (Grid 12) := box27658_10_gram176_leftRows.map Grid.ofRows
private theorem box27658_10_gram176_left_eq : splitChild? row27658Orientation.signs box27658_10_gram176_run0 0 0 1 7 (-72483292024338) false = box27658_10_gram176_left := by decide +kernel

private def box27658_10_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram176_run0 0 0 1 7 (-72483292024338) true).map Grid.toRows)
private def box27658_10_gram176_right : Option (Grid 12) := box27658_10_gram176_rightRows.map Grid.ofRows
private theorem box27658_10_gram176_right_eq : splitChild? row27658Orientation.signs box27658_10_gram176_run0 0 0 1 7 (-72483292024338) true = box27658_10_gram176_right := by decide +kernel

private def box27658_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram176_left.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a561759265b593b621b321954065ba6197b296b695b284b593b193925390536532b781b28182715271534121709540b384b184917421745074905376328471547143715071407132707310))).map Grid.toRows)
private def box27658_10_gram177_run0 : Option (Grid 12) := box27658_10_gram177_run0Rows.map Grid.ofRows
private theorem box27658_10_gram177_run0_eq : (box27658_10_gram176_left.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a561759265b593b621b321954065ba6197b296b695b284b593b193925390536532b781b28182715271534121709540b384b184917421745074905376328471547143715071407132707310)) = box27658_10_gram177_run0 := by decide +kernel

private def box27658_10_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram177_run0.bind (run row27658Orientation.signs 9 0x21b8b296b176b6a561759265b593b621b321))).map Grid.toRows)
private def box27658_10_gram177_run32 : Option (Grid 12) := box27658_10_gram177_run32Rows.map Grid.ofRows
private theorem box27658_10_gram177_run32_eq : (box27658_10_gram177_run0.bind (run row27658Orientation.signs 9 0x21b8b296b176b6a561759265b593b621b321)) = box27658_10_gram177_run32 := by decide +kernel

private theorem box27658_10_gram177_run : box27658_10_gram176_left.bind (run row27658Orientation.signs 41 0x21b8b296b176b6a561759265b593b621b321954065ba6197b296b695b284b593b193925390536532b781b28182715271534121709540b384b184917421745074905376328471547143715071407132707310) = box27658_10_gram177_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x21b8b296b176b6a561759265b593b621b321954065ba6197b296b695b284b593b193925390536532b781b28182715271534121709540b384b184917421745074905376328471547143715071407132707310 box27658_10_gram177_run0_eq (box27658_10_gram177_run32_eq)

def box27658_10_gram177 : Tree 12 := .close 41 0x21b8b296b176b6a561759265b593b621b321954065ba6197b296b695b284b593b193925390536532b781b28182715271534121709540b384b184917421745074905376328471547143715071407132707310
private theorem box27658_10_gram177_checked : box27658_10_gram177.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram176_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram177_run (by decide +kernel)

private def box27658_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram176_right.bind (run row27658Orientation.signs 32 0x52b8b5a6b296b6a5b684b593b6839253653285718471647182715341b321954065ba86b96197b2969875b18491745074b593b673867381739253905376326132b781b2818671857184715471537143718271527150714071327021707310))).map Grid.toRows)
private def box27658_10_gram178_run0 : Option (Grid 12) := box27658_10_gram178_run0Rows.map Grid.ofRows
private theorem box27658_10_gram178_run0_eq : (box27658_10_gram176_right.bind (run row27658Orientation.signs 32 0x52b8b5a6b296b6a5b684b593b6839253653285718471647182715341b321954065ba86b96197b2969875b18491745074b593b673867381739253905376326132b781b2818671857184715471537143718271527150714071327021707310)) = box27658_10_gram178_run0 := by decide +kernel

private def box27658_10_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram178_run0.bind (run row27658Orientation.signs 15 0x52b8b5a6b296b6a5b684b593b6839253653285718471647182715341b321))).map Grid.toRows)
private def box27658_10_gram178_run32 : Option (Grid 12) := box27658_10_gram178_run32Rows.map Grid.ofRows
private theorem box27658_10_gram178_run32_eq : (box27658_10_gram178_run0.bind (run row27658Orientation.signs 15 0x52b8b5a6b296b6a5b684b593b6839253653285718471647182715341b321)) = box27658_10_gram178_run32 := by decide +kernel

private theorem box27658_10_gram178_run : box27658_10_gram176_right.bind (run row27658Orientation.signs 47 0x52b8b5a6b296b6a5b684b593b6839253653285718471647182715341b321954065ba86b96197b2969875b18491745074b593b673867381739253905376326132b781b2818671857184715471537143718271527150714071327021707310) = box27658_10_gram178_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0x52b8b5a6b296b6a5b684b593b6839253653285718471647182715341b321954065ba86b96197b2969875b18491745074b593b673867381739253905376326132b781b2818671857184715471537143718271527150714071327021707310 box27658_10_gram178_run0_eq (box27658_10_gram178_run32_eq)

def box27658_10_gram178 : Tree 12 := .close 47 0x52b8b5a6b296b6a5b684b593b6839253653285718471647182715341b321954065ba86b96197b2969875b18491745074b593b673867381739253905376326132b781b2818671857184715471537143718271527150714071327021707310
private theorem box27658_10_gram178_checked : box27658_10_gram178.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram176_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram178_run (by decide +kernel)

def box27658_10_gram176 : Tree 12 := .split 29 0x98709740954090536132954090535341b2904270b7409540b384b08421745074b083617380739253905376324371807150714071427032707310 1 7 (-72483292024338) box27658_10_gram177 box27658_10_gram178
private theorem box27658_10_gram176_checked : box27658_10_gram176.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram174_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram176_run box27658_10_gram176_left_eq box27658_10_gram176_right_eq box27658_10_gram177_checked box27658_10_gram178_checked

def box27658_10_gram174 : Tree 12 := .split 25 0x9540b184b193905386729540b384917421744270974042539053407153414031435095407632847154714371507132707310 0 7 (119053292481493) box27658_10_gram175 box27658_10_gram176
private theorem box27658_10_gram174_checked : box27658_10_gram174.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram164_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram174_run box27658_10_gram174_left_eq box27658_10_gram174_right_eq box27658_10_gram175_checked box27658_10_gram176_checked

def box27658_10_gram164 : Tree 12 := .split 0 0x0 1 7 (-75281133145543) box27658_10_gram165 box27658_10_gram174
private theorem box27658_10_gram164_checked : box27658_10_gram164.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram163_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram164_run box27658_10_gram164_left_eq box27658_10_gram164_right_eq box27658_10_gram165_checked box27658_10_gram174_checked

private def box27658_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram163_right.bind (run row27658Orientation.signs 11 0x95409053534140318672763243718071507132707310))).map Grid.toRows)
private def box27658_10_gram179_run0 : Option (Grid 12) := box27658_10_gram179_run0Rows.map Grid.ofRows
private theorem box27658_10_gram179_run0_eq : (box27658_10_gram163_right.bind (run row27658Orientation.signs 11 0x95409053534140318672763243718071507132707310)) = box27658_10_gram179_run0 := by decide +kernel

private theorem box27658_10_gram179_run : box27658_10_gram163_right.bind (run row27658Orientation.signs 11 0x95409053534140318672763243718071507132707310) = box27658_10_gram179_run0 :=
  box27658_10_gram179_run0_eq

private def box27658_10_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram179_run0 0 0 1 7 (-75281133145543) false).map Grid.toRows)
private def box27658_10_gram179_left : Option (Grid 12) := box27658_10_gram179_leftRows.map Grid.ofRows
private theorem box27658_10_gram179_left_eq : splitChild? row27658Orientation.signs box27658_10_gram179_run0 0 0 1 7 (-75281133145543) false = box27658_10_gram179_left := by decide +kernel

private def box27658_10_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram179_run0 0 0 1 7 (-75281133145543) true).map Grid.toRows)
private def box27658_10_gram179_right : Option (Grid 12) := box27658_10_gram179_rightRows.map Grid.ofRows
private theorem box27658_10_gram179_right_eq : splitChild? row27658Orientation.signs box27658_10_gram179_run0 0 0 1 7 (-75281133145543) true = box27658_10_gram179_right := by decide +kernel

private def box27658_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram179_left.bind (run row27658Orientation.signs 32 0xb176b6a56175b593b19376539562b352b7819540914065bab5a6b176b6a5b2a5b6956175a2659174925390536532b781b790b590b2909740954065bab695b084b593b193b083657352739053534140319540b384617392539053914376325471537143718071507132707310))).map Grid.toRows)
private def box27658_10_gram180_run0 : Option (Grid 12) := box27658_10_gram180_run0Rows.map Grid.ofRows
private theorem box27658_10_gram180_run0_eq : (box27658_10_gram179_left.bind (run row27658Orientation.signs 32 0xb176b6a56175b593b19376539562b352b7819540914065bab5a6b176b6a5b2a5b6956175a2659174925390536532b781b790b590b2909740954065bab695b084b593b193b083657352739053534140319540b384617392539053914376325471537143718071507132707310)) = box27658_10_gram180_run0 := by decide +kernel

private def box27658_10_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram180_run0.bind (run row27658Orientation.signs 22 0xb176b6a56175b593b19376539562b352b7819540914065bab5a6b176b6a5b2a5b6956175a265917492539053))).map Grid.toRows)
private def box27658_10_gram180_run32 : Option (Grid 12) := box27658_10_gram180_run32Rows.map Grid.ofRows
private theorem box27658_10_gram180_run32_eq : (box27658_10_gram180_run0.bind (run row27658Orientation.signs 22 0xb176b6a56175b593b19376539562b352b7819540914065bab5a6b176b6a5b2a5b6956175a265917492539053)) = box27658_10_gram180_run32 := by decide +kernel

private theorem box27658_10_gram180_run : box27658_10_gram179_left.bind (run row27658Orientation.signs 54 0xb176b6a56175b593b19376539562b352b7819540914065bab5a6b176b6a5b2a5b6956175a2659174925390536532b781b790b590b2909740954065bab695b084b593b193b083657352739053534140319540b384617392539053914376325471537143718071507132707310) = box27658_10_gram180_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0xb176b6a56175b593b19376539562b352b7819540914065bab5a6b176b6a5b2a5b6956175a2659174925390536532b781b790b590b2909740954065bab695b084b593b193b083657352739053534140319540b384617392539053914376325471537143718071507132707310 box27658_10_gram180_run0_eq (box27658_10_gram180_run32_eq)

def box27658_10_gram180 : Tree 12 := .close 54 0xb176b6a56175b593b19376539562b352b7819540914065bab5a6b176b6a5b2a5b6956175a2659174925390536532b781b790b590b2909740954065bab695b084b593b193b083657352739053534140319540b384617392539053914376325471537143718071507132707310
private theorem box27658_10_gram180_checked : box27658_10_gram180.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram179_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram180_run (by decide +kernel)

private def box27658_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram179_right.bind (run row27658Orientation.signs 20 0xb1939053b5909174974095409140b0839053534140319540b384b184b08490538471547143715071))).map Grid.toRows)
private def box27658_10_gram181_run0 : Option (Grid 12) := box27658_10_gram181_run0Rows.map Grid.ofRows
private theorem box27658_10_gram181_run0_eq : (box27658_10_gram179_right.bind (run row27658Orientation.signs 20 0xb1939053b5909174974095409140b0839053534140319540b384b184b08490538471547143715071)) = box27658_10_gram181_run0 := by decide +kernel

private theorem box27658_10_gram181_run : box27658_10_gram179_right.bind (run row27658Orientation.signs 20 0xb1939053b5909174974095409140b0839053534140319540b384b184b08490538471547143715071) = box27658_10_gram181_run0 :=
  box27658_10_gram181_run0_eq

private def box27658_10_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram181_run0 0 0 0 7 (130112972798035) false).map Grid.toRows)
private def box27658_10_gram181_left : Option (Grid 12) := box27658_10_gram181_leftRows.map Grid.ofRows
private theorem box27658_10_gram181_left_eq : splitChild? row27658Orientation.signs box27658_10_gram181_run0 0 0 0 7 (130112972798035) false = box27658_10_gram181_left := by decide +kernel

private def box27658_10_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram181_run0 0 0 0 7 (130112972798035) true).map Grid.toRows)
private def box27658_10_gram181_right : Option (Grid 12) := box27658_10_gram181_rightRows.map Grid.ofRows
private theorem box27658_10_gram181_right_eq : splitChild? row27658Orientation.signs box27658_10_gram181_run0 0 0 0 7 (130112972798035) true = box27658_10_gram181_right := by decide +kernel

private def box27658_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram181_left.bind (run row27658Orientation.signs 9 0x53414031b384b7814371b790327097407310))).map Grid.toRows)
private def box27658_10_gram182_run0 : Option (Grid 12) := box27658_10_gram182_run0Rows.map Grid.ofRows
private theorem box27658_10_gram182_run0_eq : (box27658_10_gram181_left.bind (run row27658Orientation.signs 9 0x53414031b384b7814371b790327097407310)) = box27658_10_gram182_run0 := by decide +kernel

private theorem box27658_10_gram182_run : box27658_10_gram181_left.bind (run row27658Orientation.signs 9 0x53414031b384b7814371b790327097407310) = box27658_10_gram182_run0 :=
  box27658_10_gram182_run0_eq

private def box27658_10_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram182_run0 0 0 1 7 (-72483292024338) false).map Grid.toRows)
private def box27658_10_gram182_left : Option (Grid 12) := box27658_10_gram182_leftRows.map Grid.ofRows
private theorem box27658_10_gram182_left_eq : splitChild? row27658Orientation.signs box27658_10_gram182_run0 0 0 1 7 (-72483292024338) false = box27658_10_gram182_left := by decide +kernel

private def box27658_10_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram182_run0 0 0 1 7 (-72483292024338) true).map Grid.toRows)
private def box27658_10_gram182_right : Option (Grid 12) := box27658_10_gram182_rightRows.map Grid.ofRows
private theorem box27658_10_gram182_right_eq : splitChild? row27658Orientation.signs box27658_10_gram182_run0 0 0 1 7 (-72483292024338) true = box27658_10_gram182_right := by decide +kernel

private def box27658_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram182_left.bind (run row27658Orientation.signs 32 0xb6818671765165ba61b881b6b5a6b176b6a5b69586756175b593b19365329540914065ba86b9b6a5b6959174b5935273985390536532b78186715341403198409740954065bab384b184b6735273617390537632857184715471437180715071407132707310))).map Grid.toRows)
private def box27658_10_gram183_run0 : Option (Grid 12) := box27658_10_gram183_run0Rows.map Grid.ofRows
private theorem box27658_10_gram183_run0_eq : (box27658_10_gram182_left.bind (run row27658Orientation.signs 32 0xb6818671765165ba61b881b6b5a6b176b6a5b69586756175b593b19365329540914065ba86b9b6a5b6959174b5935273985390536532b78186715341403198409740954065bab384b184b6735273617390537632857184715471437180715071407132707310)) = box27658_10_gram183_run0 := by decide +kernel

private def box27658_10_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram183_run0.bind (run row27658Orientation.signs 19 0xb6818671765165ba61b881b6b5a6b176b6a5b69586756175b593b19365329540914065ba86b9))).map Grid.toRows)
private def box27658_10_gram183_run32 : Option (Grid 12) := box27658_10_gram183_run32Rows.map Grid.ofRows
private theorem box27658_10_gram183_run32_eq : (box27658_10_gram183_run0.bind (run row27658Orientation.signs 19 0xb6818671765165ba61b881b6b5a6b176b6a5b69586756175b593b19365329540914065ba86b9)) = box27658_10_gram183_run32 := by decide +kernel

private theorem box27658_10_gram183_run : box27658_10_gram182_left.bind (run row27658Orientation.signs 51 0xb6818671765165ba61b881b6b5a6b176b6a5b69586756175b593b19365329540914065ba86b9b6a5b6959174b5935273985390536532b78186715341403198409740954065bab384b184b6735273617390537632857184715471437180715071407132707310) = box27658_10_gram183_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0xb6818671765165ba61b881b6b5a6b176b6a5b69586756175b593b19365329540914065ba86b9b6a5b6959174b5935273985390536532b78186715341403198409740954065bab384b184b6735273617390537632857184715471437180715071407132707310 box27658_10_gram183_run0_eq (box27658_10_gram183_run32_eq)

def box27658_10_gram183 : Tree 12 := .close 51 0xb6818671765165ba61b881b6b5a6b176b6a5b69586756175b593b19365329540914065ba86b9b6a5b6959174b5935273985390536532b78186715341403198409740954065bab384b184b6735273617390537632857184715471437180715071407132707310
private theorem box27658_10_gram183_checked : box27658_10_gram183.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram182_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram183_run (by decide +kernel)

private def box27658_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram182_right.bind (run row27658Orientation.signs 14 0x65bab695b593954090536532534140319540b3848571547143715071))).map Grid.toRows)
private def box27658_10_gram184_run0 : Option (Grid 12) := box27658_10_gram184_run0Rows.map Grid.ofRows
private theorem box27658_10_gram184_run0_eq : (box27658_10_gram182_right.bind (run row27658Orientation.signs 14 0x65bab695b593954090536532534140319540b3848571547143715071)) = box27658_10_gram184_run0 := by decide +kernel

private theorem box27658_10_gram184_run : box27658_10_gram182_right.bind (run row27658Orientation.signs 14 0x65bab695b593954090536532534140319540b3848571547143715071) = box27658_10_gram184_run0 :=
  box27658_10_gram184_run0_eq

private def box27658_10_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram184_run0 0 0 0 7 (127348052718899) false).map Grid.toRows)
private def box27658_10_gram184_left : Option (Grid 12) := box27658_10_gram184_leftRows.map Grid.ofRows
private theorem box27658_10_gram184_left_eq : splitChild? row27658Orientation.signs box27658_10_gram184_run0 0 0 0 7 (127348052718899) false = box27658_10_gram184_left := by decide +kernel

private def box27658_10_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram184_run0 0 0 0 7 (127348052718899) true).map Grid.toRows)
private def box27658_10_gram184_right : Option (Grid 12) := box27658_10_gram184_rightRows.map Grid.ofRows
private theorem box27658_10_gram184_right_eq : splitChild? row27658Orientation.signs box27658_10_gram184_run0 0 0 0 7 (127348052718899) true = box27658_10_gram184_right := by decide +kernel

private def box27658_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram184_left.bind (run row27658Orientation.signs 23 0xb1626152b132b28182715271217065bab296b176b6a56175b593b673657381736173217392537632537132707310))).map Grid.toRows)
private def box27658_10_gram185_run0 : Option (Grid 12) := box27658_10_gram185_run0Rows.map Grid.ofRows
private theorem box27658_10_gram185_run0_eq : (box27658_10_gram184_left.bind (run row27658Orientation.signs 23 0xb1626152b132b28182715271217065bab296b176b6a56175b593b673657381736173217392537632537132707310)) = box27658_10_gram185_run0 := by decide +kernel

private theorem box27658_10_gram185_run : box27658_10_gram184_left.bind (run row27658Orientation.signs 23 0xb1626152b132b28182715271217065bab296b176b6a56175b593b673657381736173217392537632537132707310) = box27658_10_gram185_run0 :=
  box27658_10_gram185_run0_eq

def box27658_10_gram185 : Tree 12 := .close 23 0xb1626152b132b28182715271217065bab296b176b6a56175b593b673657381736173217392537632537132707310
private theorem box27658_10_gram185_checked : box27658_10_gram185.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram184_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram185_run (by decide +kernel)

private def box27658_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram184_right.bind (run row27658Orientation.signs 28 0x65ba65b8b5a6b6a5b593b683653286715341954065ba86b9b6a5b69598756175b38465735273617376324371507140719870327097407310))).map Grid.toRows)
private def box27658_10_gram186_run0 : Option (Grid 12) := box27658_10_gram186_run0Rows.map Grid.ofRows
private theorem box27658_10_gram186_run0_eq : (box27658_10_gram184_right.bind (run row27658Orientation.signs 28 0x65ba65b8b5a6b6a5b593b683653286715341954065ba86b9b6a5b69598756175b38465735273617376324371507140719870327097407310)) = box27658_10_gram186_run0 := by decide +kernel

private theorem box27658_10_gram186_run : box27658_10_gram184_right.bind (run row27658Orientation.signs 28 0x65ba65b8b5a6b6a5b593b683653286715341954065ba86b9b6a5b69598756175b38465735273617376324371507140719870327097407310) = box27658_10_gram186_run0 :=
  box27658_10_gram186_run0_eq

def box27658_10_gram186 : Tree 12 := .close 28 0x65ba65b8b5a6b6a5b593b683653286715341954065ba86b9b6a5b69598756175b38465735273617376324371507140719870327097407310
private theorem box27658_10_gram186_checked : box27658_10_gram186.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram184_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram186_run (by decide +kernel)

def box27658_10_gram184 : Tree 12 := .split 14 0x65bab695b593954090536532534140319540b3848571547143715071 0 7 (127348052718899) box27658_10_gram185 box27658_10_gram186
private theorem box27658_10_gram184_checked : box27658_10_gram184.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram182_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram184_run box27658_10_gram184_left_eq box27658_10_gram184_right_eq box27658_10_gram185_checked box27658_10_gram186_checked

def box27658_10_gram182 : Tree 12 := .split 9 0x53414031b384b7814371b790327097407310 1 7 (-72483292024338) box27658_10_gram183 box27658_10_gram184
private theorem box27658_10_gram182_checked : box27658_10_gram182.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram181_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram182_run box27658_10_gram182_left_eq box27658_10_gram182_right_eq box27658_10_gram183_checked box27658_10_gram184_checked

private def box27658_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram181_right.bind (run row27658Orientation.signs 32 0xb562b6526532b281b590954065ba63b9b5a6b376b176b6a5b2a5b6956175a265b593b193b08352739053653253414031b59082709540914065bab296b384b0849174b673527361738073925390537632b781437182715071407132702170b74097407310))).map Grid.toRows)
private def box27658_10_gram187_run0 : Option (Grid 12) := box27658_10_gram187_run0Rows.map Grid.ofRows
private theorem box27658_10_gram187_run0_eq : (box27658_10_gram181_right.bind (run row27658Orientation.signs 32 0xb562b6526532b281b590954065ba63b9b5a6b376b176b6a5b2a5b6956175a265b593b193b08352739053653253414031b59082709540914065bab296b384b0849174b673527361738073925390537632b781437182715071407132702170b74097407310)) = box27658_10_gram187_run0 := by decide +kernel

private def box27658_10_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram187_run0.bind (run row27658Orientation.signs 18 0xb562b6526532b281b590954065ba63b9b5a6b376b176b6a5b2a5b6956175a265b593b193))).map Grid.toRows)
private def box27658_10_gram187_run32 : Option (Grid 12) := box27658_10_gram187_run32Rows.map Grid.ofRows
private theorem box27658_10_gram187_run32_eq : (box27658_10_gram187_run0.bind (run row27658Orientation.signs 18 0xb562b6526532b281b590954065ba63b9b5a6b376b176b6a5b2a5b6956175a265b593b193)) = box27658_10_gram187_run32 := by decide +kernel

private theorem box27658_10_gram187_run : box27658_10_gram181_right.bind (run row27658Orientation.signs 50 0xb562b6526532b281b590954065ba63b9b5a6b376b176b6a5b2a5b6956175a265b593b193b08352739053653253414031b59082709540914065bab296b384b0849174b673527361738073925390537632b781437182715071407132702170b74097407310) = box27658_10_gram187_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0xb562b6526532b281b590954065ba63b9b5a6b376b176b6a5b2a5b6956175a265b593b193b08352739053653253414031b59082709540914065bab296b384b0849174b673527361738073925390537632b781437182715071407132702170b74097407310 box27658_10_gram187_run0_eq (box27658_10_gram187_run32_eq)

def box27658_10_gram187 : Tree 12 := .close 50 0xb562b6526532b281b590954065ba63b9b5a6b376b176b6a5b2a5b6956175a265b593b193b08352739053653253414031b59082709540914065bab296b384b0849174b673527361738073925390537632b781437182715071407132702170b74097407310
private theorem box27658_10_gram187_checked : box27658_10_gram187.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram181_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram187_run (by decide +kernel)

def box27658_10_gram181 : Tree 12 := .split 20 0xb1939053b5909174974095409140b0839053534140319540b384b184b08490538471547143715071 0 7 (130112972798035) box27658_10_gram182 box27658_10_gram187
private theorem box27658_10_gram181_checked : box27658_10_gram181.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram179_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram181_run box27658_10_gram181_left_eq box27658_10_gram181_right_eq box27658_10_gram182_checked box27658_10_gram187_checked

def box27658_10_gram179 : Tree 12 := .split 11 0x95409053534140318672763243718071507132707310 1 7 (-75281133145543) box27658_10_gram180 box27658_10_gram181
private theorem box27658_10_gram179_checked : box27658_10_gram179.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram163_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram179_run box27658_10_gram179_left_eq box27658_10_gram179_right_eq box27658_10_gram180_checked box27658_10_gram181_checked

def box27658_10_gram163 : Tree 12 := .split 9 0x975376535341403143509540547143715071 0 7 (124583132639764) box27658_10_gram164 box27658_10_gram179
theorem box27658_10_gram163_checked : box27658_10_gram163.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram153_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram163_run box27658_10_gram163_left_eq box27658_10_gram163_right_eq box27658_10_gram164_checked box27658_10_gram179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
