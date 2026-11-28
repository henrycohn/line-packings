module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.Bounds

/-! # Gram checks for row 27136 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram29_left.bind (run row27136Orientation.signs 7 0x904393bab0a3a094b9a3a9749374))).map Grid.toRows)
private def box27136_6_gram30_run0 : Option (Grid 12) := box27136_6_gram30_run0Rows.map Grid.ofRows
private theorem box27136_6_gram30_run0_eq : (box27136_6_gram29_left.bind (run row27136Orientation.signs 7 0x904393bab0a3a094b9a3a9749374)) = box27136_6_gram30_run0 := by decide +kernel

private theorem box27136_6_gram30_run : box27136_6_gram29_left.bind (run row27136Orientation.signs 7 0x904393bab0a3a094b9a3a9749374) = box27136_6_gram30_run0 :=
  box27136_6_gram30_run0_eq

private def box27136_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram30_run0 0 0 3 7 (138179019285479) false).map Grid.toRows)
private def box27136_6_gram30_left : Option (Grid 12) := box27136_6_gram30_leftRows.map Grid.ofRows
private theorem box27136_6_gram30_left_eq : splitChild? row27136Orientation.signs box27136_6_gram30_run0 0 0 3 7 (138179019285479) false = box27136_6_gram30_left := by decide +kernel

private def box27136_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram30_run0 0 0 3 7 (138179019285479) true).map Grid.toRows)
private def box27136_6_gram30_right : Option (Grid 12) := box27136_6_gram30_rightRows.map Grid.ofRows
private theorem box27136_6_gram30_right_eq : splitChild? row27136Orientation.signs box27136_6_gram30_run0 0 0 3 7 (138179019285479) true = box27136_6_gram30_right := by decide +kernel

private def box27136_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram30_left.bind (run row27136Orientation.signs 3 0x804384738273))).map Grid.toRows)
private def box27136_6_gram31_run0 : Option (Grid 12) := box27136_6_gram31_run0Rows.map Grid.ofRows
private theorem box27136_6_gram31_run0_eq : (box27136_6_gram30_left.bind (run row27136Orientation.signs 3 0x804384738273)) = box27136_6_gram31_run0 := by decide +kernel

private theorem box27136_6_gram31_run : box27136_6_gram30_left.bind (run row27136Orientation.signs 3 0x804384738273) = box27136_6_gram31_run0 :=
  box27136_6_gram31_run0_eq

private def box27136_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram31_run0 0 0 4 7 (-54608497112158) false).map Grid.toRows)
private def box27136_6_gram31_left : Option (Grid 12) := box27136_6_gram31_leftRows.map Grid.ofRows
private theorem box27136_6_gram31_left_eq : splitChild? row27136Orientation.signs box27136_6_gram31_run0 0 0 4 7 (-54608497112158) false = box27136_6_gram31_left := by decide +kernel

private def box27136_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram31_run0 0 0 4 7 (-54608497112158) true).map Grid.toRows)
private def box27136_6_gram31_right : Option (Grid 12) := box27136_6_gram31_rightRows.map Grid.ofRows
private theorem box27136_6_gram31_right_eq : splitChild? row27136Orientation.signs box27136_6_gram31_run0 0 0 4 7 (-54608497112158) true = box27136_6_gram31_right := by decide +kernel

private def box27136_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram31_left.bind (run row27136Orientation.signs 9 0xb9a3a041a174704193ba71a4a1947194a974))).map Grid.toRows)
private def box27136_6_gram32_run0 : Option (Grid 12) := box27136_6_gram32_run0Rows.map Grid.ofRows
private theorem box27136_6_gram32_run0_eq : (box27136_6_gram31_left.bind (run row27136Orientation.signs 9 0xb9a3a041a174704193ba71a4a1947194a974)) = box27136_6_gram32_run0 := by decide +kernel

private theorem box27136_6_gram32_run : box27136_6_gram31_left.bind (run row27136Orientation.signs 9 0xb9a3a041a174704193ba71a4a1947194a974) = box27136_6_gram32_run0 :=
  box27136_6_gram32_run0_eq

private def box27136_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram32_run0 0 0 3 7 (126813200085218) false).map Grid.toRows)
private def box27136_6_gram32_left : Option (Grid 12) := box27136_6_gram32_leftRows.map Grid.ofRows
private theorem box27136_6_gram32_left_eq : splitChild? row27136Orientation.signs box27136_6_gram32_run0 0 0 3 7 (126813200085218) false = box27136_6_gram32_left := by decide +kernel

private def box27136_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram32_run0 0 0 3 7 (126813200085218) true).map Grid.toRows)
private def box27136_6_gram32_right : Option (Grid 12) := box27136_6_gram32_rightRows.map Grid.ofRows
private theorem box27136_6_gram32_right_eq : splitChild? row27136Orientation.signs box27136_6_gram32_run0 0 0 3 7 (126813200085218) true = box27136_6_gram32_right := by decide +kernel

private def box27136_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram32_left.bind (run row27136Orientation.signs 20 0xb962b9819281b2718271b7a021808270b0a9b198b1a570a4a1749174a07490748173807371437043))).map Grid.toRows)
private def box27136_6_gram33_run0 : Option (Grid 12) := box27136_6_gram33_run0Rows.map Grid.ofRows
private theorem box27136_6_gram33_run0_eq : (box27136_6_gram32_left.bind (run row27136Orientation.signs 20 0xb962b9819281b2718271b7a021808270b0a9b198b1a570a4a1749174a07490748173807371437043)) = box27136_6_gram33_run0 := by decide +kernel

private theorem box27136_6_gram33_run : box27136_6_gram32_left.bind (run row27136Orientation.signs 20 0xb962b9819281b2718271b7a021808270b0a9b198b1a570a4a1749174a07490748173807371437043) = box27136_6_gram33_run0 :=
  box27136_6_gram33_run0_eq

def box27136_6_gram33 : Tree 12 := .close 20 0xb962b9819281b2718271b7a021808270b0a9b198b1a570a4a1749174a07490748173807371437043
private theorem box27136_6_gram33_checked : box27136_6_gram33.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram33_run (by decide +kernel)

private def box27136_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram32_right.bind (run row27136Orientation.signs 13 0xa2b33210b2969271218080438271218071408473827380737043))).map Grid.toRows)
private def box27136_6_gram34_run0 : Option (Grid 12) := box27136_6_gram34_run0Rows.map Grid.ofRows
private theorem box27136_6_gram34_run0_eq : (box27136_6_gram32_right.bind (run row27136Orientation.signs 13 0xa2b33210b2969271218080438271218071408473827380737043)) = box27136_6_gram34_run0 := by decide +kernel

private theorem box27136_6_gram34_run : box27136_6_gram32_right.bind (run row27136Orientation.signs 13 0xa2b33210b2969271218080438271218071408473827380737043) = box27136_6_gram34_run0 :=
  box27136_6_gram34_run0_eq

private def box27136_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram34_run0 0 0 4 7 (-60365895283188) false).map Grid.toRows)
private def box27136_6_gram34_left : Option (Grid 12) := box27136_6_gram34_leftRows.map Grid.ofRows
private theorem box27136_6_gram34_left_eq : splitChild? row27136Orientation.signs box27136_6_gram34_run0 0 0 4 7 (-60365895283188) false = box27136_6_gram34_left := by decide +kernel

private def box27136_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram34_run0 0 0 4 7 (-60365895283188) true).map Grid.toRows)
private def box27136_6_gram34_right : Option (Grid 12) := box27136_6_gram34_rightRows.map Grid.ofRows
private theorem box27136_6_gram34_right_eq : splitChild? row27136Orientation.signs box27136_6_gram34_run0 0 0 4 7 (-60365895283188) true = box27136_6_gram34_right := by decide +kernel

private def box27136_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram34_left.bind (run row27136Orientation.signs 32 0xb96292bab2a992a7b2969276a274a2b3769242312190324032ba92a742a7b2969276a974a2b3b9a376929781927190412190321092a7b2969276a9749174b9a37692978192712190714092a771a4a9749374917490747043))).map Grid.toRows)
private def box27136_6_gram35_run0 : Option (Grid 12) := box27136_6_gram35_run0Rows.map Grid.ofRows
private theorem box27136_6_gram35_run0_eq : (box27136_6_gram34_left.bind (run row27136Orientation.signs 32 0xb96292bab2a992a7b2969276a274a2b3769242312190324032ba92a742a7b2969276a974a2b3b9a376929781927190412190321092a7b2969276a9749174b9a37692978192712190714092a771a4a9749374917490747043)) = box27136_6_gram35_run0 := by decide +kernel

private def box27136_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram35_run0.bind (run row27136Orientation.signs 12 0xb96292bab2a992a7b2969276a274a2b37692423121903240))).map Grid.toRows)
private def box27136_6_gram35_run32 : Option (Grid 12) := box27136_6_gram35_run32Rows.map Grid.ofRows
private theorem box27136_6_gram35_run32_eq : (box27136_6_gram35_run0.bind (run row27136Orientation.signs 12 0xb96292bab2a992a7b2969276a274a2b37692423121903240)) = box27136_6_gram35_run32 := by decide +kernel

private theorem box27136_6_gram35_run : box27136_6_gram34_left.bind (run row27136Orientation.signs 44 0xb96292bab2a992a7b2969276a274a2b3769242312190324032ba92a742a7b2969276a974a2b3b9a376929781927190412190321092a7b2969276a9749174b9a37692978192712190714092a771a4a9749374917490747043) = box27136_6_gram35_run32 :=
  run_from_eq row27136Orientation.signs 32 12 0xb96292bab2a992a7b2969276a274a2b3769242312190324032ba92a742a7b2969276a974a2b3b9a376929781927190412190321092a7b2969276a9749174b9a37692978192712190714092a771a4a9749374917490747043 box27136_6_gram35_run0_eq (box27136_6_gram35_run32_eq)

def box27136_6_gram35 : Tree 12 := .close 44 0xb96292bab2a992a7b2969276a274a2b3769242312190324032ba92a742a7b2969276a974a2b3b9a376929781927190412190321092a7b2969276a9749174b9a37692978192712190714092a771a4a9749374917490747043
private theorem box27136_6_gram35_checked : box27136_6_gram35.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram35_run (by decide +kernel)

private def box27136_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram34_right.bind (run row27136Orientation.signs 15 0xb2a9a297b2969276a9747692978192818271218071a48173807371437043))).map Grid.toRows)
private def box27136_6_gram36_run0 : Option (Grid 12) := box27136_6_gram36_run0Rows.map Grid.ofRows
private theorem box27136_6_gram36_run0_eq : (box27136_6_gram34_right.bind (run row27136Orientation.signs 15 0xb2a9a297b2969276a9747692978192818271218071a48173807371437043)) = box27136_6_gram36_run0 := by decide +kernel

private theorem box27136_6_gram36_run : box27136_6_gram34_right.bind (run row27136Orientation.signs 15 0xb2a9a297b2969276a9747692978192818271218071a48173807371437043) = box27136_6_gram36_run0 :=
  box27136_6_gram36_run0_eq

def box27136_6_gram36 : Tree 12 := .close 15 0xb2a9a297b2969276a9747692978192818271218071a48173807371437043
private theorem box27136_6_gram36_checked : box27136_6_gram36.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box27136_6_gram36_run (by decide +kernel)

def box27136_6_gram34 : Tree 12 := .split 13 0xa2b33210b2969271218080438271218071408473827380737043 4 7 (-60365895283188) box27136_6_gram35 box27136_6_gram36
private theorem box27136_6_gram34_checked : box27136_6_gram34.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram34_run box27136_6_gram34_left_eq box27136_6_gram34_right_eq box27136_6_gram35_checked box27136_6_gram36_checked

def box27136_6_gram32 : Tree 12 := .split 9 0xb9a3a041a174704193ba71a4a1947194a974 3 7 (126813200085218) box27136_6_gram33 box27136_6_gram34
private theorem box27136_6_gram32_checked : box27136_6_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box27136_6_gram32_run box27136_6_gram32_left_eq box27136_6_gram32_right_eq box27136_6_gram33_checked box27136_6_gram34_checked

private def box27136_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram31_right.bind (run row27136Orientation.signs 32 0x924092ba42ba90bab2a9a9b8b49892a742a7429792b6b296a8b3a2b3b9a38493ba53b0439781927121803270a34093ba80bab0a9b498b398b29670a4a974a87493749174a0749074b9a38473ba53814371439043a07297818471927182717041a29021807140713093bab39871a4a194a094a9749374907480737043))).map Grid.toRows)
private def box27136_6_gram37_run0 : Option (Grid 12) := box27136_6_gram37_run0Rows.map Grid.ofRows
private theorem box27136_6_gram37_run0_eq : (box27136_6_gram31_right.bind (run row27136Orientation.signs 32 0x924092ba42ba90bab2a9a9b8b49892a742a7429792b6b296a8b3a2b3b9a38493ba53b0439781927121803270a34093ba80bab0a9b498b398b29670a4a974a87493749174a0749074b9a38473ba53814371439043a07297818471927182717041a29021807140713093bab39871a4a194a094a9749374907480737043)) = box27136_6_gram37_run0 := by decide +kernel

private def box27136_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram37_run0.bind (run row27136Orientation.signs 30 0x924092ba42ba90bab2a9a9b8b49892a742a7429792b6b296a8b3a2b3b9a38493ba53b0439781927121803270a34093ba80bab0a9b498b398b29670a4))).map Grid.toRows)
private def box27136_6_gram37_run32 : Option (Grid 12) := box27136_6_gram37_run32Rows.map Grid.ofRows
private theorem box27136_6_gram37_run32_eq : (box27136_6_gram37_run0.bind (run row27136Orientation.signs 30 0x924092ba42ba90bab2a9a9b8b49892a742a7429792b6b296a8b3a2b3b9a38493ba53b0439781927121803270a34093ba80bab0a9b498b398b29670a4)) = box27136_6_gram37_run32 := by decide +kernel

private theorem box27136_6_gram37_run : box27136_6_gram31_right.bind (run row27136Orientation.signs 62 0x924092ba42ba90bab2a9a9b8b49892a742a7429792b6b296a8b3a2b3b9a38493ba53b0439781927121803270a34093ba80bab0a9b498b398b29670a4a974a87493749174a0749074b9a38473ba53814371439043a07297818471927182717041a29021807140713093bab39871a4a194a094a9749374907480737043) = box27136_6_gram37_run32 :=
  run_from_eq row27136Orientation.signs 32 30 0x924092ba42ba90bab2a9a9b8b49892a742a7429792b6b296a8b3a2b3b9a38493ba53b0439781927121803270a34093ba80bab0a9b498b398b29670a4a974a87493749174a0749074b9a38473ba53814371439043a07297818471927182717041a29021807140713093bab39871a4a194a094a9749374907480737043 box27136_6_gram37_run0_eq (box27136_6_gram37_run32_eq)

def box27136_6_gram37 : Tree 12 := .close 62 0x924092ba42ba90bab2a9a9b8b49892a742a7429792b6b296a8b3a2b3b9a38493ba53b0439781927121803270a34093ba80bab0a9b498b398b29670a4a974a87493749174a0749074b9a38473ba53814371439043a07297818471927182717041a29021807140713093bab39871a4a194a094a9749374907480737043
private theorem box27136_6_gram37_checked : box27136_6_gram37.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box27136_6_gram37_run (by decide +kernel)

def box27136_6_gram31 : Tree 12 := .split 3 0x804384738273 4 7 (-54608497112158) box27136_6_gram32 box27136_6_gram37
private theorem box27136_6_gram31_checked : box27136_6_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box27136_6_gram31_run box27136_6_gram31_left_eq box27136_6_gram31_right_eq box27136_6_gram32_checked box27136_6_gram37_checked

private def box27136_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram30_right.bind (run row27136Orientation.signs 7 0x8043218071308473827380737043))).map Grid.toRows)
private def box27136_6_gram38_run0 : Option (Grid 12) := box27136_6_gram38_run0Rows.map Grid.ofRows
private theorem box27136_6_gram38_run0_eq : (box27136_6_gram30_right.bind (run row27136Orientation.signs 7 0x8043218071308473827380737043)) = box27136_6_gram38_run0 := by decide +kernel

private theorem box27136_6_gram38_run : box27136_6_gram30_right.bind (run row27136Orientation.signs 7 0x8043218071308473827380737043) = box27136_6_gram38_run0 :=
  box27136_6_gram38_run0_eq

private def box27136_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram38_run0 0 0 4 7 (-54608497112158) false).map Grid.toRows)
private def box27136_6_gram38_left : Option (Grid 12) := box27136_6_gram38_leftRows.map Grid.ofRows
private theorem box27136_6_gram38_left_eq : splitChild? row27136Orientation.signs box27136_6_gram38_run0 0 0 4 7 (-54608497112158) false = box27136_6_gram38_left := by decide +kernel

private def box27136_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram38_run0 0 0 4 7 (-54608497112158) true).map Grid.toRows)
private def box27136_6_gram38_right : Option (Grid 12) := box27136_6_gram38_rightRows.map Grid.ofRows
private theorem box27136_6_gram38_right_eq : splitChild? row27136Orientation.signs box27136_6_gram38_run0 0 0 4 7 (-54608497112158) true = box27136_6_gram38_right := by decide +kernel

private def box27136_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram38_left.bind (run row27136Orientation.signs 32 0x609464726072906276a992a742a7a6976497a6b3a2b360b27692632032ba63a9b0a960a992a7a697b29692766394a2b376926072927121906497b2969276a974a074b9a39043769297819271218032707140a094a974937491748273714370433210))).map Grid.toRows)
private def box27136_6_gram39_run0 : Option (Grid 12) := box27136_6_gram39_run0Rows.map Grid.ofRows
private theorem box27136_6_gram39_run0_eq : (box27136_6_gram38_left.bind (run row27136Orientation.signs 32 0x609464726072906276a992a742a7a6976497a6b3a2b360b27692632032ba63a9b0a960a992a7a697b29692766394a2b376926072927121906497b2969276a974a074b9a39043769297819271218032707140a094a974937491748273714370433210)) = box27136_6_gram39_run0 := by decide +kernel

private def box27136_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram39_run0.bind (run row27136Orientation.signs 17 0x609464726072906276a992a742a7a6976497a6b3a2b360b27692632032ba63a9b0a9))).map Grid.toRows)
private def box27136_6_gram39_run32 : Option (Grid 12) := box27136_6_gram39_run32Rows.map Grid.ofRows
private theorem box27136_6_gram39_run32_eq : (box27136_6_gram39_run0.bind (run row27136Orientation.signs 17 0x609464726072906276a992a742a7a6976497a6b3a2b360b27692632032ba63a9b0a9)) = box27136_6_gram39_run32 := by decide +kernel

private theorem box27136_6_gram39_run : box27136_6_gram38_left.bind (run row27136Orientation.signs 49 0x609464726072906276a992a742a7a6976497a6b3a2b360b27692632032ba63a9b0a960a992a7a697b29692766394a2b376926072927121906497b2969276a974a074b9a39043769297819271218032707140a094a974937491748273714370433210) = box27136_6_gram39_run32 :=
  run_from_eq row27136Orientation.signs 32 17 0x609464726072906276a992a742a7a6976497a6b3a2b360b27692632032ba63a9b0a960a992a7a697b29692766394a2b376926072927121906497b2969276a974a074b9a39043769297819271218032707140a094a974937491748273714370433210 box27136_6_gram39_run0_eq (box27136_6_gram39_run32_eq)

def box27136_6_gram39 : Tree 12 := .close 49 0x609464726072906276a992a742a7a6976497a6b3a2b360b27692632032ba63a9b0a960a992a7a697b29692766394a2b376926072927121906497b2969276a974a074b9a39043769297819271218032707140a094a974937491748273714370433210
private theorem box27136_6_gram39_checked : box27136_6_gram39.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram39_run (by decide +kernel)

private def box27136_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram38_right.bind (run row27136Orientation.signs 5 0xb9a3a194a97471403210))).map Grid.toRows)
private def box27136_6_gram40_run0 : Option (Grid 12) := box27136_6_gram40_run0Rows.map Grid.ofRows
private theorem box27136_6_gram40_run0_eq : (box27136_6_gram38_right.bind (run row27136Orientation.signs 5 0xb9a3a194a97471403210)) = box27136_6_gram40_run0 := by decide +kernel

private theorem box27136_6_gram40_run : box27136_6_gram38_right.bind (run row27136Orientation.signs 5 0xb9a3a194a97471403210) = box27136_6_gram40_run0 :=
  box27136_6_gram40_run0_eq

private def box27136_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram40_run0 0 0 3 7 (149544838485739) false).map Grid.toRows)
private def box27136_6_gram40_left : Option (Grid 12) := box27136_6_gram40_leftRows.map Grid.ofRows
private theorem box27136_6_gram40_left_eq : splitChild? row27136Orientation.signs box27136_6_gram40_run0 0 0 3 7 (149544838485739) false = box27136_6_gram40_left := by decide +kernel

private def box27136_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram40_run0 0 0 3 7 (149544838485739) true).map Grid.toRows)
private def box27136_6_gram40_right : Option (Grid 12) := box27136_6_gram40_rightRows.map Grid.ofRows
private theorem box27136_6_gram40_right_eq : splitChild? row27136Orientation.signs box27136_6_gram40_run0 0 0 3 7 (149544838485739) true = box27136_6_gram40_right := by decide +kernel

private def box27136_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram40_left.bind (run row27136Orientation.signs 15 0xa6723210a2b3827321803210b29680439271827121808473827380737143))).map Grid.toRows)
private def box27136_6_gram41_run0 : Option (Grid 12) := box27136_6_gram41_run0Rows.map Grid.ofRows
private theorem box27136_6_gram41_run0_eq : (box27136_6_gram40_left.bind (run row27136Orientation.signs 15 0xa6723210a2b3827321803210b29680439271827121808473827380737143)) = box27136_6_gram41_run0 := by decide +kernel

private theorem box27136_6_gram41_run : box27136_6_gram40_left.bind (run row27136Orientation.signs 15 0xa6723210a2b3827321803210b29680439271827121808473827380737143) = box27136_6_gram41_run0 :=
  box27136_6_gram41_run0_eq

private def box27136_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram41_run0 0 0 4 7 (-48851098941128) false).map Grid.toRows)
private def box27136_6_gram41_left : Option (Grid 12) := box27136_6_gram41_leftRows.map Grid.ofRows
private theorem box27136_6_gram41_left_eq : splitChild? row27136Orientation.signs box27136_6_gram41_run0 0 0 4 7 (-48851098941128) false = box27136_6_gram41_left := by decide +kernel

private def box27136_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram41_run0 0 0 4 7 (-48851098941128) true).map Grid.toRows)
private def box27136_6_gram41_right : Option (Grid 12) := box27136_6_gram41_rightRows.map Grid.ofRows
private theorem box27136_6_gram41_right_eq : splitChild? row27136Orientation.signs box27136_6_gram41_run0 0 0 4 7 (-48851098941128) true = box27136_6_gram41_right := by decide +kernel

private def box27136_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram41_left.bind (run row27136Orientation.signs 32 0x7064647260727062764276a942a7a69764976094a6b3a2b390627642423163a03240213032ba64a963a992a742a7a6976497b296a6b3a2b3b9a360b27642423163a09340324032ba64a963a9b0a992a742a7a6976497b296a6b3a2b37692906263a03240632032ba63a992a742a7a697b29692766394a6b3a2b3b9a360b276926472927121806370632032bab0a960a942a7a6976497b29692766394a974a074a2b3b9a380437692607297819271a04171406497b296a9749374a1749174907484737143704376929271))).map Grid.toRows)
private def box27136_6_gram42_run0 : Option (Grid 12) := box27136_6_gram42_run0Rows.map Grid.ofRows
private theorem box27136_6_gram42_run0_eq : (box27136_6_gram41_left.bind (run row27136Orientation.signs 32 0x7064647260727062764276a942a7a69764976094a6b3a2b390627642423163a03240213032ba64a963a992a742a7a6976497b296a6b3a2b3b9a360b27642423163a09340324032ba64a963a9b0a992a742a7a6976497b296a6b3a2b37692906263a03240632032ba63a992a742a7a697b29692766394a6b3a2b3b9a360b276926472927121806370632032bab0a960a942a7a6976497b29692766394a974a074a2b3b9a380437692607297819271a04171406497b296a9749374a1749174907484737143704376929271)) = box27136_6_gram42_run0 := by decide +kernel

private def box27136_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram42_run0.bind (run row27136Orientation.signs 32 0x7064647260727062764276a942a7a69764976094a6b3a2b390627642423163a03240213032ba64a963a992a742a7a6976497b296a6b3a2b3b9a360b27642423163a09340324032ba64a963a9b0a992a742a7a6976497b296a6b3a2b37692906263a03240632032ba63a992a742a7a697b29692766394a6b3a2b3b9a360b2769264729271218063706320))).map Grid.toRows)
private def box27136_6_gram42_run32 : Option (Grid 12) := box27136_6_gram42_run32Rows.map Grid.ofRows
private theorem box27136_6_gram42_run32_eq : (box27136_6_gram42_run0.bind (run row27136Orientation.signs 32 0x7064647260727062764276a942a7a69764976094a6b3a2b390627642423163a03240213032ba64a963a992a742a7a6976497b296a6b3a2b3b9a360b27642423163a09340324032ba64a963a9b0a992a742a7a6976497b296a6b3a2b37692906263a03240632032ba63a992a742a7a697b29692766394a6b3a2b3b9a360b2769264729271218063706320)) = box27136_6_gram42_run32 := by decide +kernel

private def box27136_6_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram42_run32.bind (run row27136Orientation.signs 32 0x7064647260727062764276a942a7a69764976094a6b3a2b390627642423163a03240213032ba64a963a992a742a7a6976497b296a6b3a2b3b9a360b27642423163a09340324032ba64a9))).map Grid.toRows)
private def box27136_6_gram42_run64 : Option (Grid 12) := box27136_6_gram42_run64Rows.map Grid.ofRows
private theorem box27136_6_gram42_run64_eq : (box27136_6_gram42_run32.bind (run row27136Orientation.signs 32 0x7064647260727062764276a942a7a69764976094a6b3a2b390627642423163a03240213032ba64a963a992a742a7a6976497b296a6b3a2b3b9a360b27642423163a09340324032ba64a9)) = box27136_6_gram42_run64 := by decide +kernel

private def box27136_6_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram42_run64.bind (run row27136Orientation.signs 5 0x70646472607270627642))).map Grid.toRows)
private def box27136_6_gram42_run96 : Option (Grid 12) := box27136_6_gram42_run96Rows.map Grid.ofRows
private theorem box27136_6_gram42_run96_eq : (box27136_6_gram42_run64.bind (run row27136Orientation.signs 5 0x70646472607270627642)) = box27136_6_gram42_run96 := by decide +kernel

private theorem box27136_6_gram42_run : box27136_6_gram41_left.bind (run row27136Orientation.signs 101 0x7064647260727062764276a942a7a69764976094a6b3a2b390627642423163a03240213032ba64a963a992a742a7a6976497b296a6b3a2b3b9a360b27642423163a09340324032ba64a963a9b0a992a742a7a6976497b296a6b3a2b37692906263a03240632032ba63a992a742a7a697b29692766394a6b3a2b3b9a360b276926472927121806370632032bab0a960a942a7a6976497b29692766394a974a074a2b3b9a380437692607297819271a04171406497b296a9749374a1749174907484737143704376929271) = box27136_6_gram42_run96 :=
  run_from_eq row27136Orientation.signs 32 69 0x7064647260727062764276a942a7a69764976094a6b3a2b390627642423163a03240213032ba64a963a992a742a7a6976497b296a6b3a2b3b9a360b27642423163a09340324032ba64a963a9b0a992a742a7a6976497b296a6b3a2b37692906263a03240632032ba63a992a742a7a697b29692766394a6b3a2b3b9a360b276926472927121806370632032bab0a960a942a7a6976497b29692766394a974a074a2b3b9a380437692607297819271a04171406497b296a9749374a1749174907484737143704376929271 box27136_6_gram42_run0_eq (run_from_eq row27136Orientation.signs 32 37 0x7064647260727062764276a942a7a69764976094a6b3a2b390627642423163a03240213032ba64a963a992a742a7a6976497b296a6b3a2b3b9a360b27642423163a09340324032ba64a963a9b0a992a742a7a6976497b296a6b3a2b37692906263a03240632032ba63a992a742a7a697b29692766394a6b3a2b3b9a360b2769264729271218063706320 box27136_6_gram42_run32_eq (run_from_eq row27136Orientation.signs 32 5 0x7064647260727062764276a942a7a69764976094a6b3a2b390627642423163a03240213032ba64a963a992a742a7a6976497b296a6b3a2b3b9a360b27642423163a09340324032ba64a9 box27136_6_gram42_run64_eq (box27136_6_gram42_run96_eq)))

def box27136_6_gram42 : Tree 12 := .close 101 0x7064647260727062764276a942a7a69764976094a6b3a2b390627642423163a03240213032ba64a963a992a742a7a6976497b296a6b3a2b3b9a360b27642423163a09340324032ba64a963a9b0a992a742a7a6976497b296a6b3a2b37692906263a03240632032ba63a992a742a7a697b29692766394a6b3a2b3b9a360b276926472927121806370632032bab0a960a942a7a6976497b29692766394a974a074a2b3b9a380437692607297819271a04171406497b296a9749374a1749174907484737143704376929271
private theorem box27136_6_gram42_checked : box27136_6_gram42.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram42_run (by decide +kernel)

private def box27136_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram41_right.bind (run row27136Orientation.signs 32 0x42ba42a7a2974297b2969276a974a2b3b9a3ba5376929781928182712180a3403210b498b2969276a9749174a074b9a3847381437692a0728291978192818471827121809276a97493748073714370437692))).map Grid.toRows)
private def box27136_6_gram43_run0 : Option (Grid 12) := box27136_6_gram43_run0Rows.map Grid.ofRows
private theorem box27136_6_gram43_run0_eq : (box27136_6_gram41_right.bind (run row27136Orientation.signs 32 0x42ba42a7a2974297b2969276a974a2b3b9a3ba5376929781928182712180a3403210b498b2969276a9749174a074b9a3847381437692a0728291978192818471827121809276a97493748073714370437692)) = box27136_6_gram43_run0 := by decide +kernel

private def box27136_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram43_run0.bind (run row27136Orientation.signs 9 0x42ba42a7a2974297b2969276a974a2b3b9a3))).map Grid.toRows)
private def box27136_6_gram43_run32 : Option (Grid 12) := box27136_6_gram43_run32Rows.map Grid.ofRows
private theorem box27136_6_gram43_run32_eq : (box27136_6_gram43_run0.bind (run row27136Orientation.signs 9 0x42ba42a7a2974297b2969276a974a2b3b9a3)) = box27136_6_gram43_run32 := by decide +kernel

private theorem box27136_6_gram43_run : box27136_6_gram41_right.bind (run row27136Orientation.signs 41 0x42ba42a7a2974297b2969276a974a2b3b9a3ba5376929781928182712180a3403210b498b2969276a9749174a074b9a3847381437692a0728291978192818471827121809276a97493748073714370437692) = box27136_6_gram43_run32 :=
  run_from_eq row27136Orientation.signs 32 9 0x42ba42a7a2974297b2969276a974a2b3b9a3ba5376929781928182712180a3403210b498b2969276a9749174a074b9a3847381437692a0728291978192818471827121809276a97493748073714370437692 box27136_6_gram43_run0_eq (box27136_6_gram43_run32_eq)

def box27136_6_gram43 : Tree 12 := .close 41 0x42ba42a7a2974297b2969276a974a2b3b9a3ba5376929781928182712180a3403210b498b2969276a9749174a074b9a3847381437692a0728291978192818471827121809276a97493748073714370437692
private theorem box27136_6_gram43_checked : box27136_6_gram43.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box27136_6_gram43_run (by decide +kernel)

def box27136_6_gram41 : Tree 12 := .split 15 0xa6723210a2b3827321803210b29680439271827121808473827380737143 4 7 (-48851098941128) box27136_6_gram42 box27136_6_gram43
private theorem box27136_6_gram41_checked : box27136_6_gram41.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box27136_6_gram41_run box27136_6_gram41_left_eq box27136_6_gram41_right_eq box27136_6_gram42_checked box27136_6_gram43_checked

private def box27136_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram40_right.bind (run row27136Orientation.signs 20 0x732032baa297b2969276a974b9a3ba53769297819281827121807140a37493748273807371437043))).map Grid.toRows)
private def box27136_6_gram44_run0 : Option (Grid 12) := box27136_6_gram44_run0Rows.map Grid.ofRows
private theorem box27136_6_gram44_run0_eq : (box27136_6_gram40_right.bind (run row27136Orientation.signs 20 0x732032baa297b2969276a974b9a3ba53769297819281827121807140a37493748273807371437043)) = box27136_6_gram44_run0 := by decide +kernel

private theorem box27136_6_gram44_run : box27136_6_gram40_right.bind (run row27136Orientation.signs 20 0x732032baa297b2969276a974b9a3ba53769297819281827121807140a37493748273807371437043) = box27136_6_gram44_run0 :=
  box27136_6_gram44_run0_eq

def box27136_6_gram44 : Tree 12 := .close 20 0x732032baa297b2969276a974b9a3ba53769297819281827121807140a37493748273807371437043
private theorem box27136_6_gram44_checked : box27136_6_gram44.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box27136_6_gram44_run (by decide +kernel)

def box27136_6_gram40 : Tree 12 := .split 5 0xb9a3a194a97471403210 3 7 (149544838485739) box27136_6_gram41 box27136_6_gram44
private theorem box27136_6_gram40_checked : box27136_6_gram40.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram40_run box27136_6_gram40_left_eq box27136_6_gram40_right_eq box27136_6_gram41_checked box27136_6_gram44_checked

def box27136_6_gram38 : Tree 12 := .split 7 0x8043218071308473827380737043 4 7 (-54608497112158) box27136_6_gram39 box27136_6_gram40
private theorem box27136_6_gram38_checked : box27136_6_gram38.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram38_run box27136_6_gram38_left_eq box27136_6_gram38_right_eq box27136_6_gram39_checked box27136_6_gram40_checked

def box27136_6_gram30 : Tree 12 := .split 7 0x904393bab0a3a094b9a3a9749374 3 7 (138179019285479) box27136_6_gram31 box27136_6_gram38
theorem box27136_6_gram30_checked : box27136_6_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box27136_6_gram30_run box27136_6_gram30_left_eq box27136_6_gram30_right_eq box27136_6_gram31_checked box27136_6_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
