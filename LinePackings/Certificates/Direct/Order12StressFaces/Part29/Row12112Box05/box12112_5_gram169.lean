module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram143_right.bind (run row12112Orientation.signs 8 0x92715120728350636532513260322130))).map Grid.toRows)
private def box12112_5_gram169_run0 : Option (Grid 12) := box12112_5_gram169_run0Rows.map Grid.ofRows
private theorem box12112_5_gram169_run0_eq : (box12112_5_gram143_right.bind (run row12112Orientation.signs 8 0x92715120728350636532513260322130)) = box12112_5_gram169_run0 := by decide +kernel

private theorem box12112_5_gram169_run : box12112_5_gram143_right.bind (run row12112Orientation.signs 8 0x92715120728350636532513260322130) = box12112_5_gram169_run0 :=
  box12112_5_gram169_run0_eq

private def box12112_5_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram169_run0 0 0 3 6 (-12724333488769) false).map Grid.toRows)
private def box12112_5_gram169_left : Option (Grid 12) := box12112_5_gram169_leftRows.map Grid.ofRows
private theorem box12112_5_gram169_left_eq : splitChild? row12112Orientation.signs box12112_5_gram169_run0 0 0 3 6 (-12724333488769) false = box12112_5_gram169_left := by decide +kernel

private def box12112_5_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram169_run0 0 0 3 6 (-12724333488769) true).map Grid.toRows)
private def box12112_5_gram169_right : Option (Grid 12) := box12112_5_gram169_rightRows.map Grid.ofRows
private theorem box12112_5_gram169_right_eq : splitChild? row12112Orientation.signs box12112_5_gram169_run0 0 0 3 6 (-12724333488769) true = box12112_5_gram169_right := by decide +kernel

private theorem box12112_5_gram170_run : box12112_5_gram169_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram169_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram169_left

private def box12112_5_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram169_left 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram170_left : Option (Grid 12) := box12112_5_gram170_leftRows.map Grid.ofRows
private theorem box12112_5_gram170_left_eq : splitChild? row12112Orientation.signs box12112_5_gram169_left 0 0 2 8 (-134169114948801) false = box12112_5_gram170_left := by decide +kernel

private def box12112_5_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram169_left 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram170_right : Option (Grid 12) := box12112_5_gram170_rightRows.map Grid.ofRows
private theorem box12112_5_gram170_right_eq : splitChild? row12112Orientation.signs box12112_5_gram169_left 0 0 2 8 (-134169114948801) true = box12112_5_gram170_right := by decide +kernel

private def box12112_5_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram170_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283))).map Grid.toRows)
private def box12112_5_gram171_run0 : Option (Grid 12) := box12112_5_gram171_run0Rows.map Grid.ofRows
private theorem box12112_5_gram171_run0_eq : (box12112_5_gram170_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283)) = box12112_5_gram171_run0 := by decide +kernel

private theorem box12112_5_gram171_run : box12112_5_gram170_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283) = box12112_5_gram171_run0 :=
  box12112_5_gram171_run0_eq

private def box12112_5_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram171_run0 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram171_left : Option (Grid 12) := box12112_5_gram171_leftRows.map Grid.ofRows
private theorem box12112_5_gram171_left_eq : splitChild? row12112Orientation.signs box12112_5_gram171_run0 0 0 2 3 (62161555991954) false = box12112_5_gram171_left := by decide +kernel

private def box12112_5_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram171_run0 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram171_right : Option (Grid 12) := box12112_5_gram171_rightRows.map Grid.ofRows
private theorem box12112_5_gram171_right_eq : splitChild? row12112Orientation.signs box12112_5_gram171_run0 0 0 2 3 (62161555991954) true = box12112_5_gram171_right := by decide +kernel

private def box12112_5_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram171_left.bind (run row12112Orientation.signs 27 0x829692868632927186908296928672858692927190717521728572839183718393629062815286327532813251327032603292712130))).map Grid.toRows)
private def box12112_5_gram172_run0 : Option (Grid 12) := box12112_5_gram172_run0Rows.map Grid.ofRows
private theorem box12112_5_gram172_run0_eq : (box12112_5_gram171_left.bind (run row12112Orientation.signs 27 0x829692868632927186908296928672858692927190717521728572839183718393629062815286327532813251327032603292712130)) = box12112_5_gram172_run0 := by decide +kernel

private theorem box12112_5_gram172_run : box12112_5_gram171_left.bind (run row12112Orientation.signs 27 0x829692868632927186908296928672858692927190717521728572839183718393629062815286327532813251327032603292712130) = box12112_5_gram172_run0 :=
  box12112_5_gram172_run0_eq

def box12112_5_gram172 : Tree 12 := .close 27 0x829692868632927186908296928672858692927190717521728572839183718393629062815286327532813251327032603292712130
private theorem box12112_5_gram172_checked : box12112_5_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram171_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram172_run (by decide +kernel)

private def box12112_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram171_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_5_gram173_run0 : Option (Grid 12) := box12112_5_gram173_run0Rows.map Grid.ofRows
private theorem box12112_5_gram173_run0_eq : (box12112_5_gram171_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_5_gram173_run0 := by decide +kernel

private theorem box12112_5_gram173_run : box12112_5_gram171_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_5_gram173_run0 :=
  box12112_5_gram173_run0_eq

def box12112_5_gram173 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_5_gram173_checked : box12112_5_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram171_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram173_run (by decide +kernel)

def box12112_5_gram171 : Tree 12 := .split 7 0x7285752172857521728575217283 2 3 (62161555991954) box12112_5_gram172 box12112_5_gram173
private theorem box12112_5_gram171_checked : box12112_5_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram170_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram171_run box12112_5_gram171_left_eq box12112_5_gram171_right_eq box12112_5_gram172_checked box12112_5_gram173_checked

private theorem box12112_5_gram174_run : box12112_5_gram170_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram170_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram170_right

private def box12112_5_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram170_right 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram174_left : Option (Grid 12) := box12112_5_gram174_leftRows.map Grid.ofRows
private theorem box12112_5_gram174_left_eq : splitChild? row12112Orientation.signs box12112_5_gram170_right 0 0 2 3 (62161555991954) false = box12112_5_gram174_left := by decide +kernel

private def box12112_5_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram170_right 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram174_right : Option (Grid 12) := box12112_5_gram174_rightRows.map Grid.ofRows
private theorem box12112_5_gram174_right_eq : splitChild? row12112Orientation.signs box12112_5_gram170_right 0 0 2 3 (62161555991954) true = box12112_5_gram174_right := by decide +kernel

private def box12112_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram174_left.bind (run row12112Orientation.signs 23 0xb372b2969271907171327032728390527281927172857183813291839362b1628152813261325132503292712130))).map Grid.toRows)
private def box12112_5_gram175_run0 : Option (Grid 12) := box12112_5_gram175_run0Rows.map Grid.ofRows
private theorem box12112_5_gram175_run0_eq : (box12112_5_gram174_left.bind (run row12112Orientation.signs 23 0xb372b2969271907171327032728390527281927172857183813291839362b1628152813261325132503292712130)) = box12112_5_gram175_run0 := by decide +kernel

private theorem box12112_5_gram175_run : box12112_5_gram174_left.bind (run row12112Orientation.signs 23 0xb372b2969271907171327032728390527281927172857183813291839362b1628152813261325132503292712130) = box12112_5_gram175_run0 :=
  box12112_5_gram175_run0_eq

private def box12112_5_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram175_run0 0 0 3 6 (-24814362619218) false).map Grid.toRows)
private def box12112_5_gram175_left : Option (Grid 12) := box12112_5_gram175_leftRows.map Grid.ofRows
private theorem box12112_5_gram175_left_eq : splitChild? row12112Orientation.signs box12112_5_gram175_run0 0 0 3 6 (-24814362619218) false = box12112_5_gram175_left := by decide +kernel

private def box12112_5_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram175_run0 0 0 3 6 (-24814362619218) true).map Grid.toRows)
private def box12112_5_gram175_right : Option (Grid 12) := box12112_5_gram175_rightRows.map Grid.ofRows
private theorem box12112_5_gram175_right_eq : splitChild? row12112Orientation.signs box12112_5_gram175_run0 0 0 3 6 (-24814362619218) true = box12112_5_gram175_right := by decide +kernel

private def box12112_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram175_left.bind (run row12112Orientation.signs 32 0x927676b37683b321b1a5a1949183b563b263b37293626532b132513253869286b263b3728690b2638063b372906286909286b2638063b372906286909286b2638063b3728690b276768380639071869091838673936290628632763265326032))).map Grid.toRows)
private def box12112_5_gram176_run0 : Option (Grid 12) := box12112_5_gram176_run0Rows.map Grid.ofRows
private theorem box12112_5_gram176_run0_eq : (box12112_5_gram175_left.bind (run row12112Orientation.signs 32 0x927676b37683b321b1a5a1949183b563b263b37293626532b132513253869286b263b3728690b2638063b372906286909286b2638063b372906286909286b2638063b3728690b276768380639071869091838673936290628632763265326032)) = box12112_5_gram176_run0 := by decide +kernel

private def box12112_5_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram176_run0.bind (run row12112Orientation.signs 16 0x927676b37683b321b1a5a1949183b563b263b37293626532b132513253869286))).map Grid.toRows)
private def box12112_5_gram176_run32 : Option (Grid 12) := box12112_5_gram176_run32Rows.map Grid.ofRows
private theorem box12112_5_gram176_run32_eq : (box12112_5_gram176_run0.bind (run row12112Orientation.signs 16 0x927676b37683b321b1a5a1949183b563b263b37293626532b132513253869286)) = box12112_5_gram176_run32 := by decide +kernel

private theorem box12112_5_gram176_run : box12112_5_gram175_left.bind (run row12112Orientation.signs 48 0x927676b37683b321b1a5a1949183b563b263b37293626532b132513253869286b263b3728690b2638063b372906286909286b2638063b372906286909286b2638063b3728690b276768380639071869091838673936290628632763265326032) = box12112_5_gram176_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x927676b37683b321b1a5a1949183b563b263b37293626532b132513253869286b263b3728690b2638063b372906286909286b2638063b372906286909286b2638063b3728690b276768380639071869091838673936290628632763265326032 box12112_5_gram176_run0_eq (box12112_5_gram176_run32_eq)

def box12112_5_gram176 : Tree 12 := .close 48 0x927676b37683b321b1a5a1949183b563b263b37293626532b132513253869286b263b3728690b2638063b372906286909286b2638063b372906286909286b2638063b3728690b276768380639071869091838673936290628632763265326032
private theorem box12112_5_gram176_checked : box12112_5_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram175_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram176_run (by decide +kernel)

private def box12112_5_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram175_right.bind (run row12112Orientation.signs 27 0x21977296928686b376b3b873b372b321b1a5b563b263b372b263b372b263b372b172b263b3728632a19491838673b263936276326532))).map Grid.toRows)
private def box12112_5_gram177_run0 : Option (Grid 12) := box12112_5_gram177_run0Rows.map Grid.ofRows
private theorem box12112_5_gram177_run0_eq : (box12112_5_gram175_right.bind (run row12112Orientation.signs 27 0x21977296928686b376b3b873b372b321b1a5b563b263b372b263b372b263b372b172b263b3728632a19491838673b263936276326532)) = box12112_5_gram177_run0 := by decide +kernel

private theorem box12112_5_gram177_run : box12112_5_gram175_right.bind (run row12112Orientation.signs 27 0x21977296928686b376b3b873b372b321b1a5b563b263b372b263b372b263b372b172b263b3728632a19491838673b263936276326532) = box12112_5_gram177_run0 :=
  box12112_5_gram177_run0_eq

def box12112_5_gram177 : Tree 12 := .close 27 0x21977296928686b376b3b873b372b321b1a5b563b263b372b263b372b263b372b172b263b3728632a19491838673b263936276326532
private theorem box12112_5_gram177_checked : box12112_5_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram175_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram177_run (by decide +kernel)

def box12112_5_gram175 : Tree 12 := .split 23 0xb372b2969271907171327032728390527281927172857183813291839362b1628152813261325132503292712130 3 6 (-24814362619218) box12112_5_gram176 box12112_5_gram177
private theorem box12112_5_gram175_checked : box12112_5_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram174_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram175_run box12112_5_gram175_left_eq box12112_5_gram175_right_eq box12112_5_gram176_checked box12112_5_gram177_checked

private def box12112_5_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram174_right.bind (run row12112Orientation.signs 32 0x846384536491648154614361632186906480619853869086816384914391869061989065918381638063958265829362869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130))).map Grid.toRows)
private def box12112_5_gram178_run0 : Option (Grid 12) := box12112_5_gram178_run0Rows.map Grid.ofRows
private theorem box12112_5_gram178_run0_eq : (box12112_5_gram174_right.bind (run row12112Orientation.signs 32 0x846384536491648154614361632186906480619853869086816384914391869061989065918381638063958265829362869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130)) = box12112_5_gram178_run0 := by decide +kernel

private def box12112_5_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram178_run0.bind (run row12112Orientation.signs 22 0x8463845364916481546143616321869064806198538690868163849143918690619890659183816380639582))).map Grid.toRows)
private def box12112_5_gram178_run32 : Option (Grid 12) := box12112_5_gram178_run32Rows.map Grid.ofRows
private theorem box12112_5_gram178_run32_eq : (box12112_5_gram178_run0.bind (run row12112Orientation.signs 22 0x8463845364916481546143616321869064806198538690868163849143918690619890659183816380639582)) = box12112_5_gram178_run32 := by decide +kernel

private theorem box12112_5_gram178_run : box12112_5_gram174_right.bind (run row12112Orientation.signs 54 0x846384536491648154614361632186906480619853869086816384914391869061989065918381638063958265829362869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130) = box12112_5_gram178_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x846384536491648154614361632186906480619853869086816384914391869061989065918381638063958265829362869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130 box12112_5_gram178_run0_eq (box12112_5_gram178_run32_eq)

def box12112_5_gram178 : Tree 12 := .close 54 0x846384536491648154614361632186906480619853869086816384914391869061989065918381638063958265829362869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130
private theorem box12112_5_gram178_checked : box12112_5_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram174_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram178_run (by decide +kernel)

def box12112_5_gram174 : Tree 12 := .split 0 0x0 2 3 (62161555991954) box12112_5_gram175 box12112_5_gram178
private theorem box12112_5_gram174_checked : box12112_5_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram170_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram174_run box12112_5_gram174_left_eq box12112_5_gram174_right_eq box12112_5_gram175_checked box12112_5_gram178_checked

def box12112_5_gram170 : Tree 12 := .split 0 0x0 2 8 (-134169114948801) box12112_5_gram171 box12112_5_gram174
private theorem box12112_5_gram170_checked : box12112_5_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram169_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram170_run box12112_5_gram170_left_eq box12112_5_gram170_right_eq box12112_5_gram171_checked box12112_5_gram174_checked

private def box12112_5_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram169_right.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_5_gram179_run0 : Option (Grid 12) := box12112_5_gram179_run0Rows.map Grid.ofRows
private theorem box12112_5_gram179_run0_eq : (box12112_5_gram169_right.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_5_gram179_run0 := by decide +kernel

private theorem box12112_5_gram179_run : box12112_5_gram169_right.bind (run row12112Orientation.signs 2 0x72639362) = box12112_5_gram179_run0 :=
  box12112_5_gram179_run0_eq

private def box12112_5_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram179_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram179_left : Option (Grid 12) := box12112_5_gram179_leftRows.map Grid.ofRows
private theorem box12112_5_gram179_left_eq : splitChild? row12112Orientation.signs box12112_5_gram179_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram179_left := by decide +kernel

private def box12112_5_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram179_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram179_right : Option (Grid 12) := box12112_5_gram179_rightRows.map Grid.ofRows
private theorem box12112_5_gram179_right_eq : splitChild? row12112Orientation.signs box12112_5_gram179_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram179_right := by decide +kernel

private def box12112_5_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram179_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132))).map Grid.toRows)
private def box12112_5_gram180_run0 : Option (Grid 12) := box12112_5_gram180_run0Rows.map Grid.ofRows
private theorem box12112_5_gram180_run0_eq : (box12112_5_gram179_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132)) = box12112_5_gram180_run0 := by decide +kernel

private theorem box12112_5_gram180_run : box12112_5_gram179_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132) = box12112_5_gram180_run0 :=
  box12112_5_gram180_run0_eq

private def box12112_5_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram180_run0 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram180_left : Option (Grid 12) := box12112_5_gram180_leftRows.map Grid.ofRows
private theorem box12112_5_gram180_left_eq : splitChild? row12112Orientation.signs box12112_5_gram180_run0 0 0 2 3 (62161555991954) false = box12112_5_gram180_left := by decide +kernel

private def box12112_5_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram180_run0 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram180_right : Option (Grid 12) := box12112_5_gram180_rightRows.map Grid.ofRows
private theorem box12112_5_gram180_right_eq : splitChild? row12112Orientation.signs box12112_5_gram180_run0 0 0 2 3 (62161555991954) true = box12112_5_gram180_right := by decide +kernel

private def box12112_5_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram180_left.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b372936290628491439190718690928676839183b263806393629062703286909286b37672857683907186907632753271327032907140317285753271327032439172857283918393629062865281528052863275326532813251326032503292712130))).map Grid.toRows)
private def box12112_5_gram181_run0 : Option (Grid 12) := box12112_5_gram181_run0Rows.map Grid.ofRows
private theorem box12112_5_gram181_run0_eq : (box12112_5_gram180_left.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b372936290628491439190718690928676839183b263806393629062703286909286b37672857683907186907632753271327032907140317285753271327032439172857283918393629062865281528052863275326532813251326032503292712130)) = box12112_5_gram181_run0 := by decide +kernel

private def box12112_5_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram181_run0.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b372936290628491439190718690928676839183b263806393629062703286909286b376))).map Grid.toRows)
private def box12112_5_gram181_run32 : Option (Grid 12) := box12112_5_gram181_run32Rows.map Grid.ofRows
private theorem box12112_5_gram181_run32_eq : (box12112_5_gram181_run0.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b372936290628491439190718690928676839183b263806393629062703286909286b376)) = box12112_5_gram181_run32 := by decide +kernel

private def box12112_5_gram181_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram181_run32.bind (run row12112Orientation.signs 10 0x54bab563b4635463b372b4324321648042104296))).map Grid.toRows)
private def box12112_5_gram181_run64 : Option (Grid 12) := box12112_5_gram181_run64Rows.map Grid.ofRows
private theorem box12112_5_gram181_run64_eq : (box12112_5_gram181_run32.bind (run row12112Orientation.signs 10 0x54bab563b4635463b372b4324321648042104296)) = box12112_5_gram181_run64 := by decide +kernel

private theorem box12112_5_gram181_run : box12112_5_gram180_left.bind (run row12112Orientation.signs 74 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b372936290628491439190718690928676839183b263806393629062703286909286b37672857683907186907632753271327032907140317285753271327032439172857283918393629062865281528052863275326532813251326032503292712130) = box12112_5_gram181_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b372936290628491439190718690928676839183b263806393629062703286909286b37672857683907186907632753271327032907140317285753271327032439172857283918393629062865281528052863275326532813251326032503292712130 box12112_5_gram181_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b372936290628491439190718690928676839183b263806393629062703286909286b376 box12112_5_gram181_run32_eq (box12112_5_gram181_run64_eq))

def box12112_5_gram181 : Tree 12 := .close 74 0x54bab563b4635463b372b43243216480421042969286b26372638063b372849140318690648076839183b26372638063b372936290628491439190718690928676839183b263806393629062703286909286b37672857683907186907632753271327032907140317285753271327032439172857283918393629062865281528052863275326532813251326032503292712130
private theorem box12112_5_gram181_checked : box12112_5_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram180_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram181_run (by decide +kernel)

private def box12112_5_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram180_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130))).map Grid.toRows)
private def box12112_5_gram182_run0 : Option (Grid 12) := box12112_5_gram182_run0Rows.map Grid.ofRows
private theorem box12112_5_gram182_run0_eq : (box12112_5_gram180_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130)) = box12112_5_gram182_run0 := by decide +kernel

private theorem box12112_5_gram182_run : box12112_5_gram180_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130) = box12112_5_gram182_run0 :=
  box12112_5_gram182_run0_eq

def box12112_5_gram182 : Tree 12 := .close 6 0x829692868692863292712130
private theorem box12112_5_gram182_checked : box12112_5_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram180_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram182_run (by decide +kernel)

def box12112_5_gram180 : Tree 12 := .split 7 0x7285752172857521728391838132 2 3 (62161555991954) box12112_5_gram181 box12112_5_gram182
private theorem box12112_5_gram180_checked : box12112_5_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram179_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram180_run box12112_5_gram180_left_eq box12112_5_gram180_right_eq box12112_5_gram181_checked box12112_5_gram182_checked

private theorem box12112_5_gram183_run : box12112_5_gram179_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram179_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram179_right

private def box12112_5_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram179_right 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram183_left : Option (Grid 12) := box12112_5_gram183_leftRows.map Grid.ofRows
private theorem box12112_5_gram183_left_eq : splitChild? row12112Orientation.signs box12112_5_gram179_right 0 0 2 3 (62161555991954) false = box12112_5_gram183_left := by decide +kernel

private def box12112_5_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram179_right 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram183_right : Option (Grid 12) := box12112_5_gram183_rightRows.map Grid.ofRows
private theorem box12112_5_gram183_right_eq : splitChild? row12112Orientation.signs box12112_5_gram179_right 0 0 2 3 (62161555991954) true = box12112_5_gram183_right := by decide +kernel

private def box12112_5_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram183_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b263b37271327283b263b37272818132b165a19472839183b26393628152653281326132513292712130))).map Grid.toRows)
private def box12112_5_gram184_run0 : Option (Grid 12) := box12112_5_gram184_run0Rows.map Grid.ofRows
private theorem box12112_5_gram184_run0_eq : (box12112_5_gram183_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b263b37271327283b263b37272818132b165a19472839183b26393628152653281326132513292712130)) = box12112_5_gram184_run0 := by decide +kernel

private def box12112_5_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram184_run0.bind (run row12112Orientation.signs 15 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5))).map Grid.toRows)
private def box12112_5_gram184_run32 : Option (Grid 12) := box12112_5_gram184_run32Rows.map Grid.ofRows
private theorem box12112_5_gram184_run32_eq : (box12112_5_gram184_run0.bind (run row12112Orientation.signs 15 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5)) = box12112_5_gram184_run32 := by decide +kernel

private theorem box12112_5_gram184_run : box12112_5_gram183_left.bind (run row12112Orientation.signs 47 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b263b37271327283b263b37272818132b165a19472839183b26393628152653281326132513292712130) = box12112_5_gram184_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b263b37271327283b263b37272818132b165a19472839183b26393628152653281326132513292712130 box12112_5_gram184_run0_eq (box12112_5_gram184_run32_eq)

def box12112_5_gram184 : Tree 12 := .close 47 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b263b37271327283b263b37272818132b165a19472839183b26393628152653281326132513292712130
private theorem box12112_5_gram184_checked : box12112_5_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram183_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram184_run (by decide +kernel)

private def box12112_5_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram183_right.bind (run row12112Orientation.signs 18 0x907170327285869292717521768372839183936290628632813251326032927172302130))).map Grid.toRows)
private def box12112_5_gram185_run0 : Option (Grid 12) := box12112_5_gram185_run0Rows.map Grid.ofRows
private theorem box12112_5_gram185_run0_eq : (box12112_5_gram183_right.bind (run row12112Orientation.signs 18 0x907170327285869292717521768372839183936290628632813251326032927172302130)) = box12112_5_gram185_run0 := by decide +kernel

private theorem box12112_5_gram185_run : box12112_5_gram183_right.bind (run row12112Orientation.signs 18 0x907170327285869292717521768372839183936290628632813251326032927172302130) = box12112_5_gram185_run0 :=
  box12112_5_gram185_run0_eq

private def box12112_5_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram185_run0 0 0 3 6 (-634304358320) false).map Grid.toRows)
private def box12112_5_gram185_left : Option (Grid 12) := box12112_5_gram185_leftRows.map Grid.ofRows
private theorem box12112_5_gram185_left_eq : splitChild? row12112Orientation.signs box12112_5_gram185_run0 0 0 3 6 (-634304358320) false = box12112_5_gram185_left := by decide +kernel

private def box12112_5_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram185_run0 0 0 3 6 (-634304358320) true).map Grid.toRows)
private def box12112_5_gram185_right : Option (Grid 12) := box12112_5_gram185_rightRows.map Grid.ofRows
private theorem box12112_5_gram185_right_eq : splitChild? row12112Orientation.signs box12112_5_gram185_run0 0 0 3 6 (-634304358320) true = box12112_5_gram185_right := by decide +kernel

private def box12112_5_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram185_left.bind (run row12112Orientation.signs 32 0x21b772b6b1a57683b563b2636582b3727132513286905386b2637263806365829062907186909286b37676838063706390718690a194768391837183816380639362b162906286326532613260328690))).map Grid.toRows)
private def box12112_5_gram186_run0 : Option (Grid 12) := box12112_5_gram186_run0Rows.map Grid.ofRows
private theorem box12112_5_gram186_run0_eq : (box12112_5_gram185_left.bind (run row12112Orientation.signs 32 0x21b772b6b1a57683b563b2636582b3727132513286905386b2637263806365829062907186909286b37676838063706390718690a194768391837183816380639362b162906286326532613260328690)) = box12112_5_gram186_run0 := by decide +kernel

private def box12112_5_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram186_run0.bind (run row12112Orientation.signs 8 0x21b772b6b1a57683b563b2636582b372))).map Grid.toRows)
private def box12112_5_gram186_run32 : Option (Grid 12) := box12112_5_gram186_run32Rows.map Grid.ofRows
private theorem box12112_5_gram186_run32_eq : (box12112_5_gram186_run0.bind (run row12112Orientation.signs 8 0x21b772b6b1a57683b563b2636582b372)) = box12112_5_gram186_run32 := by decide +kernel

private theorem box12112_5_gram186_run : box12112_5_gram185_left.bind (run row12112Orientation.signs 40 0x21b772b6b1a57683b563b2636582b3727132513286905386b2637263806365829062907186909286b37676838063706390718690a194768391837183816380639362b162906286326532613260328690) = box12112_5_gram186_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x21b772b6b1a57683b563b2636582b3727132513286905386b2637263806365829062907186909286b37676838063706390718690a194768391837183816380639362b162906286326532613260328690 box12112_5_gram186_run0_eq (box12112_5_gram186_run32_eq)

def box12112_5_gram186 : Tree 12 := .close 40 0x21b772b6b1a57683b563b2636582b3727132513286905386b2637263806365829062907186909286b37676838063706390718690a194768391837183816380639362b162906286326532613260328690
private theorem box12112_5_gram186_checked : box12112_5_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram186_run (by decide +kernel)

private def box12112_5_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram185_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b2637263b372936265327132513253867683b26372638690b3767683806390718690718381638063706390718690768380637063b16290626532613260328690))).map Grid.toRows)
private def box12112_5_gram187_run0 : Option (Grid 12) := box12112_5_gram187_run0Rows.map Grid.ofRows
private theorem box12112_5_gram187_run0_eq : (box12112_5_gram185_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b2637263b372936265327132513253867683b26372638690b3767683806390718690718381638063706390718690768380637063b16290626532613260328690)) = box12112_5_gram187_run0 := by decide +kernel

private def box12112_5_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram187_run0.bind (run row12112Orientation.signs 5 0x21b7b1a5a1949183b563))).map Grid.toRows)
private def box12112_5_gram187_run32 : Option (Grid 12) := box12112_5_gram187_run32Rows.map Grid.ofRows
private theorem box12112_5_gram187_run32_eq : (box12112_5_gram187_run0.bind (run row12112Orientation.signs 5 0x21b7b1a5a1949183b563)) = box12112_5_gram187_run32 := by decide +kernel

private theorem box12112_5_gram187_run : box12112_5_gram185_right.bind (run row12112Orientation.signs 37 0x21b7b1a5a1949183b563b2637263b372936265327132513253867683b26372638690b3767683806390718690718381638063706390718690768380637063b16290626532613260328690) = box12112_5_gram187_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x21b7b1a5a1949183b563b2637263b372936265327132513253867683b26372638690b3767683806390718690718381638063706390718690768380637063b16290626532613260328690 box12112_5_gram187_run0_eq (box12112_5_gram187_run32_eq)

def box12112_5_gram187 : Tree 12 := .close 37 0x21b7b1a5a1949183b563b2637263b372936265327132513253867683b26372638690b3767683806390718690718381638063706390718690768380637063b16290626532613260328690
private theorem box12112_5_gram187_checked : box12112_5_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram185_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram187_run (by decide +kernel)

def box12112_5_gram185 : Tree 12 := .split 18 0x907170327285869292717521768372839183936290628632813251326032927172302130 3 6 (-634304358320) box12112_5_gram186 box12112_5_gram187
private theorem box12112_5_gram185_checked : box12112_5_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram183_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram185_run box12112_5_gram185_left_eq box12112_5_gram185_right_eq box12112_5_gram186_checked box12112_5_gram187_checked

def box12112_5_gram183 : Tree 12 := .split 0 0x0 2 3 (62161555991954) box12112_5_gram184 box12112_5_gram185
private theorem box12112_5_gram183_checked : box12112_5_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram179_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram183_run box12112_5_gram183_left_eq box12112_5_gram183_right_eq box12112_5_gram184_checked box12112_5_gram185_checked

def box12112_5_gram179 : Tree 12 := .split 2 0x72639362 2 8 (-134169114948801) box12112_5_gram180 box12112_5_gram183
private theorem box12112_5_gram179_checked : box12112_5_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram169_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram179_run box12112_5_gram179_left_eq box12112_5_gram179_right_eq box12112_5_gram180_checked box12112_5_gram183_checked

def box12112_5_gram169 : Tree 12 := .split 8 0x92715120728350636532513260322130 3 6 (-12724333488769) box12112_5_gram170 box12112_5_gram179
theorem box12112_5_gram169_checked : box12112_5_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram143_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram169_run box12112_5_gram169_left_eq box12112_5_gram169_right_eq box12112_5_gram170_checked box12112_5_gram179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
