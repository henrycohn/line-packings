module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box19567_7_start : Option (Grid 12) := box19567_7_startRows.map Grid.ofRows
private theorem box19567_7_start_eq : (some (angleStart row19567Pattern row19567Cuts (206373934487043, 206743370393976))) = box19567_7_start := by decide +kernel

private def box19567_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_start.bind (run row19567Orientation.signs 16 0x91a4a1742153213032102153213032102153213032102153213032102153ba71))).map Grid.toRows)
private def box19567_7_gram0_run0 : Option (Grid 12) := box19567_7_gram0_run0Rows.map Grid.ofRows
private theorem box19567_7_gram0_run0_eq : (box19567_7_start.bind (run row19567Orientation.signs 16 0x91a4a1742153213032102153213032102153213032102153213032102153ba71)) = box19567_7_gram0_run0 := by decide +kernel

private theorem box19567_7_gram0_run : box19567_7_start.bind (run row19567Orientation.signs 16 0x91a4a1742153213032102153213032102153213032102153213032102153ba71) = box19567_7_gram0_run0 :=
  box19567_7_gram0_run0_eq

private def box19567_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram0_run0 0 0 3 9 (113944985933378) false).map Grid.toRows)
private def box19567_7_gram0_left : Option (Grid 12) := box19567_7_gram0_leftRows.map Grid.ofRows
private theorem box19567_7_gram0_left_eq : splitChild? row19567Orientation.signs box19567_7_gram0_run0 0 0 3 9 (113944985933378) false = box19567_7_gram0_left := by decide +kernel

private def box19567_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram0_run0 0 0 3 9 (113944985933378) true).map Grid.toRows)
private def box19567_7_gram0_right : Option (Grid 12) := box19567_7_gram0_rightRows.map Grid.ofRows
private theorem box19567_7_gram0_right_eq : splitChild? row19567Orientation.signs box19567_7_gram0_run0 0 0 3 9 (113944985933378) true = box19567_7_gram0_right := by decide +kernel

private def box19567_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram0_left.bind (run row19567Orientation.signs 23 0xa296924343212130321021532130321021536531213032106394a2942153924343212130321043a9215321303210))).map Grid.toRows)
private def box19567_7_gram1_run0 : Option (Grid 12) := box19567_7_gram1_run0Rows.map Grid.ofRows
private theorem box19567_7_gram1_run0_eq : (box19567_7_gram0_left.bind (run row19567Orientation.signs 23 0xa296924343212130321021532130321021536531213032106394a2942153924343212130321043a9215321303210)) = box19567_7_gram1_run0 := by decide +kernel

private theorem box19567_7_gram1_run : box19567_7_gram0_left.bind (run row19567Orientation.signs 23 0xa296924343212130321021532130321021536531213032106394a2942153924343212130321043a9215321303210) = box19567_7_gram1_run0 :=
  box19567_7_gram1_run0_eq

private def box19567_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram1_run0 0 0 3 4 (84953480661311) false).map Grid.toRows)
private def box19567_7_gram1_left : Option (Grid 12) := box19567_7_gram1_leftRows.map Grid.ofRows
private theorem box19567_7_gram1_left_eq : splitChild? row19567Orientation.signs box19567_7_gram1_run0 0 0 3 4 (84953480661311) false = box19567_7_gram1_left := by decide +kernel

private def box19567_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram1_run0 0 0 3 4 (84953480661311) true).map Grid.toRows)
private def box19567_7_gram1_right : Option (Grid 12) := box19567_7_gram1_rightRows.map Grid.ofRows
private theorem box19567_7_gram1_right_eq : splitChild? row19567Orientation.signs box19567_7_gram1_run0 0 0 3 4 (84953480661311) true = box19567_7_gram1_right := by decide +kernel

private def box19567_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram1_left.bind (run row19567Orientation.signs 10 0x5362653253613210215353623210215353626394))).map Grid.toRows)
private def box19567_7_gram2_run0 : Option (Grid 12) := box19567_7_gram2_run0Rows.map Grid.ofRows
private theorem box19567_7_gram2_run0_eq : (box19567_7_gram1_left.bind (run row19567Orientation.signs 10 0x5362653253613210215353623210215353626394)) = box19567_7_gram2_run0 := by decide +kernel

private theorem box19567_7_gram2_run : box19567_7_gram1_left.bind (run row19567Orientation.signs 10 0x5362653253613210215353623210215353626394) = box19567_7_gram2_run0 :=
  box19567_7_gram2_run0_eq

def box19567_7_gram2 : Tree 12 := .close 10 0x5362653253613210215353623210215353626394
private theorem box19567_7_gram2_checked : box19567_7_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box19567_7_gram2_run (by decide +kernel)

private def box19567_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram1_right.bind (run row19567Orientation.signs 8 0x5021213032a9a296a394924393a2a342))).map Grid.toRows)
private def box19567_7_gram3_run0 : Option (Grid 12) := box19567_7_gram3_run0Rows.map Grid.ofRows
private theorem box19567_7_gram3_run0_eq : (box19567_7_gram1_right.bind (run row19567Orientation.signs 8 0x5021213032a9a296a394924393a2a342)) = box19567_7_gram3_run0 := by decide +kernel

private theorem box19567_7_gram3_run : box19567_7_gram1_right.bind (run row19567Orientation.signs 8 0x5021213032a9a296a394924393a2a342) = box19567_7_gram3_run0 :=
  box19567_7_gram3_run0_eq

def box19567_7_gram3 : Tree 12 := .close 8 0x5021213032a9a296a394924393a2a342
private theorem box19567_7_gram3_checked : box19567_7_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_7_gram3_run (by decide +kernel)

def box19567_7_gram1 : Tree 12 := .split 23 0xa296924343212130321021532130321021536531213032106394a2942153924343212130321043a9215321303210 3 4 (84953480661311) box19567_7_gram2 box19567_7_gram3
private theorem box19567_7_gram1_checked : box19567_7_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_7_gram1_run box19567_7_gram1_left_eq box19567_7_gram1_right_eq box19567_7_gram2_checked box19567_7_gram3_checked

private def box19567_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram0_right.bind (run row19567Orientation.signs 10 0x5021823021303210215321303210215321303210))).map Grid.toRows)
private def box19567_7_gram4_run0 : Option (Grid 12) := box19567_7_gram4_run0Rows.map Grid.ofRows
private theorem box19567_7_gram4_run0_eq : (box19567_7_gram0_right.bind (run row19567Orientation.signs 10 0x5021823021303210215321303210215321303210)) = box19567_7_gram4_run0 := by decide +kernel

private theorem box19567_7_gram4_run : box19567_7_gram0_right.bind (run row19567Orientation.signs 10 0x5021823021303210215321303210215321303210) = box19567_7_gram4_run0 :=
  box19567_7_gram4_run0_eq

private def box19567_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram4_run0 0 0 3 4 (116139792878994) false).map Grid.toRows)
private def box19567_7_gram4_left : Option (Grid 12) := box19567_7_gram4_leftRows.map Grid.ofRows
private theorem box19567_7_gram4_left_eq : splitChild? row19567Orientation.signs box19567_7_gram4_run0 0 0 3 4 (116139792878994) false = box19567_7_gram4_left := by decide +kernel

private def box19567_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram4_run0 0 0 3 4 (116139792878994) true).map Grid.toRows)
private def box19567_7_gram4_right : Option (Grid 12) := box19567_7_gram4_rightRows.map Grid.ofRows
private theorem box19567_7_gram4_right_eq : splitChild? row19567Orientation.signs box19567_7_gram4_run0 0 0 3 4 (116139792878994) true = box19567_7_gram4_right := by decide +kernel

private theorem box19567_7_gram5_run : box19567_7_gram4_left.bind (run row19567Orientation.signs 0 0x0) = box19567_7_gram4_left :=
  run_from_zero row19567Orientation.signs 0 box19567_7_gram4_left

private def box19567_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram4_left 0 0 3 9 (160344178163677) false).map Grid.toRows)
private def box19567_7_gram5_left : Option (Grid 12) := box19567_7_gram5_leftRows.map Grid.ofRows
private theorem box19567_7_gram5_left_eq : splitChild? row19567Orientation.signs box19567_7_gram4_left 0 0 3 9 (160344178163677) false = box19567_7_gram5_left := by decide +kernel

private def box19567_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram4_left 0 0 3 9 (160344178163677) true).map Grid.toRows)
private def box19567_7_gram5_right : Option (Grid 12) := box19567_7_gram5_rightRows.map Grid.ofRows
private theorem box19567_7_gram5_right_eq : splitChild? row19567Orientation.signs box19567_7_gram4_left 0 0 3 9 (160344178163677) true = box19567_7_gram5_right := by decide +kernel

private def box19567_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram5_left.bind (run row19567Orientation.signs 1 0x9031))).map Grid.toRows)
private def box19567_7_gram6_run0 : Option (Grid 12) := box19567_7_gram6_run0Rows.map Grid.ofRows
private theorem box19567_7_gram6_run0_eq : (box19567_7_gram5_left.bind (run row19567Orientation.signs 1 0x9031)) = box19567_7_gram6_run0 := by decide +kernel

private theorem box19567_7_gram6_run : box19567_7_gram5_left.bind (run row19567Orientation.signs 1 0x9031) = box19567_7_gram6_run0 :=
  box19567_7_gram6_run0_eq

private def box19567_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram6_run0 0 0 3 4 (70838004121503) false).map Grid.toRows)
private def box19567_7_gram6_left : Option (Grid 12) := box19567_7_gram6_leftRows.map Grid.ofRows
private theorem box19567_7_gram6_left_eq : splitChild? row19567Orientation.signs box19567_7_gram6_run0 0 0 3 4 (70838004121503) false = box19567_7_gram6_left := by decide +kernel

private def box19567_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram6_run0 0 0 3 4 (70838004121503) true).map Grid.toRows)
private def box19567_7_gram6_right : Option (Grid 12) := box19567_7_gram6_rightRows.map Grid.ofRows
private theorem box19567_7_gram6_right_eq : splitChild? row19567Orientation.signs box19567_7_gram6_run0 0 0 3 4 (70838004121503) true = box19567_7_gram6_right := by decide +kernel

private def box19567_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram6_left.bind (run row19567Orientation.signs 8 0x76a4a07374a1a894a394a19484939143))).map Grid.toRows)
private def box19567_7_gram7_run0 : Option (Grid 12) := box19567_7_gram7_run0Rows.map Grid.ofRows
private theorem box19567_7_gram7_run0_eq : (box19567_7_gram6_left.bind (run row19567Orientation.signs 8 0x76a4a07374a1a894a394a19484939143)) = box19567_7_gram7_run0 := by decide +kernel

private theorem box19567_7_gram7_run : box19567_7_gram6_left.bind (run row19567Orientation.signs 8 0x76a4a07374a1a894a394a19484939143) = box19567_7_gram7_run0 :=
  box19567_7_gram7_run0_eq

private def box19567_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram7_run0 0 0 3 9 (137144582048527) false).map Grid.toRows)
private def box19567_7_gram7_left : Option (Grid 12) := box19567_7_gram7_leftRows.map Grid.ofRows
private theorem box19567_7_gram7_left_eq : splitChild? row19567Orientation.signs box19567_7_gram7_run0 0 0 3 9 (137144582048527) false = box19567_7_gram7_left := by decide +kernel

private def box19567_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram7_run0 0 0 3 9 (137144582048527) true).map Grid.toRows)
private def box19567_7_gram7_right : Option (Grid 12) := box19567_7_gram7_rightRows.map Grid.ofRows
private theorem box19567_7_gram7_right_eq : splitChild? row19567Orientation.signs box19567_7_gram7_run0 0 0 3 9 (137144582048527) true = box19567_7_gram7_right := by decide +kernel

private def box19567_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram7_left.bind (run row19567Orientation.signs 29 0x90a7a097a084976497837483a8738761706376a1a89076a474836052503187b3804374a15361b3a78694a3946394a194a0948493819391439043))).map Grid.toRows)
private def box19567_7_gram8_run0 : Option (Grid 12) := box19567_7_gram8_run0Rows.map Grid.ofRows
private theorem box19567_7_gram8_run0_eq : (box19567_7_gram7_left.bind (run row19567Orientation.signs 29 0x90a7a097a084976497837483a8738761706376a1a89076a474836052503187b3804374a15361b3a78694a3946394a194a0948493819391439043)) = box19567_7_gram8_run0 := by decide +kernel

private theorem box19567_7_gram8_run : box19567_7_gram7_left.bind (run row19567Orientation.signs 29 0x90a7a097a084976497837483a8738761706376a1a89076a474836052503187b3804374a15361b3a78694a3946394a194a0948493819391439043) = box19567_7_gram8_run0 :=
  box19567_7_gram8_run0_eq

def box19567_7_gram8 : Tree 12 := .close 29 0x90a7a097a084976497837483a8738761706376a1a89076a474836052503187b3804374a15361b3a78694a3946394a194a0948493819391439043
private theorem box19567_7_gram8_checked : box19567_7_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box19567_7_gram8_run (by decide +kernel)

private def box19567_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram7_right.bind (run row19567Orientation.signs 13 0xa197978397a187619764976376a174a186946394a19481939143))).map Grid.toRows)
private def box19567_7_gram9_run0 : Option (Grid 12) := box19567_7_gram9_run0Rows.map Grid.ofRows
private theorem box19567_7_gram9_run0_eq : (box19567_7_gram7_right.bind (run row19567Orientation.signs 13 0xa197978397a187619764976376a174a186946394a19481939143)) = box19567_7_gram9_run0 := by decide +kernel

private theorem box19567_7_gram9_run : box19567_7_gram7_right.bind (run row19567Orientation.signs 13 0xa197978397a187619764976376a174a186946394a19481939143) = box19567_7_gram9_run0 :=
  box19567_7_gram9_run0_eq

def box19567_7_gram9 : Tree 12 := .close 13 0xa197978397a187619764976376a174a186946394a19481939143
private theorem box19567_7_gram9_checked : box19567_7_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box19567_7_gram9_run (by decide +kernel)

def box19567_7_gram7 : Tree 12 := .split 8 0x76a4a07374a1a894a394a19484939143 3 9 (137144582048527) box19567_7_gram8 box19567_7_gram9
private theorem box19567_7_gram7_checked : box19567_7_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box19567_7_gram7_run box19567_7_gram7_left_eq box19567_7_gram7_right_eq box19567_7_gram8_checked box19567_7_gram9_checked

private def box19567_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram6_right.bind (run row19567Orientation.signs 26 0xa894609480439062849060949062609490626052a04250212130a296a0946094215392436532a03232406394a294924390434031))).map Grid.toRows)
private def box19567_7_gram10_run0 : Option (Grid 12) := box19567_7_gram10_run0Rows.map Grid.ofRows
private theorem box19567_7_gram10_run0_eq : (box19567_7_gram6_right.bind (run row19567Orientation.signs 26 0xa894609480439062849060949062609490626052a04250212130a296a0946094215392436532a03232406394a294924390434031)) = box19567_7_gram10_run0 := by decide +kernel

private theorem box19567_7_gram10_run : box19567_7_gram6_right.bind (run row19567Orientation.signs 26 0xa894609480439062849060949062609490626052a04250212130a296a0946094215392436532a03232406394a294924390434031) = box19567_7_gram10_run0 :=
  box19567_7_gram10_run0_eq

private def box19567_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram10_run0 0 0 3 9 (137144582048527) false).map Grid.toRows)
private def box19567_7_gram10_left : Option (Grid 12) := box19567_7_gram10_leftRows.map Grid.ofRows
private theorem box19567_7_gram10_left_eq : splitChild? row19567Orientation.signs box19567_7_gram10_run0 0 0 3 9 (137144582048527) false = box19567_7_gram10_left := by decide +kernel

private def box19567_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram10_run0 0 0 3 9 (137144582048527) true).map Grid.toRows)
private def box19567_7_gram10_right : Option (Grid 12) := box19567_7_gram10_rightRows.map Grid.ofRows
private theorem box19567_7_gram10_right_eq : splitChild? row19567Orientation.signs box19567_7_gram10_run0 0 0 3 9 (137144582048527) true = box19567_7_gram10_right := by decide +kernel

private def box19567_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram10_left.bind (run row19567Orientation.signs 13 0x1053536250212130321021535362213032102153536253616394))).map Grid.toRows)
private def box19567_7_gram11_run0 : Option (Grid 12) := box19567_7_gram11_run0Rows.map Grid.ofRows
private theorem box19567_7_gram11_run0_eq : (box19567_7_gram10_left.bind (run row19567Orientation.signs 13 0x1053536250212130321021535362213032102153536253616394)) = box19567_7_gram11_run0 := by decide +kernel

private theorem box19567_7_gram11_run : box19567_7_gram10_left.bind (run row19567Orientation.signs 13 0x1053536250212130321021535362213032102153536253616394) = box19567_7_gram11_run0 :=
  box19567_7_gram11_run0_eq

def box19567_7_gram11 : Tree 12 := .close 13 0x1053536250212130321021535362213032102153536253616394
private theorem box19567_7_gram11_checked : box19567_7_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box19567_7_gram11_run (by decide +kernel)

private def box19567_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram10_right.bind (run row19567Orientation.signs 8 0x978370818731a890a394819391439062))).map Grid.toRows)
private def box19567_7_gram12_run0 : Option (Grid 12) := box19567_7_gram12_run0Rows.map Grid.ofRows
private theorem box19567_7_gram12_run0_eq : (box19567_7_gram10_right.bind (run row19567Orientation.signs 8 0x978370818731a890a394819391439062)) = box19567_7_gram12_run0 := by decide +kernel

private theorem box19567_7_gram12_run : box19567_7_gram10_right.bind (run row19567Orientation.signs 8 0x978370818731a890a394819391439062) = box19567_7_gram12_run0 :=
  box19567_7_gram12_run0_eq

private def box19567_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram12_run0 0 0 3 4 (93488898500248) false).map Grid.toRows)
private def box19567_7_gram12_left : Option (Grid 12) := box19567_7_gram12_leftRows.map Grid.ofRows
private theorem box19567_7_gram12_left_eq : splitChild? row19567Orientation.signs box19567_7_gram12_run0 0 0 3 4 (93488898500248) false = box19567_7_gram12_left := by decide +kernel

private def box19567_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram12_run0 0 0 3 4 (93488898500248) true).map Grid.toRows)
private def box19567_7_gram12_right : Option (Grid 12) := box19567_7_gram12_rightRows.map Grid.ofRows
private theorem box19567_7_gram12_right_eq : splitChild? row19567Orientation.signs box19567_7_gram12_run0 0 0 3 4 (93488898500248) true = box19567_7_gram12_right := by decide +kernel

private def box19567_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram12_left.bind (run row19567Orientation.signs 19 0x763276a172a176a072a07230a13070a9a398a0986394a194a094a87390438043a34240313240))).map Grid.toRows)
private def box19567_7_gram13_run0 : Option (Grid 12) := box19567_7_gram13_run0Rows.map Grid.ofRows
private theorem box19567_7_gram13_run0_eq : (box19567_7_gram12_left.bind (run row19567Orientation.signs 19 0x763276a172a176a072a07230a13070a9a398a0986394a194a094a87390438043a34240313240)) = box19567_7_gram13_run0 := by decide +kernel

private theorem box19567_7_gram13_run : box19567_7_gram12_left.bind (run row19567Orientation.signs 19 0x763276a172a176a072a07230a13070a9a398a0986394a194a094a87390438043a34240313240) = box19567_7_gram13_run0 :=
  box19567_7_gram13_run0_eq

def box19567_7_gram13 : Tree 12 := .close 19 0x763276a172a176a072a07230a13070a9a398a0986394a194a094a87390438043a34240313240
private theorem box19567_7_gram13_checked : box19567_7_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box19567_7_gram13_run (by decide +kernel)

private def box19567_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram12_right.bind (run row19567Orientation.signs 10 0xa07370a9a398a094a8739043a342a04242314031))).map Grid.toRows)
private def box19567_7_gram14_run0 : Option (Grid 12) := box19567_7_gram14_run0Rows.map Grid.ofRows
private theorem box19567_7_gram14_run0_eq : (box19567_7_gram12_right.bind (run row19567Orientation.signs 10 0xa07370a9a398a094a8739043a342a04242314031)) = box19567_7_gram14_run0 := by decide +kernel

private theorem box19567_7_gram14_run : box19567_7_gram12_right.bind (run row19567Orientation.signs 10 0xa07370a9a398a094a8739043a342a04242314031) = box19567_7_gram14_run0 :=
  box19567_7_gram14_run0_eq

def box19567_7_gram14 : Tree 12 := .close 10 0xa07370a9a398a094a8739043a342a04242314031
private theorem box19567_7_gram14_checked : box19567_7_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box19567_7_gram14_run (by decide +kernel)

def box19567_7_gram12 : Tree 12 := .split 8 0x978370818731a890a394819391439062 3 4 (93488898500248) box19567_7_gram13 box19567_7_gram14
private theorem box19567_7_gram12_checked : box19567_7_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box19567_7_gram12_run box19567_7_gram12_left_eq box19567_7_gram12_right_eq box19567_7_gram13_checked box19567_7_gram14_checked

def box19567_7_gram10 : Tree 12 := .split 26 0xa894609480439062849060949062609490626052a04250212130a296a0946094215392436532a03232406394a294924390434031 3 9 (137144582048527) box19567_7_gram11 box19567_7_gram12
private theorem box19567_7_gram10_checked : box19567_7_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box19567_7_gram10_run box19567_7_gram10_left_eq box19567_7_gram10_right_eq box19567_7_gram11_checked box19567_7_gram12_checked

def box19567_7_gram6 : Tree 12 := .split 1 0x9031 3 4 (70838004121503) box19567_7_gram7 box19567_7_gram10
private theorem box19567_7_gram6_checked : box19567_7_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box19567_7_gram6_run box19567_7_gram6_left_eq box19567_7_gram6_right_eq box19567_7_gram7_checked box19567_7_gram10_checked

private def box19567_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram5_right.bind (run row19567Orientation.signs 3 0x903181939143))).map Grid.toRows)
private def box19567_7_gram15_run0 : Option (Grid 12) := box19567_7_gram15_run0Rows.map Grid.ofRows
private theorem box19567_7_gram15_run0_eq : (box19567_7_gram5_right.bind (run row19567Orientation.signs 3 0x903181939143)) = box19567_7_gram15_run0 := by decide +kernel

private theorem box19567_7_gram15_run : box19567_7_gram5_right.bind (run row19567Orientation.signs 3 0x903181939143) = box19567_7_gram15_run0 :=
  box19567_7_gram15_run0_eq

private def box19567_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram15_run0 0 0 3 4 (70838004121503) false).map Grid.toRows)
private def box19567_7_gram15_left : Option (Grid 12) := box19567_7_gram15_leftRows.map Grid.ofRows
private theorem box19567_7_gram15_left_eq : splitChild? row19567Orientation.signs box19567_7_gram15_run0 0 0 3 4 (70838004121503) false = box19567_7_gram15_left := by decide +kernel

private def box19567_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram15_run0 0 0 3 4 (70838004121503) true).map Grid.toRows)
private def box19567_7_gram15_right : Option (Grid 12) := box19567_7_gram15_rightRows.map Grid.ofRows
private theorem box19567_7_gram15_right_eq : splitChild? row19567Orientation.signs box19567_7_gram15_run0 0 0 3 4 (70838004121503) true = box19567_7_gram15_right := by decide +kernel

private def box19567_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram15_left.bind (run row19567Orientation.signs 14 0xa197978397a1876186949764978376a174a18490a194914390438431))).map Grid.toRows)
private def box19567_7_gram16_run0 : Option (Grid 12) := box19567_7_gram16_run0Rows.map Grid.ofRows
private theorem box19567_7_gram16_run0_eq : (box19567_7_gram15_left.bind (run row19567Orientation.signs 14 0xa197978397a1876186949764978376a174a18490a194914390438431)) = box19567_7_gram16_run0 := by decide +kernel

private theorem box19567_7_gram16_run : box19567_7_gram15_left.bind (run row19567Orientation.signs 14 0xa197978397a1876186949764978376a174a18490a194914390438431) = box19567_7_gram16_run0 :=
  box19567_7_gram16_run0_eq

def box19567_7_gram16 : Tree 12 := .close 14 0xa197978397a1876186949764978376a174a18490a194914390438431
private theorem box19567_7_gram16_checked : box19567_7_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box19567_7_gram16_run (by decide +kernel)

private def box19567_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram15_right.bind (run row19567Orientation.signs 4 0x21303240a0414031))).map Grid.toRows)
private def box19567_7_gram17_run0 : Option (Grid 12) := box19567_7_gram17_run0Rows.map Grid.ofRows
private theorem box19567_7_gram17_run0_eq : (box19567_7_gram15_right.bind (run row19567Orientation.signs 4 0x21303240a0414031)) = box19567_7_gram17_run0 := by decide +kernel

private theorem box19567_7_gram17_run : box19567_7_gram15_right.bind (run row19567Orientation.signs 4 0x21303240a0414031) = box19567_7_gram17_run0 :=
  box19567_7_gram17_run0_eq

private def box19567_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram17_run0 0 0 3 9 (183543774278826) false).map Grid.toRows)
private def box19567_7_gram17_left : Option (Grid 12) := box19567_7_gram17_leftRows.map Grid.ofRows
private theorem box19567_7_gram17_left_eq : splitChild? row19567Orientation.signs box19567_7_gram17_run0 0 0 3 9 (183543774278826) false = box19567_7_gram17_left := by decide +kernel

private def box19567_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram17_run0 0 0 3 9 (183543774278826) true).map Grid.toRows)
private def box19567_7_gram17_right : Option (Grid 12) := box19567_7_gram17_rightRows.map Grid.ofRows
private theorem box19567_7_gram17_right_eq : splitChild? row19567Orientation.signs box19567_7_gram17_run0 0 0 3 9 (183543774278826) true = box19567_7_gram17_right := by decide +kernel

private def box19567_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram17_left.bind (run row19567Orientation.signs 2 0xa8948493))).map Grid.toRows)
private def box19567_7_gram18_run0 : Option (Grid 12) := box19567_7_gram18_run0Rows.map Grid.ofRows
private theorem box19567_7_gram18_run0_eq : (box19567_7_gram17_left.bind (run row19567Orientation.signs 2 0xa8948493)) = box19567_7_gram18_run0 := by decide +kernel

private theorem box19567_7_gram18_run : box19567_7_gram17_left.bind (run row19567Orientation.signs 2 0xa8948493) = box19567_7_gram18_run0 :=
  box19567_7_gram18_run0_eq

private def box19567_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram18_run0 0 0 3 4 (93488898500248) false).map Grid.toRows)
private def box19567_7_gram18_left : Option (Grid 12) := box19567_7_gram18_leftRows.map Grid.ofRows
private theorem box19567_7_gram18_left_eq : splitChild? row19567Orientation.signs box19567_7_gram18_run0 0 0 3 4 (93488898500248) false = box19567_7_gram18_left := by decide +kernel

private def box19567_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram18_run0 0 0 3 4 (93488898500248) true).map Grid.toRows)
private def box19567_7_gram18_right : Option (Grid 12) := box19567_7_gram18_rightRows.map Grid.ofRows
private theorem box19567_7_gram18_right_eq : splitChild? row19567Orientation.signs box19567_7_gram18_run0 0 0 3 4 (93488898500248) true = box19567_7_gram18_right := by decide +kernel

private def box19567_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram18_left.bind (run row19567Orientation.signs 32 0x80a7a09787b587658694a084976470a39783a873756385436532543276a174a1708175618731a89084908510a3946394a1946194a094914381439043804340313240))).map Grid.toRows)
private def box19567_7_gram19_run0 : Option (Grid 12) := box19567_7_gram19_run0Rows.map Grid.ofRows
private theorem box19567_7_gram19_run0_eq : (box19567_7_gram18_left.bind (run row19567Orientation.signs 32 0x80a7a09787b587658694a084976470a39783a873756385436532543276a174a1708175618731a89084908510a3946394a1946194a094914381439043804340313240)) = box19567_7_gram19_run0 := by decide +kernel

private def box19567_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram19_run0.bind (run row19567Orientation.signs 1 0x80a7))).map Grid.toRows)
private def box19567_7_gram19_run32 : Option (Grid 12) := box19567_7_gram19_run32Rows.map Grid.ofRows
private theorem box19567_7_gram19_run32_eq : (box19567_7_gram19_run0.bind (run row19567Orientation.signs 1 0x80a7)) = box19567_7_gram19_run32 := by decide +kernel

private theorem box19567_7_gram19_run : box19567_7_gram18_left.bind (run row19567Orientation.signs 33 0x80a7a09787b587658694a084976470a39783a873756385436532543276a174a1708175618731a89084908510a3946394a1946194a094914381439043804340313240) = box19567_7_gram19_run32 :=
  run_from_eq row19567Orientation.signs 32 1 0x80a7a09787b587658694a084976470a39783a873756385436532543276a174a1708175618731a89084908510a3946394a1946194a094914381439043804340313240 box19567_7_gram19_run0_eq (box19567_7_gram19_run32_eq)

def box19567_7_gram19 : Tree 12 := .close 33 0x80a7a09787b587658694a084976470a39783a873756385436532543276a174a1708175618731a89084908510a3946394a1946194a094914381439043804340313240
private theorem box19567_7_gram19_checked : box19567_7_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box19567_7_gram19_run (by decide +kernel)

private def box19567_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram18_right.bind (run row19567Orientation.signs 22 0xa197a1949764916497836152653276a1873132402130321076a46394a1946194748391438143214342314031))).map Grid.toRows)
private def box19567_7_gram20_run0 : Option (Grid 12) := box19567_7_gram20_run0Rows.map Grid.ofRows
private theorem box19567_7_gram20_run0_eq : (box19567_7_gram18_right.bind (run row19567Orientation.signs 22 0xa197a1949764916497836152653276a1873132402130321076a46394a1946194748391438143214342314031)) = box19567_7_gram20_run0 := by decide +kernel

private theorem box19567_7_gram20_run : box19567_7_gram18_right.bind (run row19567Orientation.signs 22 0xa197a1949764916497836152653276a1873132402130321076a46394a1946194748391438143214342314031) = box19567_7_gram20_run0 :=
  box19567_7_gram20_run0_eq

def box19567_7_gram20 : Tree 12 := .close 22 0xa197a1949764916497836152653276a1873132402130321076a46394a1946194748391438143214342314031
private theorem box19567_7_gram20_checked : box19567_7_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box19567_7_gram20_run (by decide +kernel)

def box19567_7_gram18 : Tree 12 := .split 2 0xa8948493 3 4 (93488898500248) box19567_7_gram19 box19567_7_gram20
private theorem box19567_7_gram18_checked : box19567_7_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box19567_7_gram18_run box19567_7_gram18_left_eq box19567_7_gram18_right_eq box19567_7_gram19_checked box19567_7_gram20_checked

private def box19567_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram17_right.bind (run row19567Orientation.signs 9 0x9783a87370818731a894a394849381939143))).map Grid.toRows)
private def box19567_7_gram21_run0 : Option (Grid 12) := box19567_7_gram21_run0Rows.map Grid.ofRows
private theorem box19567_7_gram21_run0_eq : (box19567_7_gram17_right.bind (run row19567Orientation.signs 9 0x9783a87370818731a894a394849381939143)) = box19567_7_gram21_run0 := by decide +kernel

private theorem box19567_7_gram21_run : box19567_7_gram17_right.bind (run row19567Orientation.signs 9 0x9783a87370818731a894a394849381939143) = box19567_7_gram21_run0 :=
  box19567_7_gram21_run0_eq

private def box19567_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram21_run0 0 0 3 4 (93488898500248) false).map Grid.toRows)
private def box19567_7_gram21_left : Option (Grid 12) := box19567_7_gram21_leftRows.map Grid.ofRows
private theorem box19567_7_gram21_left_eq : splitChild? row19567Orientation.signs box19567_7_gram21_run0 0 0 3 4 (93488898500248) false = box19567_7_gram21_left := by decide +kernel

private def box19567_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram21_run0 0 0 3 4 (93488898500248) true).map Grid.toRows)
private def box19567_7_gram21_right : Option (Grid 12) := box19567_7_gram21_rightRows.map Grid.ofRows
private theorem box19567_7_gram21_right_eq : splitChild? row19567Orientation.signs box19567_7_gram21_run0 0 0 3 4 (93488898500248) true = box19567_7_gram21_right := by decide +kernel

private def box19567_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram21_left.bind (run row19567Orientation.signs 32 0x8671876186a976a971a991a781a7a896876586a48694a1949184a864a873756371638643854381436532543297a176a184908510a3946394a19461949143904380434031))).map Grid.toRows)
private def box19567_7_gram22_run0 : Option (Grid 12) := box19567_7_gram22_run0Rows.map Grid.ofRows
private theorem box19567_7_gram22_run0_eq : (box19567_7_gram21_left.bind (run row19567Orientation.signs 32 0x8671876186a976a971a991a781a7a896876586a48694a1949184a864a873756371638643854381436532543297a176a184908510a3946394a19461949143904380434031)) = box19567_7_gram22_run0 := by decide +kernel

private def box19567_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram22_run0.bind (run row19567Orientation.signs 2 0x86718761))).map Grid.toRows)
private def box19567_7_gram22_run32 : Option (Grid 12) := box19567_7_gram22_run32Rows.map Grid.ofRows
private theorem box19567_7_gram22_run32_eq : (box19567_7_gram22_run0.bind (run row19567Orientation.signs 2 0x86718761)) = box19567_7_gram22_run32 := by decide +kernel

private theorem box19567_7_gram22_run : box19567_7_gram21_left.bind (run row19567Orientation.signs 34 0x8671876186a976a971a991a781a7a896876586a48694a1949184a864a873756371638643854381436532543297a176a184908510a3946394a19461949143904380434031) = box19567_7_gram22_run32 :=
  run_from_eq row19567Orientation.signs 32 2 0x8671876186a976a971a991a781a7a896876586a48694a1949184a864a873756371638643854381436532543297a176a184908510a3946394a19461949143904380434031 box19567_7_gram22_run0_eq (box19567_7_gram22_run32_eq)

def box19567_7_gram22 : Tree 12 := .close 34 0x8671876186a976a971a991a781a7a896876586a48694a1949184a864a873756371638643854381436532543297a176a184908510a3946394a19461949143904380434031
private theorem box19567_7_gram22_checked : box19567_7_gram22.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box19567_7_gram22_run (by decide +kernel)

private def box19567_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram21_right.bind (run row19567Orientation.signs 32 0x72a4a284a264729397837483a873876342638243a3426342743287a176a172a18731423172a0a8908490324021303210a29676a486946394a294a194a09492648493924391438143214390434231403132407430))).map Grid.toRows)
private def box19567_7_gram23_run0 : Option (Grid 12) := box19567_7_gram23_run0Rows.map Grid.ofRows
private theorem box19567_7_gram23_run0_eq : (box19567_7_gram21_right.bind (run row19567Orientation.signs 32 0x72a4a284a264729397837483a873876342638243a3426342743287a176a172a18731423172a0a8908490324021303210a29676a486946394a294a194a09492648493924391438143214390434231403132407430)) = box19567_7_gram23_run0 := by decide +kernel

private def box19567_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram23_run0.bind (run row19567Orientation.signs 10 0x72a4a284a264729397837483a873876342638243))).map Grid.toRows)
private def box19567_7_gram23_run32 : Option (Grid 12) := box19567_7_gram23_run32Rows.map Grid.ofRows
private theorem box19567_7_gram23_run32_eq : (box19567_7_gram23_run0.bind (run row19567Orientation.signs 10 0x72a4a284a264729397837483a873876342638243)) = box19567_7_gram23_run32 := by decide +kernel

private theorem box19567_7_gram23_run : box19567_7_gram21_right.bind (run row19567Orientation.signs 42 0x72a4a284a264729397837483a873876342638243a3426342743287a176a172a18731423172a0a8908490324021303210a29676a486946394a294a194a09492648493924391438143214390434231403132407430) = box19567_7_gram23_run32 :=
  run_from_eq row19567Orientation.signs 32 10 0x72a4a284a264729397837483a873876342638243a3426342743287a176a172a18731423172a0a8908490324021303210a29676a486946394a294a194a09492648493924391438143214390434231403132407430 box19567_7_gram23_run0_eq (box19567_7_gram23_run32_eq)

def box19567_7_gram23 : Tree 12 := .close 42 0x72a4a284a264729397837483a873876342638243a3426342743287a176a172a18731423172a0a8908490324021303210a29676a486946394a294a194a09492648493924391438143214390434231403132407430
private theorem box19567_7_gram23_checked : box19567_7_gram23.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box19567_7_gram23_run (by decide +kernel)

def box19567_7_gram21 : Tree 12 := .split 9 0x9783a87370818731a894a394849381939143 3 4 (93488898500248) box19567_7_gram22 box19567_7_gram23
private theorem box19567_7_gram21_checked : box19567_7_gram21.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box19567_7_gram21_run box19567_7_gram21_left_eq box19567_7_gram21_right_eq box19567_7_gram22_checked box19567_7_gram23_checked

def box19567_7_gram17 : Tree 12 := .split 4 0x21303240a0414031 3 9 (183543774278826) box19567_7_gram18 box19567_7_gram21
private theorem box19567_7_gram17_checked : box19567_7_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box19567_7_gram17_run box19567_7_gram17_left_eq box19567_7_gram17_right_eq box19567_7_gram18_checked box19567_7_gram21_checked

def box19567_7_gram15 : Tree 12 := .split 3 0x903181939143 3 4 (70838004121503) box19567_7_gram16 box19567_7_gram17
private theorem box19567_7_gram15_checked : box19567_7_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box19567_7_gram15_run box19567_7_gram15_left_eq box19567_7_gram15_right_eq box19567_7_gram16_checked box19567_7_gram17_checked

def box19567_7_gram5 : Tree 12 := .split 0 0x0 3 9 (160344178163677) box19567_7_gram6 box19567_7_gram15
private theorem box19567_7_gram5_checked : box19567_7_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box19567_7_gram5_run box19567_7_gram5_left_eq box19567_7_gram5_right_eq box19567_7_gram6_checked box19567_7_gram15_checked

private theorem box19567_7_gram24_run : box19567_7_gram4_right.bind (run row19567Orientation.signs 0 0x0) = box19567_7_gram4_right :=
  run_from_zero row19567Orientation.signs 0 box19567_7_gram4_right

private def box19567_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram4_right 0 0 3 9 (160344178163677) false).map Grid.toRows)
private def box19567_7_gram24_left : Option (Grid 12) := box19567_7_gram24_leftRows.map Grid.ofRows
private theorem box19567_7_gram24_left_eq : splitChild? row19567Orientation.signs box19567_7_gram4_right 0 0 3 9 (160344178163677) false = box19567_7_gram24_left := by decide +kernel

private def box19567_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram4_right 0 0 3 9 (160344178163677) true).map Grid.toRows)
private def box19567_7_gram24_right : Option (Grid 12) := box19567_7_gram24_rightRows.map Grid.ofRows
private theorem box19567_7_gram24_right_eq : splitChild? row19567Orientation.signs box19567_7_gram4_right 0 0 3 9 (160344178163677) true = box19567_7_gram24_right := by decide +kernel

private def box19567_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram24_left.bind (run row19567Orientation.signs 32 0xa983a8738753854393a25362a34263425432324142314321a8902130324121303210215363205310a894906250626042849090a260a2a042a296a29492649243a0434231403143a9))).map Grid.toRows)
private def box19567_7_gram25_run0 : Option (Grid 12) := box19567_7_gram25_run0Rows.map Grid.ofRows
private theorem box19567_7_gram25_run0_eq : (box19567_7_gram24_left.bind (run row19567Orientation.signs 32 0xa983a8738753854393a25362a34263425432324142314321a8902130324121303210215363205310a894906250626042849090a260a2a042a296a29492649243a0434231403143a9)) = box19567_7_gram25_run0 := by decide +kernel

private def box19567_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram25_run0.bind (run row19567Orientation.signs 4 0xa983a87387538543))).map Grid.toRows)
private def box19567_7_gram25_run32 : Option (Grid 12) := box19567_7_gram25_run32Rows.map Grid.ofRows
private theorem box19567_7_gram25_run32_eq : (box19567_7_gram25_run0.bind (run row19567Orientation.signs 4 0xa983a87387538543)) = box19567_7_gram25_run32 := by decide +kernel

private theorem box19567_7_gram25_run : box19567_7_gram24_left.bind (run row19567Orientation.signs 36 0xa983a8738753854393a25362a34263425432324142314321a8902130324121303210215363205310a894906250626042849090a260a2a042a296a29492649243a0434231403143a9) = box19567_7_gram25_run32 :=
  run_from_eq row19567Orientation.signs 32 4 0xa983a8738753854393a25362a34263425432324142314321a8902130324121303210215363205310a894906250626042849090a260a2a042a296a29492649243a0434231403143a9 box19567_7_gram25_run0_eq (box19567_7_gram25_run32_eq)

def box19567_7_gram25 : Tree 12 := .close 36 0xa983a8738753854393a25362a34263425432324142314321a8902130324121303210215363205310a894906250626042849090a260a2a042a296a29492649243a0434231403143a9
private theorem box19567_7_gram25_checked : box19567_7_gram25.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box19567_7_gram25_run (by decide +kernel)

private theorem box19567_7_gram26_run : box19567_7_gram24_right.bind (run row19567Orientation.signs 0 0x0) = box19567_7_gram24_right :=
  run_from_zero row19567Orientation.signs 0 box19567_7_gram24_right

private def box19567_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram24_right 0 0 3 4 (157723401840563) false).map Grid.toRows)
private def box19567_7_gram26_left : Option (Grid 12) := box19567_7_gram26_leftRows.map Grid.ofRows
private theorem box19567_7_gram26_left_eq : splitChild? row19567Orientation.signs box19567_7_gram24_right 0 0 3 4 (157723401840563) false = box19567_7_gram26_left := by decide +kernel

private def box19567_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_7_gram24_right 0 0 3 4 (157723401840563) true).map Grid.toRows)
private def box19567_7_gram26_right : Option (Grid 12) := box19567_7_gram26_rightRows.map Grid.ofRows
private theorem box19567_7_gram26_right_eq : splitChild? row19567Orientation.signs box19567_7_gram24_right 0 0 3 4 (157723401840563) true = box19567_7_gram26_right := by decide +kernel

private def box19567_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram26_left.bind (run row19567Orientation.signs 26 0xa983a87387538543a89293625362a34263425432324142314321824021303210a8946394a2949264849392432143324142314321))).map Grid.toRows)
private def box19567_7_gram27_run0 : Option (Grid 12) := box19567_7_gram27_run0Rows.map Grid.ofRows
private theorem box19567_7_gram27_run0_eq : (box19567_7_gram26_left.bind (run row19567Orientation.signs 26 0xa983a87387538543a89293625362a34263425432324142314321824021303210a8946394a2949264849392432143324142314321)) = box19567_7_gram27_run0 := by decide +kernel

private theorem box19567_7_gram27_run : box19567_7_gram26_left.bind (run row19567Orientation.signs 26 0xa983a87387538543a89293625362a34263425432324142314321824021303210a8946394a2949264849392432143324142314321) = box19567_7_gram27_run0 :=
  box19567_7_gram27_run0_eq

def box19567_7_gram27 : Tree 12 := .close 26 0xa983a87387538543a89293625362a34263425432324142314321824021303210a8946394a2949264849392432143324142314321
private theorem box19567_7_gram27_checked : box19567_7_gram27.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box19567_7_gram27_run (by decide +kernel)

private def box19567_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_7_gram26_right.bind (run row19567Orientation.signs 2 0x41734321))).map Grid.toRows)
private def box19567_7_gram28_run0 : Option (Grid 12) := box19567_7_gram28_run0Rows.map Grid.ofRows
private theorem box19567_7_gram28_run0_eq : (box19567_7_gram26_right.bind (run row19567Orientation.signs 2 0x41734321)) = box19567_7_gram28_run0 := by decide +kernel

private theorem box19567_7_gram28_run : box19567_7_gram26_right.bind (run row19567Orientation.signs 2 0x41734321) = box19567_7_gram28_run0 :=
  box19567_7_gram28_run0_eq

def box19567_7_gram28 : Tree 12 := .close 2 0x41734321
private theorem box19567_7_gram28_checked : box19567_7_gram28.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box19567_7_gram28_run (by decide +kernel)

def box19567_7_gram26 : Tree 12 := .split 0 0x0 3 4 (157723401840563) box19567_7_gram27 box19567_7_gram28
private theorem box19567_7_gram26_checked : box19567_7_gram26.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box19567_7_gram26_run box19567_7_gram26_left_eq box19567_7_gram26_right_eq box19567_7_gram27_checked box19567_7_gram28_checked

def box19567_7_gram24 : Tree 12 := .split 0 0x0 3 9 (160344178163677) box19567_7_gram25 box19567_7_gram26
private theorem box19567_7_gram24_checked : box19567_7_gram24.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box19567_7_gram24_run box19567_7_gram24_left_eq box19567_7_gram24_right_eq box19567_7_gram25_checked box19567_7_gram26_checked

def box19567_7_gram4 : Tree 12 := .split 10 0x5021823021303210215321303210215321303210 3 4 (116139792878994) box19567_7_gram5 box19567_7_gram24
private theorem box19567_7_gram4_checked : box19567_7_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_7_gram4_run box19567_7_gram4_left_eq box19567_7_gram4_right_eq box19567_7_gram5_checked box19567_7_gram24_checked

def box19567_7_gram0 : Tree 12 := .split 16 0x91a4a1742153213032102153213032102153213032102153213032102153ba71 3 9 (113944985933378) box19567_7_gram1 box19567_7_gram4
private theorem box19567_7_gram0_checked : box19567_7_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_7_start = true :=
  Tree.checkToFrom_split_eq box19567_7_gram0_run box19567_7_gram0_left_eq box19567_7_gram0_right_eq box19567_7_gram1_checked box19567_7_gram4_checked

def box19567_7 : CoherenceTree 12 := .box box19567_7_gram0

theorem box19567_7_checked : box19567_7.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box19567_7_gram0)
    box19567_7_start_eq box19567_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
