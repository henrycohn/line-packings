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
private def box12112_5_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram280_right.bind (run row12112Orientation.signs 20 0x21303210728391722130321021303210213032106130213032107283425365826032823172302130))).map Grid.toRows)
private def box12112_5_gram362_run0 : Option (Grid 12) := box12112_5_gram362_run0Rows.map Grid.ofRows
private theorem box12112_5_gram362_run0_eq : (box12112_5_gram280_right.bind (run row12112Orientation.signs 20 0x21303210728391722130321021303210213032106130213032107283425365826032823172302130)) = box12112_5_gram362_run0 := by decide +kernel

private theorem box12112_5_gram362_run : box12112_5_gram280_right.bind (run row12112Orientation.signs 20 0x21303210728391722130321021303210213032106130213032107283425365826032823172302130) = box12112_5_gram362_run0 :=
  box12112_5_gram362_run0_eq

private def box12112_5_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram362_run0 0 0 3 6 (59815841293924) false).map Grid.toRows)
private def box12112_5_gram362_left : Option (Grid 12) := box12112_5_gram362_leftRows.map Grid.ofRows
private theorem box12112_5_gram362_left_eq : splitChild? row12112Orientation.signs box12112_5_gram362_run0 0 0 3 6 (59815841293924) false = box12112_5_gram362_left := by decide +kernel

private def box12112_5_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram362_run0 0 0 3 6 (59815841293924) true).map Grid.toRows)
private def box12112_5_gram362_right : Option (Grid 12) := box12112_5_gram362_rightRows.map Grid.ofRows
private theorem box12112_5_gram362_right_eq : splitChild? row12112Orientation.signs box12112_5_gram362_run0 0 0 3 6 (59815841293924) true = box12112_5_gram362_right := by decide +kernel

private def box12112_5_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram362_left.bind (run row12112Orientation.signs 5 0x75215132516265326132))).map Grid.toRows)
private def box12112_5_gram363_run0 : Option (Grid 12) := box12112_5_gram363_run0Rows.map Grid.ofRows
private theorem box12112_5_gram363_run0_eq : (box12112_5_gram362_left.bind (run row12112Orientation.signs 5 0x75215132516265326132)) = box12112_5_gram363_run0 := by decide +kernel

private theorem box12112_5_gram363_run : box12112_5_gram362_left.bind (run row12112Orientation.signs 5 0x75215132516265326132) = box12112_5_gram363_run0 :=
  box12112_5_gram363_run0_eq

private def box12112_5_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram363_run0 0 0 3 6 (35635783033026) false).map Grid.toRows)
private def box12112_5_gram363_left : Option (Grid 12) := box12112_5_gram363_leftRows.map Grid.ofRows
private theorem box12112_5_gram363_left_eq : splitChild? row12112Orientation.signs box12112_5_gram363_run0 0 0 3 6 (35635783033026) false = box12112_5_gram363_left := by decide +kernel

private def box12112_5_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram363_run0 0 0 3 6 (35635783033026) true).map Grid.toRows)
private def box12112_5_gram363_right : Option (Grid 12) := box12112_5_gram363_rightRows.map Grid.ofRows
private theorem box12112_5_gram363_right_eq : splitChild? row12112Orientation.signs box12112_5_gram363_run0 0 0 3 6 (35635783033026) true = box12112_5_gram363_right := by decide +kernel

private def box12112_5_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram363_left.bind (run row12112Orientation.signs 4 0x9362927186326032))).map Grid.toRows)
private def box12112_5_gram364_run0 : Option (Grid 12) := box12112_5_gram364_run0Rows.map Grid.ofRows
private theorem box12112_5_gram364_run0_eq : (box12112_5_gram363_left.bind (run row12112Orientation.signs 4 0x9362927186326032)) = box12112_5_gram364_run0 := by decide +kernel

private theorem box12112_5_gram364_run : box12112_5_gram363_left.bind (run row12112Orientation.signs 4 0x9362927186326032) = box12112_5_gram364_run0 :=
  box12112_5_gram364_run0_eq

private def box12112_5_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram364_run0 0 0 2 8 (-132125867318743) false).map Grid.toRows)
private def box12112_5_gram364_left : Option (Grid 12) := box12112_5_gram364_leftRows.map Grid.ofRows
private theorem box12112_5_gram364_left_eq : splitChild? row12112Orientation.signs box12112_5_gram364_run0 0 0 2 8 (-132125867318743) false = box12112_5_gram364_left := by decide +kernel

private def box12112_5_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram364_run0 0 0 2 8 (-132125867318743) true).map Grid.toRows)
private def box12112_5_gram364_right : Option (Grid 12) := box12112_5_gram364_rightRows.map Grid.ofRows
private theorem box12112_5_gram364_right_eq : splitChild? row12112Orientation.signs box12112_5_gram364_run0 0 0 2 8 (-132125867318743) true = box12112_5_gram364_right := by decide +kernel

private def box12112_5_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram364_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_5_gram365_run0 : Option (Grid 12) := box12112_5_gram365_run0Rows.map Grid.ofRows
private theorem box12112_5_gram365_run0_eq : (box12112_5_gram364_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_5_gram365_run0 := by decide +kernel

private theorem box12112_5_gram365_run : box12112_5_gram364_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_5_gram365_run0 :=
  box12112_5_gram365_run0_eq

def box12112_5_gram365 : Tree 12 := .close 1 0x8032
private theorem box12112_5_gram365_checked : box12112_5_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram364_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram365_run (by decide +kernel)

private def box12112_5_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram364_right.bind (run row12112Orientation.signs 11 0x86907683907170329271903172859183869295828132))).map Grid.toRows)
private def box12112_5_gram366_run0 : Option (Grid 12) := box12112_5_gram366_run0Rows.map Grid.ofRows
private theorem box12112_5_gram366_run0_eq : (box12112_5_gram364_right.bind (run row12112Orientation.signs 11 0x86907683907170329271903172859183869295828132)) = box12112_5_gram366_run0 := by decide +kernel

private theorem box12112_5_gram366_run : box12112_5_gram364_right.bind (run row12112Orientation.signs 11 0x86907683907170329271903172859183869295828132) = box12112_5_gram366_run0 :=
  box12112_5_gram366_run0_eq

private def box12112_5_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram366_run0 0 0 3 6 (23545753902577) false).map Grid.toRows)
private def box12112_5_gram366_left : Option (Grid 12) := box12112_5_gram366_leftRows.map Grid.ofRows
private theorem box12112_5_gram366_left_eq : splitChild? row12112Orientation.signs box12112_5_gram366_run0 0 0 3 6 (23545753902577) false = box12112_5_gram366_left := by decide +kernel

private def box12112_5_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram366_run0 0 0 3 6 (23545753902577) true).map Grid.toRows)
private def box12112_5_gram366_right : Option (Grid 12) := box12112_5_gram366_rightRows.map Grid.ofRows
private theorem box12112_5_gram366_right_eq : splitChild? row12112Orientation.signs box12112_5_gram366_run0 0 0 3 6 (23545753902577) true = box12112_5_gram366_right := by decide +kernel

private def box12112_5_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram366_left.bind (run row12112Orientation.signs 26 0x61946480806384914031869091838063936290524391927190718690928691837063506365829562936286327632653261326032))).map Grid.toRows)
private def box12112_5_gram367_run0 : Option (Grid 12) := box12112_5_gram367_run0Rows.map Grid.ofRows
private theorem box12112_5_gram367_run0_eq : (box12112_5_gram366_left.bind (run row12112Orientation.signs 26 0x61946480806384914031869091838063936290524391927190718690928691837063506365829562936286327632653261326032)) = box12112_5_gram367_run0 := by decide +kernel

private theorem box12112_5_gram367_run : box12112_5_gram366_left.bind (run row12112Orientation.signs 26 0x61946480806384914031869091838063936290524391927190718690928691837063506365829562936286327632653261326032) = box12112_5_gram367_run0 :=
  box12112_5_gram367_run0_eq

def box12112_5_gram367 : Tree 12 := .close 26 0x61946480806384914031869091838063936290524391927190718690928691837063506365829562936286327632653261326032
private theorem box12112_5_gram367_checked : box12112_5_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram366_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram367_run (by decide +kernel)

private def box12112_5_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram366_right.bind (run row12112Orientation.signs 32 0x619464304321429692864391869064809183816380639071903186906194918371838163806386906480619480638690648080639071403186907063439190717683918370639362906261326032))).map Grid.toRows)
private def box12112_5_gram368_run0 : Option (Grid 12) := box12112_5_gram368_run0Rows.map Grid.ofRows
private theorem box12112_5_gram368_run0_eq : (box12112_5_gram366_right.bind (run row12112Orientation.signs 32 0x619464304321429692864391869064809183816380639071903186906194918371838163806386906480619480638690648080639071403186907063439190717683918370639362906261326032)) = box12112_5_gram368_run0 := by decide +kernel

private def box12112_5_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram368_run0.bind (run row12112Orientation.signs 7 0x6194643043214296928643918690))).map Grid.toRows)
private def box12112_5_gram368_run32 : Option (Grid 12) := box12112_5_gram368_run32Rows.map Grid.ofRows
private theorem box12112_5_gram368_run32_eq : (box12112_5_gram368_run0.bind (run row12112Orientation.signs 7 0x6194643043214296928643918690)) = box12112_5_gram368_run32 := by decide +kernel

private theorem box12112_5_gram368_run : box12112_5_gram366_right.bind (run row12112Orientation.signs 39 0x619464304321429692864391869064809183816380639071903186906194918371838163806386906480619480638690648080639071403186907063439190717683918370639362906261326032) = box12112_5_gram368_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x619464304321429692864391869064809183816380639071903186906194918371838163806386906480619480638690648080639071403186907063439190717683918370639362906261326032 box12112_5_gram368_run0_eq (box12112_5_gram368_run32_eq)

def box12112_5_gram368 : Tree 12 := .close 39 0x619464304321429692864391869064809183816380639071903186906194918371838163806386906480619480638690648080639071403186907063439190717683918370639362906261326032
private theorem box12112_5_gram368_checked : box12112_5_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram368_run (by decide +kernel)

def box12112_5_gram366 : Tree 12 := .split 11 0x86907683907170329271903172859183869295828132 3 6 (23545753902577) box12112_5_gram367 box12112_5_gram368
private theorem box12112_5_gram366_checked : box12112_5_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram364_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram366_run box12112_5_gram366_left_eq box12112_5_gram366_right_eq box12112_5_gram367_checked box12112_5_gram368_checked

def box12112_5_gram364 : Tree 12 := .split 4 0x9362927186326032 2 8 (-132125867318743) box12112_5_gram365 box12112_5_gram366
private theorem box12112_5_gram364_checked : box12112_5_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram363_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram364_run box12112_5_gram364_left_eq box12112_5_gram364_right_eq box12112_5_gram365_checked box12112_5_gram366_checked

private def box12112_5_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram363_right.bind (run row12112Orientation.signs 2 0xb1628673))).map Grid.toRows)
private def box12112_5_gram369_run0 : Option (Grid 12) := box12112_5_gram369_run0Rows.map Grid.ofRows
private theorem box12112_5_gram369_run0_eq : (box12112_5_gram363_right.bind (run row12112Orientation.signs 2 0xb1628673)) = box12112_5_gram369_run0 := by decide +kernel

private theorem box12112_5_gram369_run : box12112_5_gram363_right.bind (run row12112Orientation.signs 2 0xb1628673) = box12112_5_gram369_run0 :=
  box12112_5_gram369_run0_eq

private def box12112_5_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram369_run0 0 0 2 8 (-132125867318743) false).map Grid.toRows)
private def box12112_5_gram369_left : Option (Grid 12) := box12112_5_gram369_leftRows.map Grid.ofRows
private theorem box12112_5_gram369_left_eq : splitChild? row12112Orientation.signs box12112_5_gram369_run0 0 0 2 8 (-132125867318743) false = box12112_5_gram369_left := by decide +kernel

private def box12112_5_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram369_run0 0 0 2 8 (-132125867318743) true).map Grid.toRows)
private def box12112_5_gram369_right : Option (Grid 12) := box12112_5_gram369_rightRows.map Grid.ofRows
private theorem box12112_5_gram369_right_eq : splitChild? row12112Orientation.signs box12112_5_gram369_run0 0 0 2 8 (-132125867318743) true = box12112_5_gram369_right := by decide +kernel

private def box12112_5_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram369_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_5_gram370_run0 : Option (Grid 12) := box12112_5_gram370_run0Rows.map Grid.ofRows
private theorem box12112_5_gram370_run0_eq : (box12112_5_gram369_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_5_gram370_run0 := by decide +kernel

private theorem box12112_5_gram370_run : box12112_5_gram369_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_5_gram370_run0 :=
  box12112_5_gram370_run0_eq

def box12112_5_gram370 : Tree 12 := .close 1 0x8032
private theorem box12112_5_gram370_checked : box12112_5_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram369_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram370_run (by decide +kernel)

private def box12112_5_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram369_right.bind (run row12112Orientation.signs 3 0x927172858132))).map Grid.toRows)
private def box12112_5_gram371_run0 : Option (Grid 12) := box12112_5_gram371_run0Rows.map Grid.ofRows
private theorem box12112_5_gram371_run0_eq : (box12112_5_gram369_right.bind (run row12112Orientation.signs 3 0x927172858132)) = box12112_5_gram371_run0 := by decide +kernel

private theorem box12112_5_gram371_run : box12112_5_gram369_right.bind (run row12112Orientation.signs 3 0x927172858132) = box12112_5_gram371_run0 :=
  box12112_5_gram371_run0_eq

private def box12112_5_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram371_run0 0 0 3 6 (47725812163475) false).map Grid.toRows)
private def box12112_5_gram371_left : Option (Grid 12) := box12112_5_gram371_leftRows.map Grid.ofRows
private theorem box12112_5_gram371_left_eq : splitChild? row12112Orientation.signs box12112_5_gram371_run0 0 0 3 6 (47725812163475) false = box12112_5_gram371_left := by decide +kernel

private def box12112_5_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram371_run0 0 0 3 6 (47725812163475) true).map Grid.toRows)
private def box12112_5_gram371_right : Option (Grid 12) := box12112_5_gram371_rightRows.map Grid.ofRows
private theorem box12112_5_gram371_right_eq : splitChild? row12112Orientation.signs box12112_5_gram371_run0 0 0 3 6 (47725812163475) true = box12112_5_gram371_right := by decide +kernel

private def box12112_5_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram371_left.bind (run row12112Orientation.signs 29 0xb2638063b3728690b2638063b3728690b2638063b37240318690b263b37243919071b26370639362927176839183936290628632653261326032))).map Grid.toRows)
private def box12112_5_gram372_run0 : Option (Grid 12) := box12112_5_gram372_run0Rows.map Grid.ofRows
private theorem box12112_5_gram372_run0_eq : (box12112_5_gram371_left.bind (run row12112Orientation.signs 29 0xb2638063b3728690b2638063b3728690b2638063b37240318690b263b37243919071b26370639362927176839183936290628632653261326032)) = box12112_5_gram372_run0 := by decide +kernel

private theorem box12112_5_gram372_run : box12112_5_gram371_left.bind (run row12112Orientation.signs 29 0xb2638063b3728690b2638063b3728690b2638063b37240318690b263b37243919071b26370639362927176839183936290628632653261326032) = box12112_5_gram372_run0 :=
  box12112_5_gram372_run0_eq

private def box12112_5_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram372_run0 0 0 2 8 (-121359645148687) false).map Grid.toRows)
private def box12112_5_gram372_left : Option (Grid 12) := box12112_5_gram372_leftRows.map Grid.ofRows
private theorem box12112_5_gram372_left_eq : splitChild? row12112Orientation.signs box12112_5_gram372_run0 0 0 2 8 (-121359645148687) false = box12112_5_gram372_left := by decide +kernel

private def box12112_5_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram372_run0 0 0 2 8 (-121359645148687) true).map Grid.toRows)
private def box12112_5_gram372_right : Option (Grid 12) := box12112_5_gram372_rightRows.map Grid.ofRows
private theorem box12112_5_gram372_right_eq : splitChild? row12112Orientation.signs box12112_5_gram372_run0 0 0 2 8 (-121359645148687) true = box12112_5_gram372_right := by decide +kernel

private def box12112_5_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram372_left.bind (run row12112Orientation.signs 9 0x306161988196619491838632813286906480))).map Grid.toRows)
private def box12112_5_gram373_run0 : Option (Grid 12) := box12112_5_gram373_run0Rows.map Grid.ofRows
private theorem box12112_5_gram373_run0_eq : (box12112_5_gram372_left.bind (run row12112Orientation.signs 9 0x306161988196619491838632813286906480)) = box12112_5_gram373_run0 := by decide +kernel

private theorem box12112_5_gram373_run : box12112_5_gram372_left.bind (run row12112Orientation.signs 9 0x306161988196619491838632813286906480) = box12112_5_gram373_run0 :=
  box12112_5_gram373_run0_eq

def box12112_5_gram373 : Tree 12 := .close 9 0x306161988196619491838632813286906480
private theorem box12112_5_gram373_checked : box12112_5_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram372_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram373_run (by decide +kernel)

private def box12112_5_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram372_right.bind (run row12112Orientation.signs 32 0x916464b3b46364536582b372b3424251432186904230421054bab563b263806340636582b372b4329071403143218690429672857183b2638163b3724391907175216480619491837183b26381638063b3728690648042106194b2638063b372403186906480b2638063b372439140318690b2638063b3729362439192719071869072859183b2638063b37281328690))).map Grid.toRows)
private def box12112_5_gram374_run0 : Option (Grid 12) := box12112_5_gram374_run0Rows.map Grid.ofRows
private theorem box12112_5_gram374_run0_eq : (box12112_5_gram372_right.bind (run row12112Orientation.signs 32 0x916464b3b46364536582b372b3424251432186904230421054bab563b263806340636582b372b4329071403143218690429672857183b2638163b3724391907175216480619491837183b26381638063b3728690648042106194b2638063b372403186906480b2638063b372439140318690b2638063b3729362439192719071869072859183b2638063b37281328690)) = box12112_5_gram374_run0 := by decide +kernel

private def box12112_5_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram374_run0.bind (run row12112Orientation.signs 32 0x916464b3b46364536582b372b3424251432186904230421054bab563b263806340636582b372b4329071403143218690429672857183b2638163b3724391907175216480619491837183b26381638063))).map Grid.toRows)
private def box12112_5_gram374_run32 : Option (Grid 12) := box12112_5_gram374_run32Rows.map Grid.ofRows
private theorem box12112_5_gram374_run32_eq : (box12112_5_gram374_run0.bind (run row12112Orientation.signs 32 0x916464b3b46364536582b372b3424251432186904230421054bab563b263806340636582b372b4329071403143218690429672857183b2638163b3724391907175216480619491837183b26381638063)) = box12112_5_gram374_run32 := by decide +kernel

private def box12112_5_gram374_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram374_run32.bind (run row12112Orientation.signs 8 0x916464b3b46364536582b372b3424251))).map Grid.toRows)
private def box12112_5_gram374_run64 : Option (Grid 12) := box12112_5_gram374_run64Rows.map Grid.ofRows
private theorem box12112_5_gram374_run64_eq : (box12112_5_gram374_run32.bind (run row12112Orientation.signs 8 0x916464b3b46364536582b372b3424251)) = box12112_5_gram374_run64 := by decide +kernel

private theorem box12112_5_gram374_run : box12112_5_gram372_right.bind (run row12112Orientation.signs 72 0x916464b3b46364536582b372b3424251432186904230421054bab563b263806340636582b372b4329071403143218690429672857183b2638163b3724391907175216480619491837183b26381638063b3728690648042106194b2638063b372403186906480b2638063b372439140318690b2638063b3729362439192719071869072859183b2638063b37281328690) = box12112_5_gram374_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0x916464b3b46364536582b372b3424251432186904230421054bab563b263806340636582b372b4329071403143218690429672857183b2638163b3724391907175216480619491837183b26381638063b3728690648042106194b2638063b372403186906480b2638063b372439140318690b2638063b3729362439192719071869072859183b2638063b37281328690 box12112_5_gram374_run0_eq (run_from_eq row12112Orientation.signs 32 8 0x916464b3b46364536582b372b3424251432186904230421054bab563b263806340636582b372b4329071403143218690429672857183b2638163b3724391907175216480619491837183b26381638063 box12112_5_gram374_run32_eq (box12112_5_gram374_run64_eq))

def box12112_5_gram374 : Tree 12 := .close 72 0x916464b3b46364536582b372b3424251432186904230421054bab563b263806340636582b372b4329071403143218690429672857183b2638163b3724391907175216480619491837183b26381638063b3728690648042106194b2638063b372403186906480b2638063b372439140318690b2638063b3729362439192719071869072859183b2638063b37281328690
private theorem box12112_5_gram374_checked : box12112_5_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram372_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram374_run (by decide +kernel)

def box12112_5_gram372 : Tree 12 := .split 29 0xb2638063b3728690b2638063b3728690b2638063b37240318690b263b37243919071b26370639362927176839183936290628632653261326032 2 8 (-121359645148687) box12112_5_gram373 box12112_5_gram374
private theorem box12112_5_gram372_checked : box12112_5_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram371_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram372_run box12112_5_gram372_left_eq box12112_5_gram372_right_eq box12112_5_gram373_checked box12112_5_gram374_checked

private def box12112_5_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram371_right.bind (run row12112Orientation.signs 17 0x64804210b263b372403186909071b2637063b372439176839183b263936290626032))).map Grid.toRows)
private def box12112_5_gram375_run0 : Option (Grid 12) := box12112_5_gram375_run0Rows.map Grid.ofRows
private theorem box12112_5_gram375_run0_eq : (box12112_5_gram371_right.bind (run row12112Orientation.signs 17 0x64804210b263b372403186909071b2637063b372439176839183b263936290626032)) = box12112_5_gram375_run0 := by decide +kernel

private theorem box12112_5_gram375_run : box12112_5_gram371_right.bind (run row12112Orientation.signs 17 0x64804210b263b372403186909071b2637063b372439176839183b263936290626032) = box12112_5_gram375_run0 :=
  box12112_5_gram375_run0_eq

private def box12112_5_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram375_run0 0 0 2 8 (-121359645148687) false).map Grid.toRows)
private def box12112_5_gram375_left : Option (Grid 12) := box12112_5_gram375_leftRows.map Grid.ofRows
private theorem box12112_5_gram375_left_eq : splitChild? row12112Orientation.signs box12112_5_gram375_run0 0 0 2 8 (-121359645148687) false = box12112_5_gram375_left := by decide +kernel

private def box12112_5_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram375_run0 0 0 2 8 (-121359645148687) true).map Grid.toRows)
private def box12112_5_gram375_right : Option (Grid 12) := box12112_5_gram375_rightRows.map Grid.ofRows
private theorem box12112_5_gram375_right_eq : splitChild? row12112Orientation.signs box12112_5_gram375_run0 0 0 2 8 (-121359645148687) true = box12112_5_gram375_right := by decide +kernel

private def box12112_5_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram375_left.bind (run row12112Orientation.signs 21 0xb241b42142104296b263b372b43264324031432142969286b1a4a19472839183b263b372b17286328132))).map Grid.toRows)
private def box12112_5_gram376_run0 : Option (Grid 12) := box12112_5_gram376_run0Rows.map Grid.ofRows
private theorem box12112_5_gram376_run0_eq : (box12112_5_gram375_left.bind (run row12112Orientation.signs 21 0xb241b42142104296b263b372b43264324031432142969286b1a4a19472839183b263b372b17286328132)) = box12112_5_gram376_run0 := by decide +kernel

private theorem box12112_5_gram376_run : box12112_5_gram375_left.bind (run row12112Orientation.signs 21 0xb241b42142104296b263b372b43264324031432142969286b1a4a19472839183b263b372b17286328132) = box12112_5_gram376_run0 :=
  box12112_5_gram376_run0_eq

def box12112_5_gram376 : Tree 12 := .close 21 0xb241b42142104296b263b372b43264324031432142969286b1a4a19472839183b263b372b17286328132
private theorem box12112_5_gram376_checked : box12112_5_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram375_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram376_run (by decide +kernel)

private def box12112_5_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram375_right.bind (run row12112Orientation.signs 14 0xb263b3726480b263b372403143919362927172859183b263b3728132))).map Grid.toRows)
private def box12112_5_gram377_run0 : Option (Grid 12) := box12112_5_gram377_run0Rows.map Grid.ofRows
private theorem box12112_5_gram377_run0_eq : (box12112_5_gram375_right.bind (run row12112Orientation.signs 14 0xb263b3726480b263b372403143919362927172859183b263b3728132)) = box12112_5_gram377_run0 := by decide +kernel

private theorem box12112_5_gram377_run : box12112_5_gram375_right.bind (run row12112Orientation.signs 14 0xb263b3726480b263b372403143919362927172859183b263b3728132) = box12112_5_gram377_run0 :=
  box12112_5_gram377_run0_eq

private def box12112_5_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram377_run0 0 0 2 3 (87844140966599) false).map Grid.toRows)
private def box12112_5_gram377_left : Option (Grid 12) := box12112_5_gram377_leftRows.map Grid.ofRows
private theorem box12112_5_gram377_left_eq : splitChild? row12112Orientation.signs box12112_5_gram377_run0 0 0 2 3 (87844140966599) false = box12112_5_gram377_left := by decide +kernel

private def box12112_5_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram377_run0 0 0 2 3 (87844140966599) true).map Grid.toRows)
private def box12112_5_gram377_right : Option (Grid 12) := box12112_5_gram377_rightRows.map Grid.ofRows
private theorem box12112_5_gram377_right_eq : splitChild? row12112Orientation.signs box12112_5_gram377_run0 0 0 2 3 (87844140966599) true = box12112_5_gram377_right := by decide +kernel

private def box12112_5_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram377_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b172936265325132))).map Grid.toRows)
private def box12112_5_gram378_run0 : Option (Grid 12) := box12112_5_gram378_run0Rows.map Grid.ofRows
private theorem box12112_5_gram378_run0_eq : (box12112_5_gram377_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b172936265325132)) = box12112_5_gram378_run0 := by decide +kernel

private theorem box12112_5_gram378_run : box12112_5_gram377_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b172936265325132) = box12112_5_gram378_run0 :=
  box12112_5_gram378_run0_eq

def box12112_5_gram378 : Tree 12 := .close 14 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b172936265325132
private theorem box12112_5_gram378_checked : box12112_5_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram377_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram378_run (by decide +kernel)

private def box12112_5_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram377_right.bind (run row12112Orientation.signs 22 0x42b34293b263426343b2b3729362b432643243212130421032104296928672857283b263b372863275212130))).map Grid.toRows)
private def box12112_5_gram379_run0 : Option (Grid 12) := box12112_5_gram379_run0Rows.map Grid.ofRows
private theorem box12112_5_gram379_run0_eq : (box12112_5_gram377_right.bind (run row12112Orientation.signs 22 0x42b34293b263426343b2b3729362b432643243212130421032104296928672857283b263b372863275212130)) = box12112_5_gram379_run0 := by decide +kernel

private theorem box12112_5_gram379_run : box12112_5_gram377_right.bind (run row12112Orientation.signs 22 0x42b34293b263426343b2b3729362b432643243212130421032104296928672857283b263b372863275212130) = box12112_5_gram379_run0 :=
  box12112_5_gram379_run0_eq

def box12112_5_gram379 : Tree 12 := .close 22 0x42b34293b263426343b2b3729362b432643243212130421032104296928672857283b263b372863275212130
private theorem box12112_5_gram379_checked : box12112_5_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram377_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram379_run (by decide +kernel)

def box12112_5_gram377 : Tree 12 := .split 14 0xb263b3726480b263b372403143919362927172859183b263b3728132 2 3 (87844140966599) box12112_5_gram378 box12112_5_gram379
private theorem box12112_5_gram377_checked : box12112_5_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram375_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram377_run box12112_5_gram377_left_eq box12112_5_gram377_right_eq box12112_5_gram378_checked box12112_5_gram379_checked

def box12112_5_gram375 : Tree 12 := .split 17 0x64804210b263b372403186909071b2637063b372439176839183b263936290626032 2 8 (-121359645148687) box12112_5_gram376 box12112_5_gram377
private theorem box12112_5_gram375_checked : box12112_5_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram371_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram375_run box12112_5_gram375_left_eq box12112_5_gram375_right_eq box12112_5_gram376_checked box12112_5_gram377_checked

def box12112_5_gram371 : Tree 12 := .split 3 0x927172858132 3 6 (47725812163475) box12112_5_gram372 box12112_5_gram375
private theorem box12112_5_gram371_checked : box12112_5_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram369_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram371_run box12112_5_gram371_left_eq box12112_5_gram371_right_eq box12112_5_gram372_checked box12112_5_gram375_checked

def box12112_5_gram369 : Tree 12 := .split 2 0xb1628673 2 8 (-132125867318743) box12112_5_gram370 box12112_5_gram371
private theorem box12112_5_gram369_checked : box12112_5_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram363_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram369_run box12112_5_gram369_left_eq box12112_5_gram369_right_eq box12112_5_gram370_checked box12112_5_gram371_checked

def box12112_5_gram363 : Tree 12 := .split 5 0x75215132516265326132 3 6 (35635783033026) box12112_5_gram364 box12112_5_gram369
private theorem box12112_5_gram363_checked : box12112_5_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram362_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram363_run box12112_5_gram363_left_eq box12112_5_gram363_right_eq box12112_5_gram364_checked box12112_5_gram369_checked

private def box12112_5_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram362_right.bind (run row12112Orientation.signs 6 0x752151329271516265326132))).map Grid.toRows)
private def box12112_5_gram380_run0 : Option (Grid 12) := box12112_5_gram380_run0Rows.map Grid.ofRows
private theorem box12112_5_gram380_run0_eq : (box12112_5_gram362_right.bind (run row12112Orientation.signs 6 0x752151329271516265326132)) = box12112_5_gram380_run0 := by decide +kernel

private theorem box12112_5_gram380_run : box12112_5_gram362_right.bind (run row12112Orientation.signs 6 0x752151329271516265326132) = box12112_5_gram380_run0 :=
  box12112_5_gram380_run0_eq

private def box12112_5_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram380_run0 0 0 3 6 (83995899554822) false).map Grid.toRows)
private def box12112_5_gram380_left : Option (Grid 12) := box12112_5_gram380_leftRows.map Grid.ofRows
private theorem box12112_5_gram380_left_eq : splitChild? row12112Orientation.signs box12112_5_gram380_run0 0 0 3 6 (83995899554822) false = box12112_5_gram380_left := by decide +kernel

private def box12112_5_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram380_run0 0 0 3 6 (83995899554822) true).map Grid.toRows)
private def box12112_5_gram380_right : Option (Grid 12) := box12112_5_gram380_rightRows.map Grid.ofRows
private theorem box12112_5_gram380_right_eq : splitChild? row12112Orientation.signs box12112_5_gram380_run0 0 0 3 6 (83995899554822) true = box12112_5_gram380_right := by decide +kernel

private def box12112_5_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram380_left.bind (run row12112Orientation.signs 3 0x8653b1626132))).map Grid.toRows)
private def box12112_5_gram381_run0 : Option (Grid 12) := box12112_5_gram381_run0Rows.map Grid.ofRows
private theorem box12112_5_gram381_run0_eq : (box12112_5_gram380_left.bind (run row12112Orientation.signs 3 0x8653b1626132)) = box12112_5_gram381_run0 := by decide +kernel

private theorem box12112_5_gram381_run : box12112_5_gram380_left.bind (run row12112Orientation.signs 3 0x8653b1626132) = box12112_5_gram381_run0 :=
  box12112_5_gram381_run0_eq

private def box12112_5_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram381_run0 0 0 2 8 (-132125867318743) false).map Grid.toRows)
private def box12112_5_gram381_left : Option (Grid 12) := box12112_5_gram381_leftRows.map Grid.ofRows
private theorem box12112_5_gram381_left_eq : splitChild? row12112Orientation.signs box12112_5_gram381_run0 0 0 2 8 (-132125867318743) false = box12112_5_gram381_left := by decide +kernel

private def box12112_5_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram381_run0 0 0 2 8 (-132125867318743) true).map Grid.toRows)
private def box12112_5_gram381_right : Option (Grid 12) := box12112_5_gram381_rightRows.map Grid.ofRows
private theorem box12112_5_gram381_right_eq : splitChild? row12112Orientation.signs box12112_5_gram381_run0 0 0 2 8 (-132125867318743) true = box12112_5_gram381_right := by decide +kernel

private def box12112_5_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram381_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_5_gram382_run0 : Option (Grid 12) := box12112_5_gram382_run0Rows.map Grid.ofRows
private theorem box12112_5_gram382_run0_eq : (box12112_5_gram381_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_5_gram382_run0 := by decide +kernel

private theorem box12112_5_gram382_run : box12112_5_gram381_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_5_gram382_run0 :=
  box12112_5_gram382_run0_eq

def box12112_5_gram382 : Tree 12 := .close 1 0x8032
private theorem box12112_5_gram382_checked : box12112_5_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram381_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram382_run (by decide +kernel)

private def box12112_5_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram381_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_5_gram383_run0 : Option (Grid 12) := box12112_5_gram383_run0Rows.map Grid.ofRows
private theorem box12112_5_gram383_run0_eq : (box12112_5_gram381_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_5_gram383_run0 := by decide +kernel

private theorem box12112_5_gram383_run : box12112_5_gram381_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_5_gram383_run0 :=
  box12112_5_gram383_run0_eq

private def box12112_5_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram383_run0 0 0 3 6 (71905870424373) false).map Grid.toRows)
private def box12112_5_gram383_left : Option (Grid 12) := box12112_5_gram383_leftRows.map Grid.ofRows
private theorem box12112_5_gram383_left_eq : splitChild? row12112Orientation.signs box12112_5_gram383_run0 0 0 3 6 (71905870424373) false = box12112_5_gram383_left := by decide +kernel

private def box12112_5_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram383_run0 0 0 3 6 (71905870424373) true).map Grid.toRows)
private def box12112_5_gram383_right : Option (Grid 12) := box12112_5_gram383_rightRows.map Grid.ofRows
private theorem box12112_5_gram383_right_eq : splitChild? row12112Orientation.signs box12112_5_gram383_run0 0 0 3 6 (71905870424373) true = box12112_5_gram383_right := by decide +kernel

private def box12112_5_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram383_left.bind (run row12112Orientation.signs 22 0xb263b3724296b263b37264804210b263b3724031869043919071b26370639362927176839162906261326032))).map Grid.toRows)
private def box12112_5_gram384_run0 : Option (Grid 12) := box12112_5_gram384_run0Rows.map Grid.ofRows
private theorem box12112_5_gram384_run0_eq : (box12112_5_gram383_left.bind (run row12112Orientation.signs 22 0xb263b3724296b263b37264804210b263b3724031869043919071b26370639362927176839162906261326032)) = box12112_5_gram384_run0 := by decide +kernel

private theorem box12112_5_gram384_run : box12112_5_gram383_left.bind (run row12112Orientation.signs 22 0xb263b3724296b263b37264804210b263b3724031869043919071b26370639362927176839162906261326032) = box12112_5_gram384_run0 :=
  box12112_5_gram384_run0_eq

private def box12112_5_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram384_run0 0 0 2 8 (-121359645148687) false).map Grid.toRows)
private def box12112_5_gram384_left : Option (Grid 12) := box12112_5_gram384_leftRows.map Grid.ofRows
private theorem box12112_5_gram384_left_eq : splitChild? row12112Orientation.signs box12112_5_gram384_run0 0 0 2 8 (-121359645148687) false = box12112_5_gram384_left := by decide +kernel

private def box12112_5_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram384_run0 0 0 2 8 (-121359645148687) true).map Grid.toRows)
private def box12112_5_gram384_right : Option (Grid 12) := box12112_5_gram384_rightRows.map Grid.ofRows
private theorem box12112_5_gram384_right_eq : splitChild? row12112Orientation.signs box12112_5_gram384_run0 0 0 2 8 (-121359645148687) true = box12112_5_gram384_right := by decide +kernel

private def box12112_5_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram384_left.bind (run row12112Orientation.signs 32 0x2174426374b2b432643242b1743143214230421074ba4296b1a4b372b172b4324031432164307285b263b3724391a7217521a2857285a194728391837183b263b3728132))).map Grid.toRows)
private def box12112_5_gram385_run0 : Option (Grid 12) := box12112_5_gram385_run0Rows.map Grid.ofRows
private theorem box12112_5_gram385_run0_eq : (box12112_5_gram384_left.bind (run row12112Orientation.signs 32 0x2174426374b2b432643242b1743143214230421074ba4296b1a4b372b172b4324031432164307285b263b3724391a7217521a2857285a194728391837183b263b3728132)) = box12112_5_gram385_run0 := by decide +kernel

private def box12112_5_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram385_run0.bind (run row12112Orientation.signs 2 0x21744263))).map Grid.toRows)
private def box12112_5_gram385_run32 : Option (Grid 12) := box12112_5_gram385_run32Rows.map Grid.ofRows
private theorem box12112_5_gram385_run32_eq : (box12112_5_gram385_run0.bind (run row12112Orientation.signs 2 0x21744263)) = box12112_5_gram385_run32 := by decide +kernel

private theorem box12112_5_gram385_run : box12112_5_gram384_left.bind (run row12112Orientation.signs 34 0x2174426374b2b432643242b1743143214230421074ba4296b1a4b372b172b4324031432164307285b263b3724391a7217521a2857285a194728391837183b263b3728132) = box12112_5_gram385_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x2174426374b2b432643242b1743143214230421074ba4296b1a4b372b172b4324031432164307285b263b3724391a7217521a2857285a194728391837183b263b3728132 box12112_5_gram385_run0_eq (box12112_5_gram385_run32_eq)

def box12112_5_gram385 : Tree 12 := .close 34 0x2174426374b2b432643242b1743143214230421074ba4296b1a4b372b172b4324031432164307285b263b3724391a7217521a2857285a194728391837183b263b3728132
private theorem box12112_5_gram385_checked : box12112_5_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram384_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram385_run (by decide +kernel)

private def box12112_5_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram384_right.bind (run row12112Orientation.signs 3 0xb263b3727285))).map Grid.toRows)
private def box12112_5_gram386_run0 : Option (Grid 12) := box12112_5_gram386_run0Rows.map Grid.ofRows
private theorem box12112_5_gram386_run0_eq : (box12112_5_gram384_right.bind (run row12112Orientation.signs 3 0xb263b3727285)) = box12112_5_gram386_run0 := by decide +kernel

private theorem box12112_5_gram386_run : box12112_5_gram384_right.bind (run row12112Orientation.signs 3 0xb263b3727285) = box12112_5_gram386_run0 :=
  box12112_5_gram386_run0_eq

private def box12112_5_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram386_run0 0 0 2 3 (87844140966599) false).map Grid.toRows)
private def box12112_5_gram386_left : Option (Grid 12) := box12112_5_gram386_leftRows.map Grid.ofRows
private theorem box12112_5_gram386_left_eq : splitChild? row12112Orientation.signs box12112_5_gram386_run0 0 0 2 3 (87844140966599) false = box12112_5_gram386_left := by decide +kernel

private def box12112_5_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram386_run0 0 0 2 3 (87844140966599) true).map Grid.toRows)
private def box12112_5_gram386_right : Option (Grid 12) := box12112_5_gram386_rightRows.map Grid.ofRows
private theorem box12112_5_gram386_right_eq : splitChild? row12112Orientation.signs box12112_5_gram386_run0 0 0 2 3 (87844140966599) true = box12112_5_gram386_right := by decide +kernel

private def box12112_5_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram386_left.bind (run row12112Orientation.signs 16 0x6541643054ba51bab1a5a194b563b372b17291626532b4326132513243212130))).map Grid.toRows)
private def box12112_5_gram387_run0 : Option (Grid 12) := box12112_5_gram387_run0Rows.map Grid.ofRows
private theorem box12112_5_gram387_run0_eq : (box12112_5_gram386_left.bind (run row12112Orientation.signs 16 0x6541643054ba51bab1a5a194b563b372b17291626532b4326132513243212130)) = box12112_5_gram387_run0 := by decide +kernel

private theorem box12112_5_gram387_run : box12112_5_gram386_left.bind (run row12112Orientation.signs 16 0x6541643054ba51bab1a5a194b563b372b17291626532b4326132513243212130) = box12112_5_gram387_run0 :=
  box12112_5_gram387_run0_eq

def box12112_5_gram387 : Tree 12 := .close 16 0x6541643054ba51bab1a5a194b563b372b17291626532b4326132513243212130
private theorem box12112_5_gram387_checked : box12112_5_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram387_run (by decide +kernel)

private def box12112_5_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram386_right.bind (run row12112Orientation.signs 23 0xb1a4b172a152b4325132a2b14321213042103210b1a5a19472839183b563b26342535182b372b172653281322130))).map Grid.toRows)
private def box12112_5_gram388_run0 : Option (Grid 12) := box12112_5_gram388_run0Rows.map Grid.ofRows
private theorem box12112_5_gram388_run0_eq : (box12112_5_gram386_right.bind (run row12112Orientation.signs 23 0xb1a4b172a152b4325132a2b14321213042103210b1a5a19472839183b563b26342535182b372b172653281322130)) = box12112_5_gram388_run0 := by decide +kernel

private theorem box12112_5_gram388_run : box12112_5_gram386_right.bind (run row12112Orientation.signs 23 0xb1a4b172a152b4325132a2b14321213042103210b1a5a19472839183b563b26342535182b372b172653281322130) = box12112_5_gram388_run0 :=
  box12112_5_gram388_run0_eq

def box12112_5_gram388 : Tree 12 := .close 23 0xb1a4b172a152b4325132a2b14321213042103210b1a5a19472839183b563b26342535182b372b172653281322130
private theorem box12112_5_gram388_checked : box12112_5_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram386_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram388_run (by decide +kernel)

def box12112_5_gram386 : Tree 12 := .split 3 0xb263b3727285 2 3 (87844140966599) box12112_5_gram387 box12112_5_gram388
private theorem box12112_5_gram386_checked : box12112_5_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram384_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram386_run box12112_5_gram386_left_eq box12112_5_gram386_right_eq box12112_5_gram387_checked box12112_5_gram388_checked

def box12112_5_gram384 : Tree 12 := .split 22 0xb263b3724296b263b37264804210b263b3724031869043919071b26370639362927176839162906261326032 2 8 (-121359645148687) box12112_5_gram385 box12112_5_gram386
private theorem box12112_5_gram384_checked : box12112_5_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram384_run box12112_5_gram384_left_eq box12112_5_gram384_right_eq box12112_5_gram385_checked box12112_5_gram386_checked

private def box12112_5_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram383_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4b263b4536453b372b172a142a2b142b142514321423054bab1a4b563b263b372b172b432403143214296b263b37264304210b263b37243914031b263b372936243919271a194b26393629162653261326032))).map Grid.toRows)
private def box12112_5_gram389_run0 : Option (Grid 12) := box12112_5_gram389_run0Rows.map Grid.ofRows
private theorem box12112_5_gram389_run0_eq : (box12112_5_gram383_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4b263b4536453b372b172a142a2b142b142514321423054bab1a4b563b263b372b172b432403143214296b263b37264304210b263b37243914031b263b372936243919271a194b26393629162653261326032)) = box12112_5_gram389_run0 := by decide +kernel

private def box12112_5_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram389_run0.bind (run row12112Orientation.signs 12 0xb4214296b1a4b263b4536453b372b172a142a2b142b14251))).map Grid.toRows)
private def box12112_5_gram389_run32 : Option (Grid 12) := box12112_5_gram389_run32Rows.map Grid.ofRows
private theorem box12112_5_gram389_run32_eq : (box12112_5_gram389_run0.bind (run row12112Orientation.signs 12 0xb4214296b1a4b263b4536453b372b172a142a2b142b14251)) = box12112_5_gram389_run32 := by decide +kernel

private theorem box12112_5_gram389_run : box12112_5_gram383_right.bind (run row12112Orientation.signs 44 0xb4214296b1a4b263b4536453b372b172a142a2b142b142514321423054bab1a4b563b263b372b172b432403143214296b263b37264304210b263b37243914031b263b372936243919271a194b26393629162653261326032) = box12112_5_gram389_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb4214296b1a4b263b4536453b372b172a142a2b142b142514321423054bab1a4b563b263b372b172b432403143214296b263b37264304210b263b37243914031b263b372936243919271a194b26393629162653261326032 box12112_5_gram389_run0_eq (box12112_5_gram389_run32_eq)

def box12112_5_gram389 : Tree 12 := .close 44 0xb4214296b1a4b263b4536453b372b172a142a2b142b142514321423054bab1a4b563b263b372b172b432403143214296b263b37264304210b263b37243914031b263b372936243919271a194b26393629162653261326032
private theorem box12112_5_gram389_checked : box12112_5_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram383_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram389_run (by decide +kernel)

def box12112_5_gram383 : Tree 12 := .split 1 0x7285 3 6 (71905870424373) box12112_5_gram384 box12112_5_gram389
private theorem box12112_5_gram383_checked : box12112_5_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram383_run box12112_5_gram383_left_eq box12112_5_gram383_right_eq box12112_5_gram384_checked box12112_5_gram389_checked

def box12112_5_gram381 : Tree 12 := .split 3 0x8653b1626132 2 8 (-132125867318743) box12112_5_gram382 box12112_5_gram383
private theorem box12112_5_gram381_checked : box12112_5_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram380_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram381_run box12112_5_gram381_left_eq box12112_5_gram381_right_eq box12112_5_gram382_checked box12112_5_gram383_checked

private def box12112_5_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram380_right.bind (run row12112Orientation.signs 10 0x403143919271b120a194b0639362916261326032))).map Grid.toRows)
private def box12112_5_gram390_run0 : Option (Grid 12) := box12112_5_gram390_run0Rows.map Grid.ofRows
private theorem box12112_5_gram390_run0_eq : (box12112_5_gram380_right.bind (run row12112Orientation.signs 10 0x403143919271b120a194b0639362916261326032)) = box12112_5_gram390_run0 := by decide +kernel

private theorem box12112_5_gram390_run : box12112_5_gram380_right.bind (run row12112Orientation.signs 10 0x403143919271b120a194b0639362916261326032) = box12112_5_gram390_run0 :=
  box12112_5_gram390_run0_eq

private def box12112_5_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram390_run0 0 0 2 8 (-132125867318743) false).map Grid.toRows)
private def box12112_5_gram390_left : Option (Grid 12) := box12112_5_gram390_leftRows.map Grid.ofRows
private theorem box12112_5_gram390_left_eq : splitChild? row12112Orientation.signs box12112_5_gram390_run0 0 0 2 8 (-132125867318743) false = box12112_5_gram390_left := by decide +kernel

private def box12112_5_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram390_run0 0 0 2 8 (-132125867318743) true).map Grid.toRows)
private def box12112_5_gram390_right : Option (Grid 12) := box12112_5_gram390_rightRows.map Grid.ofRows
private theorem box12112_5_gram390_right_eq : splitChild? row12112Orientation.signs box12112_5_gram390_run0 0 0 2 8 (-132125867318743) true = box12112_5_gram390_right := by decide +kernel

private def box12112_5_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram390_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_5_gram391_run0 : Option (Grid 12) := box12112_5_gram391_run0Rows.map Grid.ofRows
private theorem box12112_5_gram391_run0_eq : (box12112_5_gram390_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_5_gram391_run0 := by decide +kernel

private theorem box12112_5_gram391_run : box12112_5_gram390_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_5_gram391_run0 :=
  box12112_5_gram391_run0_eq

def box12112_5_gram391 : Tree 12 := .close 1 0x8032
private theorem box12112_5_gram391_checked : box12112_5_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram390_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram391_run (by decide +kernel)

private def box12112_5_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram390_right.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_5_gram392_run0 : Option (Grid 12) := box12112_5_gram392_run0Rows.map Grid.ofRows
private theorem box12112_5_gram392_run0_eq : (box12112_5_gram390_right.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b263b3727285b263)) = box12112_5_gram392_run0 := by decide +kernel

private theorem box12112_5_gram392_run : box12112_5_gram390_right.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b263b3727285b263) = box12112_5_gram392_run0 :=
  box12112_5_gram392_run0_eq

private def box12112_5_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram392_run0 0 0 3 6 (96085928685271) false).map Grid.toRows)
private def box12112_5_gram392_left : Option (Grid 12) := box12112_5_gram392_leftRows.map Grid.ofRows
private theorem box12112_5_gram392_left_eq : splitChild? row12112Orientation.signs box12112_5_gram392_run0 0 0 3 6 (96085928685271) false = box12112_5_gram392_left := by decide +kernel

private def box12112_5_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram392_run0 0 0 3 6 (96085928685271) true).map Grid.toRows)
private def box12112_5_gram392_right : Option (Grid 12) := box12112_5_gram392_rightRows.map Grid.ofRows
private theorem box12112_5_gram392_right_eq : splitChild? row12112Orientation.signs box12112_5_gram392_run0 0 0 3 6 (96085928685271) true = box12112_5_gram392_right := by decide +kernel

private def box12112_5_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram392_left.bind (run row12112Orientation.signs 25 0xb241b4214296b1a4b263b372b172b43243216430423042104296403143216430421042964031643043919362916261326032))).map Grid.toRows)
private def box12112_5_gram393_run0 : Option (Grid 12) := box12112_5_gram393_run0Rows.map Grid.ofRows
private theorem box12112_5_gram393_run0_eq : (box12112_5_gram392_left.bind (run row12112Orientation.signs 25 0xb241b4214296b1a4b263b372b172b43243216430423042104296403143216430421042964031643043919362916261326032)) = box12112_5_gram393_run0 := by decide +kernel

private theorem box12112_5_gram393_run : box12112_5_gram392_left.bind (run row12112Orientation.signs 25 0xb241b4214296b1a4b263b372b172b43243216430423042104296403143216430421042964031643043919362916261326032) = box12112_5_gram393_run0 :=
  box12112_5_gram393_run0_eq

def box12112_5_gram393 : Tree 12 := .close 25 0xb241b4214296b1a4b263b372b172b43243216430423042104296403143216430421042964031643043919362916261326032
private theorem box12112_5_gram393_checked : box12112_5_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram392_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram393_run (by decide +kernel)

private def box12112_5_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram392_right.bind (run row12112Orientation.signs 32 0xb194b982b172b962b43242b14351425154ba51bab1a4b563b263b372b172b362a152b43243914210a2b893b6a8b5b873b563b263b982b372b962b3629362927140317285b8737563b2637263b372b36243917683b263b372b3629362916265326132))).map Grid.toRows)
private def box12112_5_gram394_run0 : Option (Grid 12) := box12112_5_gram394_run0Rows.map Grid.ofRows
private theorem box12112_5_gram394_run0_eq : (box12112_5_gram392_right.bind (run row12112Orientation.signs 32 0xb194b982b172b962b43242b14351425154ba51bab1a4b563b263b372b172b362a152b43243914210a2b893b6a8b5b873b563b263b982b372b962b3629362927140317285b8737563b2637263b372b36243917683b263b372b3629362916265326132)) = box12112_5_gram394_run0 := by decide +kernel

private def box12112_5_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram394_run0.bind (run row12112Orientation.signs 17 0xb194b982b172b962b43242b14351425154ba51bab1a4b563b263b372b172b362a152))).map Grid.toRows)
private def box12112_5_gram394_run32 : Option (Grid 12) := box12112_5_gram394_run32Rows.map Grid.ofRows
private theorem box12112_5_gram394_run32_eq : (box12112_5_gram394_run0.bind (run row12112Orientation.signs 17 0xb194b982b172b962b43242b14351425154ba51bab1a4b563b263b372b172b362a152)) = box12112_5_gram394_run32 := by decide +kernel

private theorem box12112_5_gram394_run : box12112_5_gram392_right.bind (run row12112Orientation.signs 49 0xb194b982b172b962b43242b14351425154ba51bab1a4b563b263b372b172b362a152b43243914210a2b893b6a8b5b873b563b263b982b372b962b3629362927140317285b8737563b2637263b372b36243917683b263b372b3629362916265326132) = box12112_5_gram394_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb194b982b172b962b43242b14351425154ba51bab1a4b563b263b372b172b362a152b43243914210a2b893b6a8b5b873b563b263b982b372b962b3629362927140317285b8737563b2637263b372b36243917683b263b372b3629362916265326132 box12112_5_gram394_run0_eq (box12112_5_gram394_run32_eq)

def box12112_5_gram394 : Tree 12 := .close 49 0xb194b982b172b962b43242b14351425154ba51bab1a4b563b263b372b172b362a152b43243914210a2b893b6a8b5b873b563b263b982b372b962b3629362927140317285b8737563b2637263b372b36243917683b263b372b3629362916265326132
private theorem box12112_5_gram394_checked : box12112_5_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram392_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram394_run (by decide +kernel)

def box12112_5_gram392 : Tree 12 := .split 9 0xb263b372b362b263b372b263b3727285b263 3 6 (96085928685271) box12112_5_gram393 box12112_5_gram394
private theorem box12112_5_gram392_checked : box12112_5_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram390_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram392_run box12112_5_gram392_left_eq box12112_5_gram392_right_eq box12112_5_gram393_checked box12112_5_gram394_checked

def box12112_5_gram390 : Tree 12 := .split 10 0x403143919271b120a194b0639362916261326032 2 8 (-132125867318743) box12112_5_gram391 box12112_5_gram392
private theorem box12112_5_gram390_checked : box12112_5_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram380_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram390_run box12112_5_gram390_left_eq box12112_5_gram390_right_eq box12112_5_gram391_checked box12112_5_gram392_checked

def box12112_5_gram380 : Tree 12 := .split 6 0x752151329271516265326132 3 6 (83995899554822) box12112_5_gram381 box12112_5_gram390
private theorem box12112_5_gram380_checked : box12112_5_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram380_run box12112_5_gram380_left_eq box12112_5_gram380_right_eq box12112_5_gram381_checked box12112_5_gram390_checked

def box12112_5_gram362 : Tree 12 := .split 20 0x21303210728391722130321021303210213032106130213032107283425365826032823172302130 3 6 (59815841293924) box12112_5_gram363 box12112_5_gram380
theorem box12112_5_gram362_checked : box12112_5_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram362_run box12112_5_gram362_left_eq box12112_5_gram362_right_eq box12112_5_gram363_checked box12112_5_gram380_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
