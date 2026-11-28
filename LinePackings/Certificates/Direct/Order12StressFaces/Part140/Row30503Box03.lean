module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30503_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30503Pattern row30503Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30503_3_start : Option (Grid 12) := box30503_3_startRows.map Grid.ofRows
private theorem box30503_3_start_eq : (some (angleStart row30503Pattern row30503Cuts (207482242207841, 207851678114774))) = box30503_3_start := by decide +kernel

private def box30503_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_3_start.bind (run row30503Orientation.signs 19 0x329853865086b29592808520b098508680938163906385975396908681938763916331602160))).map Grid.toRows)
private def box30503_3_gram0_run0 : Option (Grid 12) := box30503_3_gram0_run0Rows.map Grid.ofRows
private theorem box30503_3_gram0_run0_eq : (box30503_3_start.bind (run row30503Orientation.signs 19 0x329853865086b29592808520b098508680938163906385975396908681938763916331602160)) = box30503_3_gram0_run0 := by decide +kernel

private theorem box30503_3_gram0_run : box30503_3_start.bind (run row30503Orientation.signs 19 0x329853865086b29592808520b098508680938163906385975396908681938763916331602160) = box30503_3_gram0_run0 :=
  box30503_3_gram0_run0_eq

private def box30503_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_3_gram0_run0 0 0 2 3 (116955023626146) false).map Grid.toRows)
private def box30503_3_gram0_left : Option (Grid 12) := box30503_3_gram0_leftRows.map Grid.ofRows
private theorem box30503_3_gram0_left_eq : splitChild? row30503Orientation.signs box30503_3_gram0_run0 0 0 2 3 (116955023626146) false = box30503_3_gram0_left := by decide +kernel

private def box30503_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_3_gram0_run0 0 0 2 3 (116955023626146) true).map Grid.toRows)
private def box30503_3_gram0_right : Option (Grid 12) := box30503_3_gram0_rightRows.map Grid.ofRows
private theorem box30503_3_gram0_right_eq : splitChild? row30503Orientation.signs box30503_3_gram0_run0 0 0 2 3 (116955023626146) true = box30503_3_gram0_right := by decide +kernel

private def box30503_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_3_gram0_left.bind (run row30503Orientation.signs 8 0x32655362532121532186812021635320))).map Grid.toRows)
private def box30503_3_gram1_run0 : Option (Grid 12) := box30503_3_gram1_run0Rows.map Grid.ofRows
private theorem box30503_3_gram1_run0_eq : (box30503_3_gram0_left.bind (run row30503Orientation.signs 8 0x32655362532121532186812021635320)) = box30503_3_gram1_run0 := by decide +kernel

private theorem box30503_3_gram1_run : box30503_3_gram0_left.bind (run row30503Orientation.signs 8 0x32655362532121532186812021635320) = box30503_3_gram1_run0 :=
  box30503_3_gram1_run0_eq

def box30503_3_gram1 : Tree 12 := .close 8 0x32655362532121532186812021635320
private theorem box30503_3_gram1_checked : box30503_3_gram1.checkToFrom row30503Orientation.signs (fun _ => false) box30503_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box30503_3_gram1_run (by decide +kernel)

private def box30503_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_3_gram0_right.bind (run row30503Orientation.signs 32 0x71949783876371323271873176317621618021803160712074ba21b8b495719480938163906381b2608154316180218074ba21b8318691b5b495816381b2b792b982b18243915431218053203186508691b5b295809381b290b2b982b182b0824391218091b581b5b295809390b2b982b182b08221b854979586b295b093856387927692b392b1927092b98270322180923021305320))).map Grid.toRows)
private def box30503_3_gram2_run0 : Option (Grid 12) := box30503_3_gram2_run0Rows.map Grid.ofRows
private theorem box30503_3_gram2_run0_eq : (box30503_3_gram0_right.bind (run row30503Orientation.signs 32 0x71949783876371323271873176317621618021803160712074ba21b8b495719480938163906381b2608154316180218074ba21b8318691b5b495816381b2b792b982b18243915431218053203186508691b5b295809381b290b2b982b182b0824391218091b581b5b295809390b2b982b182b08221b854979586b295b093856387927692b392b1927092b98270322180923021305320)) = box30503_3_gram2_run0 := by decide +kernel

private def box30503_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_3_gram2_run0.bind (run row30503Orientation.signs 32 0x71949783876371323271873176317621618021803160712074ba21b8b495719480938163906381b2608154316180218074ba21b8318691b5b495816381b2b792b982b18243915431218053203186508691b5b2958093))).map Grid.toRows)
private def box30503_3_gram2_run32 : Option (Grid 12) := box30503_3_gram2_run32Rows.map Grid.ofRows
private theorem box30503_3_gram2_run32_eq : (box30503_3_gram2_run0.bind (run row30503Orientation.signs 32 0x71949783876371323271873176317621618021803160712074ba21b8b495719480938163906381b2608154316180218074ba21b8318691b5b495816381b2b792b982b18243915431218053203186508691b5b2958093)) = box30503_3_gram2_run32 := by decide +kernel

private def box30503_3_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_3_gram2_run32.bind (run row30503Orientation.signs 11 0x71949783876371323271873176317621618021803160))).map Grid.toRows)
private def box30503_3_gram2_run64 : Option (Grid 12) := box30503_3_gram2_run64Rows.map Grid.ofRows
private theorem box30503_3_gram2_run64_eq : (box30503_3_gram2_run32.bind (run row30503Orientation.signs 11 0x71949783876371323271873176317621618021803160)) = box30503_3_gram2_run64 := by decide +kernel

private theorem box30503_3_gram2_run : box30503_3_gram0_right.bind (run row30503Orientation.signs 75 0x71949783876371323271873176317621618021803160712074ba21b8b495719480938163906381b2608154316180218074ba21b8318691b5b495816381b2b792b982b18243915431218053203186508691b5b295809381b290b2b982b182b0824391218091b581b5b295809390b2b982b182b08221b854979586b295b093856387927692b392b1927092b98270322180923021305320) = box30503_3_gram2_run64 :=
  run_from_eq row30503Orientation.signs 32 43 0x71949783876371323271873176317621618021803160712074ba21b8b495719480938163906381b2608154316180218074ba21b8318691b5b495816381b2b792b982b18243915431218053203186508691b5b295809381b290b2b982b182b0824391218091b581b5b295809390b2b982b182b08221b854979586b295b093856387927692b392b1927092b98270322180923021305320 box30503_3_gram2_run0_eq (run_from_eq row30503Orientation.signs 32 11 0x71949783876371323271873176317621618021803160712074ba21b8b495719480938163906381b2608154316180218074ba21b8318691b5b495816381b2b792b982b18243915431218053203186508691b5b2958093 box30503_3_gram2_run32_eq (box30503_3_gram2_run64_eq))

def box30503_3_gram2 : Tree 12 := .close 75 0x71949783876371323271873176317621618021803160712074ba21b8b495719480938163906381b2608154316180218074ba21b8318691b5b495816381b2b792b982b18243915431218053203186508691b5b295809381b290b2b982b182b0824391218091b581b5b295809390b2b982b182b08221b854979586b295b093856387927692b392b1927092b98270322180923021305320
private theorem box30503_3_gram2_checked : box30503_3_gram2.checkToFrom row30503Orientation.signs (fun _ => false) box30503_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box30503_3_gram2_run (by decide +kernel)

def box30503_3_gram0 : Tree 12 := .split 19 0x329853865086b29592808520b098508680938163906385975396908681938763916331602160 2 3 (116955023626146) box30503_3_gram1 box30503_3_gram2
private theorem box30503_3_gram0_checked : box30503_3_gram0.checkToFrom row30503Orientation.signs (fun _ => false) box30503_3_start = true :=
  Tree.checkToFrom_split_eq box30503_3_gram0_run box30503_3_gram0_left_eq box30503_3_gram0_right_eq box30503_3_gram1_checked box30503_3_gram2_checked

def box30503_3 : CoherenceTree 12 := .box box30503_3_gram0

theorem box30503_3_checked : box30503_3.withAngles row30503Pattern row30503Orientation.signs row30503Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30503Pattern) (s := row30503Orientation.signs) (cuts := row30503Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30503_3_gram0)
    box30503_3_start_eq box30503_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
